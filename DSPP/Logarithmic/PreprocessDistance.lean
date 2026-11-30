import DSPP.Basic

namespace DSPP.Logarithmic.Preprocess

abbrev Row (n : ℕ) := Vector (Option ℕ) n
abbrev Weights (n : ℕ) := Fin n → Fin n → Option ℕ
abbrev Distances (n : ℕ) := Vector (Row n) n

variable {n : ℕ}

/-- A missing entry is infinite for the minimum. -/
def minCost : Option ℕ → Option ℕ → Option ℕ
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

def extend (w d : Option ℕ) : Option ℕ := w.bind fun a => d.map (a + ·)

def atMost (d : Option ℕ) (c : ℝ) : Prop := ∃ x : ℕ, d = some x ∧ (x : ℝ) ≤ c

private theorem minCost_atMost (a b : Option ℕ) (c : ℝ) :
    atMost (minCost a b) c ↔ atMost a c ∨ atMost b c := by
  cases a <;> cases b <;> simp [atMost, minCost, Nat.cast_min, min_le_iff]

private theorem minCost_valid (P : ℕ → Prop) {a b : Option ℕ}
    (ha : ∀ x, a = some x → P x) (hb : ∀ x, b = some x → P x) :
    ∀ x, minCost a b = some x → P x := by
  intro x hx
  cases a with
  | none => exact hb x hx
  | some a =>
    cases b with
    | none => exact ha x hx
    | some b =>
      by_cases h : a ≤ b
      · exact ha x (by simpa [minCost, min_eq_left h] using hx)
      · exact hb x (by simpa [minCost, min_eq_right (le_of_not_ge h)] using hx)

private theorem fold_valid {α : Type*} (L : List α) (candidate : α → Option ℕ)
    (P : ℕ → Prop) (d : Option ℕ) (hd : ∀ x, d = some x → P x)
    (hc : ∀ a ∈ L, ∀ x, candidate a = some x → P x) :
    ∀ x, L.foldl (fun a b => minCost a (candidate b)) d = some x → P x := by
  induction L generalizing d with
  | nil => exact hd
  | cons a L ih =>
    exact ih _ (minCost_valid P hd (hc a (by simp)))
      (fun b hb => hc b (List.mem_cons_of_mem _ hb))

private theorem fold_atMost {α : Type*} (L : List α) (candidate : α → Option ℕ)
    (d : Option ℕ) (c : ℝ) :
    atMost (L.foldl (fun a b => minCost a (candidate b)) d) c ↔
      atMost d c ∨ ∃ a ∈ L, atMost (candidate a) c := by
  induction L generalizing d with
  | nil => simp
  | cons a L ih =>
    rw [List.foldl_cons, ih, minCost_atMost]
    simp [or_assoc]

def initial (target : Fin n) : Row n :=
  Vector.ofFn (fun u => if u = target then some 0 else none)

/-- Read one previous row and write a new row. Each cell scans the indexed outgoing
arc slots of its vertex once, allowing one more first arc in the walk to the target. -/
def step (weight : Weights n) (previous : Row n) : Row n :=
  Vector.ofFn fun u => (List.finRange n).foldl
    (fun best v => minCost best (extend (weight u v) (previous.get v))) (previous.get u)

def toTarget (weight : Weights n) (target : Fin n) : ℕ → Row n
  | 0 => initial target
  | r + 1 => step weight (toTarget weight target r)

/-- Store the distances by target row and source column. -/
def distances (weight : Weights n) : Distances n :=
  Vector.ofFn fun target => toTarget weight target (n - 1)

def getDistance (table : Distances n) (u v : Fin n) : Option ℕ :=
  (table.get v).get u

/-- Count initial cells, round output cells and outgoing slots scanned across all rows. -/
def distanceVisits (n : ℕ) : ℕ :=
  n * (n + (n - 1) * (n + n * (List.finRange n).length))

theorem distanceVisits_le (n : ℕ) : distanceVisits n ≤ n * (n + n * (n + n * n)) := by
  simp only [distanceVisits, List.length_finRange]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)

section Correctness

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
variable {G : Instance V k} {index : V ≃ Fin n} {weight : Weights n}

/-- An executable weight lookup describes exactly the arcs and their integral lengths. -/
def Represents (G : Instance V k) (index : V ≃ Fin n) (weight : Weights n) : Prop :=
  ∀ u v : V, match weight (index u) (index v) with
    | none => ¬ G.arc u v
    | some w => G.arc u v ∧ (w : ℝ) = G.len u v

theorem Represents.weight_some (h : Represents G index weight) {u v : V} {w : ℕ}
    (hw : weight (index u) (index v) = some w) :
    G.arc u v ∧ (w : ℝ) = G.len u v := by
  simpa [hw] using h u v

theorem Represents.arc (h : Represents G index weight) {u v : V} (ha : G.arc u v) :
    ∃ w, weight (index u) (index v) = some w ∧ (w : ℝ) = G.len u v := by
  cases hw : weight (index u) (index v) with
  | none => exact (by simpa [hw] using h u v : ¬ G.arc u v) ha |>.elim
  | some w => exact ⟨w, rfl, (h.weight_some hw).2⟩

private structure RowCorrect (G : Instance V k) (index : V ≃ Fin n)
    (target : V) (rounds : ℕ) (row : Row n) : Prop where
  sound (u : V) (d : ℕ) (hd : row.get (index u) = some d) :
    ∃ R, G.IsWalk R u target ∧ R.length ≤ rounds + 1 ∧ (d : ℝ) = G.wlen R
  complete (u : V) (R : List V) (hR : G.IsWalk R u target) (hlen : R.length ≤ rounds + 1) :
    atMost (row.get (index u)) (G.wlen R)

private theorem initial_correct (target : V) :
    RowCorrect G index target 0 (initial (index target)) := by
  constructor
  · intro u d hd
    by_cases hu : u = target
    · subst u
      simp [initial] at hd
      subst d
      exact ⟨[target], ⟨by simp, by simp, by simp⟩, by simp, by simp [G.wlen_singleton]⟩
    · simp [initial, hu] at hd
  · intro u R hR hlen
    rcases R with _ | ⟨a, _ | ⟨b, R⟩⟩
    · simp [Instance.IsWalk] at hR
    · have hu : a = u := by simpa using hR.1
      have hb : a = target := by simpa using hR.2.1
      subst u
      subst a
      simp [initial, atMost, G.wlen_singleton]
    · simp at hlen

private theorem step_correct (h : Represents G index weight) {target : V} {r : ℕ}
    {previous : Row n} (hp : RowCorrect G index target r previous) :
    RowCorrect G index target (r + 1) (step weight previous) := by
  constructor
  · intro u d hd
    simp only [step, Vector.get_ofFn] at hd
    apply fold_valid (List.finRange n) _ _ _ _ _ d hd
    · intro x hx
      obtain ⟨R, hR, hl, hxR⟩ := hp.sound u x hx
      exact ⟨R, hR, by omega, hxR⟩
    · intro j _ x hx
      let v := index.symm j
      have hj : index v = j := index.apply_symm_apply j
      rw [← hj] at hx
      cases hw : weight (index u) (index v) with
      | none => simp [extend, hw] at hx
      | some w =>
        cases hv : previous.get (index v) with
        | none => simp [extend, hw, hv] at hx
        | some z =>
          obtain ⟨ha, hlw⟩ := h.weight_some hw
          simp [extend, hw, hv] at hx
          subst x
          obtain ⟨R, hR, hl, hz⟩ := hp.sound v z hv
          cases R with
          | nil => simp [Instance.IsWalk] at hR
          | cons a R =>
            have hav : a = v := by simpa using hR.1
            subst a
            refine ⟨u :: v :: R, ⟨by simp, ?_, List.isChain_cons_cons.mpr ⟨ha, hR.2.2⟩⟩,
              ?_, ?_⟩
            · simpa only [List.getLast?_cons_cons] using hR.2.1
            · simp only [List.length_cons] at hl ⊢
              omega
            · simp [G.wlen_cons_cons, Nat.cast_add, hlw, hz]
  · intro u R hR hl
    simp only [step, Vector.get_ofFn, fold_atMost]
    rcases R with _ | ⟨a, _ | ⟨v, R⟩⟩
    · simp [Instance.IsWalk] at hR
    · exact Or.inl (hp.complete u [a] hR (by simp))
    · have hau : a = u := by simpa using hR.1
      subst a
      obtain ⟨ha, ht⟩ := List.isChain_cons_cons.mp hR.2.2
      have htail : G.IsWalk (v :: R) v target :=
        ⟨by simp, by simpa only [List.getLast?_cons_cons] using hR.2.1, ht⟩
      obtain ⟨w, hw, hwl⟩ := h.arc ha
      obtain ⟨z, hz, hzl⟩ := hp.complete v (v :: R) htail (by simpa using hl)
      refine Or.inr ⟨index v, List.mem_finRange _, w + z, ?_, ?_⟩
      · simp [extend, hw, hz]
      · simpa only [Nat.cast_add, hwl, G.wlen_cons_cons] using add_le_add_right hzl (G.len u v)

private theorem row_correct (h : Represents G index weight) (target : V) (r : ℕ) :
    RowCorrect G index target r (toTarget weight (index target) r) := by
  induction r with
  | zero => exact initial_correct target
  | succ r ih => exact step_correct h ih

/-- Every finite entry, including an intermediate one, is the length of a walk
with at most the specified number of arcs. -/
theorem toTarget_some_isWalk (h : Represents G index weight) {u v : V} {r d : ℕ}
    (hd : (toTarget weight (index v) r).get (index u) = some d) :
    ∃ R, G.IsWalk R u v ∧ R.length ≤ r + 1 ∧ (d : ℝ) = G.wlen R :=
  (row_correct h v r).sound u d hd

/-- The bounded computation returns a distance exactly for reachable pairs, and
every finite output is the true shortest-path distance. -/
theorem getDistance_correct (h : Represents G index weight) (u v : V) :
    match getDistance (distances weight) (index u) (index v) with
    | none => ¬ G.Reach u v
    | some d => G.Reach u v ∧ (d : ℝ) = G.dist u v := by
  have hc := row_correct h v (n - 1)
  have complete (hr : G.Reach u v) :
      atMost ((toTarget weight (index v) (n - 1)).get (index u)) (G.dist u v) := by
    obtain ⟨R, hR, hdist⟩ := G.dist_eq_min_path hr
    have hn : Fintype.card V = n := (Fintype.card_congr index).trans (Fintype.card_fin n)
    have hlen := hR.2.length_le_card
    rw [hn] at hlen
    rw [← hdist]
    exact hc.complete u R hR.1 (by omega)
  simp only [getDistance, distances, Vector.get_ofFn]
  cases hd : (toTarget weight (index v) (n - 1)).get (index u) with
  | none =>
    intro hr
    obtain ⟨x, hx, _⟩ := complete hr
    simp [hd] at hx
  | some d =>
    obtain ⟨R, hR, _, hw⟩ := hc.sound u d hd
    have hr : G.Reach u v := ⟨R, hR⟩
    obtain ⟨x, hx, hle⟩ := complete hr
    have hxd : d = x := by simpa [hd] using hx
    exact ⟨hr, le_antisymm (hxd ▸ hle) (hw ▸ G.dist_le_wlen hR)⟩

end Correctness

end DSPP.Logarithmic.Preprocess
