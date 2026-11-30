import DSPP.Logarithmic.ExactRealDistance
import DSPP.Logarithmic.SolverPrepared
import DSPP.Logarithmic.PreprocessBinary

namespace DSPP.Logarithmic.ExactReal

noncomputable section

variable [DecidableLE ℝ]
variable {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
variable {G : Instance V k} {index : V ≃ Fin n} {weight : Weights n}

private def equal (a b : ℝ) : Bool := decide (a ≤ b) && decide (b ≤ a)

@[simp] private theorem equal_true {a b : ℝ} : equal a b = true ↔ a = b := by
  simp only [equal, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => h.1.antisymm h.2, fun h => by simp [h]⟩

private def rmax (a b : ℝ) : ℝ := if a ≤ b then b else a

private theorem rmax_eq_max (a b : ℝ) : rmax a b = max a b := by
  unfold rmax
  split
  · exact (max_eq_right ‹a ≤ b›).symm
  · exact (max_eq_left (le_of_not_ge ‹¬ a ≤ b›)).symm

private def absolute (x : ℝ) : ℝ := rmax x (-x)

private theorem absolute_eq (x : ℝ) : absolute x = |x| := by
  rw [absolute, rmax_eq_max, abs_eq_max_neg]

def potential (dist : Distances n) (s t u : Fin n) : ℝ :=
  let d := (getDistance dist s t).getD 0
  let a := (getDistance dist s u).getD d
  let b := (getDistance dist u t).getD d
  rmin a d + rmax (d - b) 0

def dagTest (weight : Weights n) (dist : Distances n) (s t u v : Fin n) : Bool :=
  match weight u v, getDistance dist s u, getDistance dist v t, getDistance dist s t with
  | some w, some a, some b, some d => equal (a + w + b) d
  | _, _, _, _ => false

def centeredRow (dist : Distances n) (s t : Fin k → Fin n) (v : Fin n) : Vector ℝ k :=
  let p := Vector.ofFn fun i => potential dist (s i) (t i) v
  let total := (List.finRange k).foldl (fun a i => a + p.get i) 0
  Vector.ofFn fun i => (k : ℝ) * p.get i - total

structure Prepared (n k : ℕ) where
  dist : Distances n
  dag : Vector (Vector (Vector Bool n) n) k
  position : Vector (Vector ℝ k) n
  reachable : Bool

def prepare (weight : Weights n) (s t : Fin k → Fin n) : Prepared n k :=
  let dist := distances weight
  let dag := Vector.ofFn fun i => Vector.ofFn fun u => Vector.ofFn fun v =>
    dagTest weight dist (s i) (t i) u v
  let reachable := (List.finRange k).all fun i => (getDistance dist (s i) (t i)).isSome
  ⟨dist, dag, Vector.ofFn (centeredRow dist s t), reachable⟩

def Prepared.inD (p : Prepared n k) (i : Fin k) (u v : Fin n) : Bool :=
  ((p.dag.get i).get u).get v

def Prepared.coordinate (p : Prepared n k) (v : Fin n) (i : Fin k) : ℝ :=
  (p.position.get v).get i


theorem getDistance_some (h : Represents G index weight) {u v : V} {d : ℝ}
    (hd : getDistance (distances weight) (index u) (index v) = some d) :
    G.Reach u v ∧ d = G.dist u v := by
  simpa [hd] using getDistance_correct h u v

theorem getDistance_exists (h : Represents G index weight) {u v : V} (hr : G.Reach u v) :
    ∃ d, getDistance (distances weight) (index u) (index v) = some d ∧
      d = G.dist u v := by
  have hd := getDistance_correct h u v
  cases he : getDistance (distances weight) (index u) (index v) with
  | none => rw [he] at hd; exact (hd hr).elim
  | some d => rw [he] at hd; exact ⟨d, rfl, hd.2⟩

theorem getDistance_isSome (h : Represents G index weight) (u v : V) :
    (getDistance (distances weight) (index u) (index v)).isSome = true ↔ G.Reach u v := by
  cases hd : getDistance (distances weight) (index u) (index v) with
  | none => simpa [hd] using (show ¬ G.Reach u v by simpa [hd] using getDistance_correct h u v)
  | some d => simp [(getDistance_some h hd).1]

private theorem dist_eq_zero_of_unreachable {u v : V} (hr : ¬ G.Reach u v) :
    G.dist u v = 0 := by
  have he : {a | ∃ R, G.IsWalk R u v ∧ G.wlen R = a} = ∅ := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun ⟨R, hR, _⟩ => hr ⟨R, hR⟩
  simp [Instance.dist, he]

private theorem getDistance_getD (h : Represents G index weight) (u v : V) :
    (getDistance (distances weight) (index u) (index v)).getD 0 = G.dist u v := by
  have hd := getDistance_correct h u v
  cases he : getDistance (distances weight) (index u) (index v) with
  | none =>
    rw [he] at hd
    simp [dist_eq_zero_of_unreachable hd]
  | some d => exact (getDistance_some h he).2

theorem dagTest_correct (h : Represents G index weight) (i : Fin k) (u v : V) :
    dagTest weight (distances weight) (index (G.s i)) (index (G.t i)) (index u) (index v) = true ↔
      G.inD i u v := by
  constructor
  · intro hd
    unfold dagTest at hd
    split at hd
    · rename_i w a b d hw ha hb hp
      obtain ⟨harc, hw'⟩ := h.weight_some hw
      obtain ⟨hra, ha'⟩ := getDistance_some h ha
      obtain ⟨hrb, hb'⟩ := getDistance_some h hb
      have hp' := (getDistance_some h hp).2
      have he : a + w + b = d := by simpa using hd
      refine ⟨harc, hra, hrb, ?_⟩
      simpa only [hw', ha', hb', hp', Instance.d] using he
    · simp at hd
  · rintro ⟨harc, ha, hb, he⟩
    have hrd := (G.dist_triangle (G.dist_le_dist_add_len ha harc).1 hb).1
    obtain ⟨w, hw, hw'⟩ := h.arc harc
    obtain ⟨a, ha', hA⟩ := getDistance_exists h ha
    obtain ⟨b, hb', hB⟩ := getDistance_exists h hb
    obtain ⟨d, hd, hD⟩ := getDistance_exists h hrd
    have hnat : a + w + b = d := by simpa only [hA, hw', hB, hD, Instance.d] using he
    simp [dagTest, hw, ha', hb', hd, hnat]

theorem potential_correct (h : Represents G index weight) (i : Fin k) (v : V) :
    potential (distances weight) (index (G.s i)) (index (G.t i)) (index v) = G.F i v := by
  have hd : (getDistance (distances weight) (index (G.s i)) (index (G.t i))).getD 0 = G.d i :=
    getDistance_getD h (G.s i) (G.t i)
  simp only [potential, rmin_eq_min, rmax_eq_max, Instance.F]
  congr 1
  · cases ha : getDistance (distances weight) (index (G.s i)) (index v) with
    | none =>
      have hra : ¬ G.Reach (G.s i) v := by simpa [ha] using getDistance_correct h (G.s i) v
      simp [hra, hd]
    | some a =>
      obtain ⟨hra, ha'⟩ := getDistance_some h ha
      simp [hra, ha', hd]
  · cases hb : getDistance (distances weight) (index v) (index (G.t i)) with
    | none =>
      have hrb : ¬ G.Reach v (G.t i) := by simpa [hb] using getDistance_correct h v (G.t i)
      simp [hrb]
    | some b =>
      obtain ⟨hrb, hb'⟩ := getDistance_some h hb
      simp [hrb, hb', hd]

private theorem foldl_sum_finRange (p : Fin k → ℝ) :
    (List.finRange k).foldl (fun a i => a + p i) 0 = ∑ i, p i := by
  have aux (L : List (Fin k)) (a : ℝ) :
      L.foldl (fun sum i => sum + p i) a = a + (L.map p).sum := by
    induction L generalizing a with
    | nil => simp
    | cons i L ih => simp [ih, add_assoc]
  rw [aux, zero_add]
  simp [List.finRange, List.sum_ofFn]

theorem prepared_coordinate (h : Represents G index weight) (v : V) (j : Fin k) :
    (prepare weight (index ∘ G.s) (index ∘ G.t)).coordinate (index v) j =
      (k : ℝ) * centered G v j := by
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt j.pos)
  simp only [Prepared.coordinate, prepare, Vector.get_ofFn, centeredRow, Function.comp_apply,
    foldl_sum_finRange]
  simp_rw [potential_correct h]
  rw [centered]
  field_simp

theorem prepared_inD (h : Represents G index weight) (i : Fin k) (u v : V) :
    (prepare weight (index ∘ G.s) (index ∘ G.t)).inD i (index u) (index v) = true ↔
      G.inD i u v := by
  simpa only [Prepared.inD, prepare, Vector.get_ofFn, Function.comp_apply] using
    dagTest_correct h i u v

theorem prepared_reachable (h : Represents G index weight) :
    (prepare weight (index ∘ G.s) (index ∘ G.t)).reachable = true ↔
      ∀ i, G.Reach (G.s i) (G.t i) := by
  simp [prepare, List.all_eq_true, getDistance_isSome h]

def cellTests (p : Prepared n k) (index : V ≃ Fin n) : CellTests V k where
  coordinateLE j u v := decide (p.coordinate (index u) j ≤ p.coordinate (index v) j)
  deviationLE c v j r :=
    let dev a l := absolute (p.coordinate (index a) l - p.coordinate (index (c l)) l)
    decide (dev v j ≤ r.elim 0 fun (a, l) => dev a l)

theorem cellTests_correct (h : Represents G index weight) :
    (cellTests (prepare weight (index ∘ G.s) (index ∘ G.t)) index).Correct (centered G) := by
  have hp : (0 : ℝ) < k := by exact_mod_cast (by have := G.two_le_k; omega : 0 < k)
  constructor
  · intro j u v
    simp only [cellTests, decide_eq_true_eq, prepared_coordinate h]
    exact mul_le_mul_iff_of_pos_left hp
  · intro c v j r
    have hh (a : V) (l : Fin k) :
        absolute ((prepare weight (index ∘ G.s) (index ∘ G.t)).coordinate (index a) l -
          (prepare weight (index ∘ G.s) (index ∘ G.t)).coordinate (index (c l)) l) =
          (k : ℝ) * |centered G a l - centered G (c l) l| := by
      rw [absolute_eq, prepared_coordinate h, prepared_coordinate h, ← mul_sub, abs_mul,
        abs_of_pos hp]
    cases r with
    | none =>
      simp only [cellTests, decide_eq_true_eq, Option.elim_none, hh, CutIndex.value]
      constructor
      · intro h'
        by_contra! hn
        exact (not_lt_of_ge h') (mul_pos hp hn)
      · exact mul_nonpos_of_nonneg_of_nonpos hp.le
    | some i =>
      rcases i with ⟨a, l⟩
      simp only [cellTests, decide_eq_true_eq, Option.elim_some, hh, CutIndex.value]
      exact mul_le_mul_iff_of_pos_left hp

end

end DSPP.Logarithmic.ExactReal