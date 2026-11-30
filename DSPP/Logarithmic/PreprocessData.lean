import DSPP.Logarithmic.PreprocessDistance
import DSPP.Logarithmic.Centered

namespace DSPP.Logarithmic.Preprocess

variable {n k : ℕ}

def dagTest (weight : Weights n) (table : Distances n) (s t u v : Fin n) : Bool :=
  match weight u v, getDistance table s u, getDistance table v t, getDistance table s t with
  | some w, some a, some b, some d => a + w + b == d
  | _, _, _, _ => false

def terminalReachable (table : Distances n) (s t : Fin k → Fin n) : Bool :=
  (List.finRange k).all fun i => (getDistance table (s i) (t i)).isSome

def potential (table : Distances n) (s t u : Fin n) : ℕ :=
  let d := (getDistance table s t).getD 0
  let a := (getDistance table s u).getD d
  let b := (getDistance table u t).getD d
  min a d + (d - b)

/-- Store the centered coordinates multiplied by the number of pairs. One
sum of potentials is shared by all coordinates of a vertex. -/
def centeredRow (table : Distances n) (s t : Fin k → Fin n) (v : Fin n) : Vector ℤ k :=
  let p := Vector.ofFn fun i => potential table (s i) (t i) v
  let total := (List.finRange k).foldl (fun sum i => sum + p.get i) 0
  Vector.ofFn fun i => (k * p.get i : ℕ) - (total : ℤ)

structure Prepared (n k : ℕ) where
  table : Distances n
  dag : Vector (Vector (Vector Bool n) n) k
  position : Vector (Vector ℤ k) n
  reachable : Bool

/-- Materialize the DAG and coordinate data once from the same distance table. -/
def prepare (weight : Weights n) (s t : Fin k → Fin n) : Prepared n k :=
  let table := distances weight
  let dag := Vector.ofFn fun i => Vector.ofFn fun u => Vector.ofFn fun v =>
    dagTest weight table (s i) (t i) u v
  let position := Vector.ofFn (centeredRow table s t)
  ⟨table, dag, position, terminalReachable table s t⟩

def Prepared.inD (p : Prepared n k) (i : Fin k) (u v : Fin n) : Bool :=
  ((p.dag.get i).get u).get v

def Prepared.coordinate (p : Prepared n k) (v : Fin n) (j : Fin k) : ℤ :=
  (p.position.get v).get j

def Prepared.deviation (p : Prepared n k) (center : Fin k → Fin n) (v : Fin n) (j : Fin k) : ℤ :=
  |p.coordinate v j - p.coordinate (center j) j|

/-- In addition to distance visits there are one DAG test per pair and
ordered vertex pair, three coordinate passes per vertex, and one reachability
test per pair. Each visit uses a bounded number of indexed operations. -/
def prepareVisits (n k : ℕ) : ℕ :=
  distanceVisits n + k * n * n + n * (k + (List.finRange k).length + k) + k

theorem prepareVisits_le (n k : ℕ) :
    prepareVisits n k ≤ n * (n + n * (n + n * n)) + k * n * n + n * (k + k + k) + k := by
  simp only [prepareVisits, List.length_finRange]
  exact Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right (distanceVisits_le n) _) _) _

section Correctness

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : Instance V k} {index : V ≃ Fin n} {weight : Weights n}

theorem getDistance_some (h : Represents G index weight) {u v : V} {d : ℕ}
    (hd : getDistance (distances weight) (index u) (index v) = some d) :
    G.Reach u v ∧ (d : ℝ) = G.dist u v := by
  simpa [hd] using getDistance_correct h u v

theorem getDistance_exists (h : Represents G index weight) {u v : V} (hr : G.Reach u v) :
    ∃ d, getDistance (distances weight) (index u) (index v) = some d ∧
      (d : ℝ) = G.dist u v := by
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
    (((getDistance (distances weight) (index u) (index v)).getD 0 : ℕ) : ℝ) = G.dist u v := by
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
      simpa only [Nat.cast_add, hw', ha', hb', hp', Instance.d] using
        congrArg (fun x : ℕ => (x : ℝ)) he
    · simp at hd
  · rintro ⟨harc, ha, hb, he⟩
    have hrd := (G.dist_triangle (G.dist_le_dist_add_len ha harc).1 hb).1
    obtain ⟨w, hw, hw'⟩ := h.arc harc
    obtain ⟨a, ha', hA⟩ := getDistance_exists h ha
    obtain ⟨b, hb', hB⟩ := getDistance_exists h hb
    obtain ⟨d, hd, hD⟩ := getDistance_exists h hrd
    have hcast : ((a + w + b : ℕ) : ℝ) = (d : ℝ) := by
      simpa only [Nat.cast_add, hA, hw', hB, hD, Instance.d] using he
    have hnat : a + w + b = d := by exact_mod_cast hcast
    simp [dagTest, hw, ha', hb', hd, hnat]

private theorem cast_sub_nat (a b : ℕ) :
    ((a - b : ℕ) : ℝ) = max ((a : ℝ) - b) 0 := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
  · have hab : a ≤ b := le_of_not_ge h
    rw [Nat.sub_eq_zero_of_le hab, Nat.cast_zero,
      max_eq_right (sub_nonpos.mpr (by exact_mod_cast hab))]

theorem potential_correct (h : Represents G index weight) (i : Fin k) (v : V) :
    (potential (distances weight) (index (G.s i)) (index (G.t i)) (index v) : ℝ) = G.F i v := by
  classical
  have hd : (((getDistance (distances weight) (index (G.s i)) (index (G.t i))).getD 0 : ℕ) : ℝ) =
      G.d i := getDistance_getD h (G.s i) (G.t i)
  simp only [potential, Nat.cast_add, Instance.F]
  congr 1
  · cases ha : getDistance (distances weight) (index (G.s i)) (index v) with
    | none =>
      have hra : ¬ G.Reach (G.s i) v := by simpa [ha] using getDistance_correct h (G.s i) v
      simp [hra, hd]
    | some a =>
      obtain ⟨hra, ha'⟩ := getDistance_some h ha
      simp [hra, Nat.cast_min, ha', hd]
  · cases hb : getDistance (distances weight) (index v) (index (G.t i)) with
    | none =>
      have hrb : ¬ G.Reach v (G.t i) := by simpa [hb] using getDistance_correct h v (G.t i)
      simp [hrb]
    | some b =>
      obtain ⟨hrb, hb'⟩ := getDistance_some h hb
      simp [hrb, cast_sub_nat, hb', hd]

private theorem foldl_sum_finRange {m : ℕ} (p : Fin m → ℕ) :
    (List.finRange m).foldl (fun a i => a + p i) 0 = ∑ i, p i := by
  have aux (L : List (Fin m)) (a : ℕ) :
      L.foldl (fun sum i => sum + p i) a = a + (L.map p).sum := by
    induction L generalizing a with
    | nil => simp
    | cons i L ih => simp [ih, add_assoc]
  rw [aux, zero_add]
  simp [List.finRange, List.sum_ofFn]

theorem prepared_coordinate (h : Represents G index weight) (v : V) (j : Fin k) :
    ((prepare weight (index ∘ G.s) (index ∘ G.t)).coordinate (index v) j : ℝ) =
      (k : ℝ) * centered G v j := by
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt j.pos)
  simp only [Prepared.coordinate, prepare, Vector.get_ofFn, centeredRow, Function.comp_apply,
    foldl_sum_finRange]
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_sum]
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
  simp [prepare, terminalReachable, List.all_eq_true, getDistance_isSome h]

theorem prepared_deviation (h : Represents G index weight) (center : Fin k → V) (v : V)
    (j : Fin k) :
    ((prepare weight (index ∘ G.s) (index ∘ G.t)).deviation (index ∘ center) (index v) j : ℝ) =
      (k : ℝ) * |centered G v j - centered G (center j) j| := by
  unfold Prepared.deviation
  rw [Int.cast_abs, Int.cast_sub, Function.comp_apply, prepared_coordinate h, prepared_coordinate h,
    ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]

end Correctness

end DSPP.Logarithmic.Preprocess
