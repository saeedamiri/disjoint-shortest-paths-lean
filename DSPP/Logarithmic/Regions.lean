import DSPP.Logarithmic.SimultaneousCut

open Classical

namespace DSPP.Logarithmic

noncomputable section

variable {V : Type*} [DecidableEq V] {k : ℕ} [NeZero k]

/-- A regular mask restricts each coordinate to an interval, possibly unbounded. -/
def Regular (x : V → Fin k → ℝ) (U : Finset V) : Prop :=
  ∃ A : Fin k → Set ℝ, (∀ j, (A j).OrdConnected) ∧
    ∀ v, v ∈ U ↔ ∀ j, x v j ∈ A j

omit [DecidableEq V] [NeZero k] in
theorem Regular.univ [Fintype V] (x : V → Fin k → ℝ) : Regular x Finset.univ := by
  exact ⟨fun _ => Set.univ, fun _ => Set.ordConnected_univ, by simp⟩

omit [DecidableEq V] [NeZero k] in
theorem Regular.filter_box {x : V → Fin k → ℝ} {U : Finset V}
    (hU : Regular x U) (A : Fin k → Set ℝ) (hA : ∀ j, (A j).OrdConnected) :
    Regular x (U.filter fun v => ∀ j, x v j ∈ A j) := by
  obtain ⟨B, hB, hb⟩ := hU
  refine ⟨fun j => B j ∩ A j, fun j => (hB j).inter (hA j), fun v => ?_⟩
  simp only [Finset.mem_filter, hb, Set.mem_inter_iff, forall_and]

def InBand (t : ℝ) (lo hi : Option ℝ) : Prop :=
  lo.elim True (fun a => a < t) ∧ hi.elim True (fun b => t ≤ b)

def band (U : Finset V) (ρ : V → ℝ) (lo hi : Option ℝ) : Finset V :=
  U.filter fun v => InBand (ρ v) lo hi

omit [DecidableEq V] in
@[simp] theorem mem_band {U : Finset V} {ρ : V → ℝ} {lo hi : Option ℝ} {v : V} :
    v ∈ band U ρ lo hi ↔ v ∈ U ∧ InBand (ρ v) lo hi := Finset.mem_filter

def codeInterval (U : Finset V) (f : V → ℤ) (p q : ℤ) : Finset V :=
  U.filter fun v => p ≤ f v ∧ f v ≤ q

omit [DecidableEq V] in
@[simp] theorem mem_codeInterval {U : Finset V} {f : V → ℤ} {p q : ℤ} {v : V} :
    v ∈ codeInterval U f p q ↔ v ∈ U ∧ p ≤ f v ∧ f v ≤ q := Finset.mem_filter

omit [DecidableEq V] in
theorem radius_nonneg (x : V → Fin k → ℝ) (c : Fin k → ℝ) (v : V) :
    0 ≤ radius x c v :=
  (abs_nonneg _).trans ((radius_le_iff x c v _).mp le_rfl 0)

omit [DecidableEq V] in
theorem radius_le_zero_iff (x : V → Fin k → ℝ) (c : Fin k → ℝ) (v : V) :
    radius x c v ≤ 0 ↔ x v = c := by
  rw [radius_le_iff]
  constructor
  · intro h
    ext j
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (h j) (abs_nonneg _)))
  · intro h
    simp [h]

omit [DecidableEq V] in
theorem Regular.core {x : V → Fin k → ℝ} {U : Finset V} (hU : Regular x U)
    (c : Fin k → ℝ) (r : ℝ) : Regular x (band U (radius x c) none (some r)) := by
  have h := hU.filter_box (fun j => Set.Icc (c j - r) (c j + r)) fun j => inferInstance
  convert h using 1
  ext v
  simp only [mem_band, InBand, Option.elim_none, true_and, Option.elim_some,
    radius_le_iff, Finset.mem_filter, Set.mem_Icc, abs_le]
  exact and_congr_right fun _ => forall_congr' fun j => by
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

omit [DecidableEq V] in
theorem cutCode_eq_zero_iff (x : V → Fin k → ℝ) (c : Fin k → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (σ : Equiv.Perm (Fin k)) (v : V) : cutCode x c r σ v = 0 ↔ radius x c v ≤ r := by
  let z := fun j => x v j - c j
  change code z r σ = 0 ↔ _
  rw [radius_le_iff]
  constructor
  · intro h j
    by_contra h'
    have hj : j ∈ activeAt z r := mem_activeAt.mpr ((ternary_zero_iff hr).not.mpr h')
    let A := activeAt z r
    have hA : A.Nonempty := ⟨j, hj⟩
    rw [code_eq_of_first (first_isFirst σ A hA)] at h
    exact (mem_activeAt.mp (first_isFirst σ A hA).1)
      ((mul_eq_zero.mp h).resolve_right (ne_of_gt (priorityWeight_pos σ _)))
  · intro h
    have hA : ¬ (activeAt z r).Nonempty := by
      rintro ⟨j, hj⟩
      exact (mem_activeAt.mp hj) ((ternary_zero_iff hr).mpr (h j))
    simp [code, hA]

omit [NeZero k] in
theorem priorityWeight_le (σ : Equiv.Perm (Fin k)) (j : Fin k) :
    priorityWeight σ j ≤ (k : ℤ) := by
  unfold priorityWeight
  omega

omit [NeZero k] in
theorem signed_priority_unique (σ : Equiv.Perm (Fin k)) {i j : Fin k} {s t : ℤ}
    (hs : s = -1 ∨ s = 1) (ht : t = -1 ∨ t = 1)
    (h : s * priorityWeight σ i = t * priorityWeight σ j) : i = j ∧ s = t := by
  have hi := priorityWeight_pos σ i
  have hj := priorityWeight_pos σ j
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    simp only [neg_mul, one_mul] at h
  all_goals
    first
    | omega
    | refine ⟨σ.injective (Fin.ext ?_), rfl⟩
      unfold priorityWeight at h
      omega

omit [DecidableEq V] [NeZero k] in
theorem cutCode_bounds (x : V → Fin k → ℝ) (c : Fin k → ℝ) (r : ℝ)
    (σ : Equiv.Perm (Fin k)) (v : V) : -(k : ℤ) ≤ cutCode x c r σ v ∧ cutCode x c r σ v ≤ k := by
  unfold cutCode code
  split_ifs with h
  · let j := first σ _ h
    let s := ternary r (x v j - c j)
    change -(k : ℤ) ≤ s * priorityWeight σ j ∧ s * priorityWeight σ j ≤ k
    have hp := priorityWeight_pos σ j
    have hk := priorityWeight_le σ j
    rcases ternary_cases r (x v j - c j) with ht | ht | ht
    all_goals change s = _ at ht; rw [ht]; simp <;> omega
  · omega

omit [DecidableEq V] in
theorem codeInterval_full (U : Finset V) (x : V → Fin k → ℝ) (c : Fin k → ℝ) (r : ℝ)
    (σ : Equiv.Perm (Fin k)) : codeInterval U (cutCode x c r σ) (-k : ℤ) k = U := by
  ext v
  exact mem_codeInterval.trans (and_iff_left (cutCode_bounds x c r σ v))

theorem ternary_eq_neg_one {r z : ℝ} : ternary r z = -1 ↔ z < -r := by
  unfold ternary
  split_ifs <;> simp_all

theorem ternary_eq_one {r z : ℝ} (hr : 0 ≤ r) : ternary r z = 1 ↔ r < z := by
  unfold ternary
  split_ifs <;> simp_all <;> linarith

omit [NeZero k] in
theorem first_iff_earlier_zero (σ : Equiv.Perm (Fin k)) (z : Fin k → ℝ) (r : ℝ) (i : Fin k) :
    IsFirst σ (activeAt z r) i ↔
      ternary r (z i) ≠ 0 ∧ ∀ j, σ j < σ i → ternary r (z j) = 0 := by
  constructor
  · intro h
    refine ⟨mem_activeAt.mp h.1, fun j hj => ?_⟩
    by_contra hz
    exact (not_le_of_gt hj) (h.2 j (mem_activeAt.mpr hz))
  · rintro ⟨hi, hj⟩
    refine ⟨mem_activeAt.mpr hi, fun j h => ?_⟩
    exact le_of_not_gt fun hl => (mem_activeAt.mp h) (hj j hl)

omit [NeZero k] in
theorem code_eq_signed_iff (σ : Equiv.Perm (Fin k)) (z : Fin k → ℝ) (r : ℝ)
    (i : Fin k) (s : ℤ) (hs : s = -1 ∨ s = 1) :
    code z r σ = s * priorityWeight σ i ↔
      ternary r (z i) = s ∧ ∀ j, σ j < σ i → ternary r (z j) = 0 := by
  have hs' : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  constructor
  · intro h
    have hA : (activeAt z r).Nonempty := by
      by_contra hn
      simp only [code, hn, dite_false] at h
      exact (mul_ne_zero hs' (ne_of_gt (priorityWeight_pos σ i))) h.symm
    let j := first σ _ hA
    have hj : IsFirst σ (activeAt z r) j := first_isFirst σ _ hA
    have hsign : ternary r (z j) = -1 ∨ ternary r (z j) = 1 := by
      rcases ternary_cases r (z j) with ht | ht | ht
      · exact Or.inl ht
      · exact ((mem_activeAt.mp hj.1) ht).elim
      · exact Or.inr ht
    rw [code_eq_of_first hj] at h
    obtain ⟨rfl, ht⟩ := signed_priority_unique σ hsign hs h
    exact ⟨ht, ((first_iff_earlier_zero σ z r j).mp hj).2⟩
  · rintro ⟨hsz, hj⟩
    have hi : IsFirst σ (activeAt z r) i := (first_iff_earlier_zero σ z r i).mpr
      ⟨hsz ▸ hs', hj⟩
    rw [code_eq_of_first hi, hsz]

omit [DecidableEq V] in
/-- A nonzero code restricts first the earlier coordinates and then one strict coordinate side. -/
theorem nonzero_fiber_box (x : V → Fin k → ℝ) (c : Fin k → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (σ : Equiv.Perm (Fin k)) {v : V} (hv : cutCode x c r σ v ≠ 0) :
    ∃ A : Fin k → Set ℝ, (∀ j, (A j).OrdConnected) ∧
      (∀ w, cutCode x c r σ w = cutCode x c r σ v ↔ ∀ j, x w j ∈ A j) ∧
      ∃ i, (∀ w, cutCode x c r σ w = cutCode x c r σ v → x w i < c i) ∨
        (∀ w, cutCode x c r σ w = cutCode x c r σ v → c i < x w i) := by
  let z := fun j => x v j - c j
  have hA : (activeAt z r).Nonempty := by
    by_contra hA
    exact hv (by simp [cutCode, z, code, hA])
  let i := first σ _ hA
  have hi : IsFirst σ (activeAt z r) i := first_isFirst σ _ hA
  let s := ternary r (z i)
  have hs : s = -1 ∨ s = 1 := by
    rcases ternary_cases r (z i) with ht | ht | ht
    · exact Or.inl ht
    · exact ((mem_activeAt.mp hi.1) ht).elim
    · exact Or.inr ht
  have he : cutCode x c r σ v = s * priorityWeight σ i := code_eq_of_first hi
  let side : Set ℝ := if s = -1 then Set.Iio (c i - r) else Set.Ioi (c i + r)
  have hside : side.OrdConnected := by
    unfold side
    split_ifs <;> infer_instance
  have hmem (t : ℝ) : t ∈ side ↔ ternary r (t - c i) = s := by
    rcases hs with ht | ht
    · simp only [side, ht, ite_true, Set.mem_Iio, ternary_eq_neg_one]
      constructor <;> intro h <;> linarith
    · simp only [side, ht, Int.reduceNeg, Int.reduceEq, ite_false, Set.mem_Ioi, ternary_eq_one hr]
      constructor <;> intro h <;> linarith
  let A := fun j => if j = i then side else
    if σ j < σ i then Set.Icc (c j - r) (c j + r) else Set.univ
  refine ⟨A, fun j => ?_, fun w => ?_, i, ?_⟩
  · unfold A
    split_ifs <;> first | exact hside | infer_instance
  · rw [he, cutCode, code_eq_signed_iff σ _ _ i s hs]
    have hI (j : Fin k) :
        x w j ∈ Set.Icc (c j - r) (c j + r) ↔ ternary r (x w j - c j) = 0 := by
      simp only [Set.mem_Icc, ternary_zero_iff hr, abs_le]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    constructor
    · rintro ⟨hwt, hwe⟩ j
      by_cases hj : j = i
      · subst j
        simpa [A, hmem] using hwt
      · by_cases hl : σ j < σ i
        · simpa [A, hj, hl, hI] using hwe j hl
        · simp [A, hj, hl]
    · intro hw
      refine ⟨by simpa [A, hmem] using hw i, fun j hj => ?_⟩
      have hne : j ≠ i := by rintro rfl; exact lt_irrefl _ hj
      simpa [A, hne, hj, hI] using hw j
  · rcases hs with ht | ht
    · left
      intro w hw
      rw [he, cutCode, code_eq_signed_iff σ _ _ i s (Or.inl ht)] at hw
      rw [ht, ternary_eq_neg_one] at hw
      linarith [hw.1]
    · right
      intro w hw
      rw [he, cutCode, code_eq_signed_iff σ _ _ i s (Or.inr ht)] at hw
      rw [ht, ternary_eq_one hr] at hw
      linarith [hw.1]

end

end DSPP.Logarithmic
