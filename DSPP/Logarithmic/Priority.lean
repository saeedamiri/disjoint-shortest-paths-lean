import DSPP.Logarithmic.RadiusAverage

open Classical

namespace DSPP.Logarithmic

noncomputable section

variable {k : ℕ}

/-- A cutoff coordinate is below, inside, or above the closed interval. -/
def ternary (r z : ℝ) : ℤ := if z < -r then -1 else if r < z then 1 else 0

theorem ternary_cases (r z : ℝ) : ternary r z = -1 ∨ ternary r z = 0 ∨ ternary r z = 1 := by
  unfold ternary
  split_ifs <;> simp

theorem ternary_zero_iff {r z : ℝ} (_hr : 0 ≤ r) : ternary r z = 0 ↔ |z| ≤ r := by
  unfold ternary
  rw [abs_le]
  split_ifs <;> simp_all

theorem ternary_increase_threshold {r a b : ℝ} (ha : r ≠ a) (hb : r ≠ -b)
    (h : ternary r a < ternary r b) : (-b < r ∧ r < -a) ∨ (a < r ∧ r < b) := by
  unfold ternary at h
  split_ifs at h <;> try omega
  all_goals first
    | (left; exact ⟨lt_of_le_of_ne (by linarith) hb.symm, by linarith⟩)
    | (right; exact ⟨lt_of_le_of_ne (by linarith) ha.symm, by linarith⟩)

/-- A priority permutation maps a coordinate to its zero-based rank in the order. -/
def IsFirst (σ : Equiv.Perm (Fin k)) (A : Finset (Fin k)) (j : Fin k) : Prop :=
  j ∈ A ∧ ∀ h ∈ A, σ j ≤ σ h

theorem IsFirst.eq {σ : Equiv.Perm (Fin k)} {A : Finset (Fin k)} {j h : Fin k}
    (hj : IsFirst σ A j) (hh : IsFirst σ A h) : j = h :=
  σ.injective (le_antisymm (hj.2 _ hh.1) (hh.2 _ hj.1))

noncomputable def first (σ : Equiv.Perm (Fin k)) (A : Finset (Fin k)) (hA : A.Nonempty) : Fin k :=
  σ.symm ((A.image σ).min' (hA.image σ))

theorem first_isFirst (σ : Equiv.Perm (Fin k)) (A : Finset (Fin k)) (hA : A.Nonempty) :
    IsFirst σ A (first σ A hA) := by
  unfold first
  constructor
  · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp ((A.image σ).min'_mem (hA.image σ))
    rw [← he, Equiv.symm_apply_apply]
    exact hj
  · intro j hj
    rw [Equiv.apply_symm_apply]
    exact (A.image σ).min'_le _ (Finset.mem_image_of_mem _ hj)

/-- The number of priority orders with a given first element of a fixed active set. -/
noncomputable def firstOrders (A : Finset (Fin k)) (j : Fin k) : Finset (Equiv.Perm (Fin k)) :=
  Finset.univ.filter fun σ => IsFirst σ A j

theorem firstOrders_card_eq {A : Finset (Fin k)} {j h : Fin k} (hj : j ∈ A) (hh : h ∈ A) :
    (firstOrders A j).card = (firstOrders A h).card := by
  let τ : Equiv.Perm (Fin k) := Equiv.swap j h
  have hτ (i : Fin k) : τ i ∈ A ↔ i ∈ A := by
    by_cases hij : i = j
    · subst i; simp [τ, hj, hh]
    · by_cases hih : i = h
      · subst i; simp [τ, hj, hh]
      · rw [Equiv.swap_apply_of_ne_of_ne hij hih]
  let e : Equiv.Perm (Equiv.Perm (Fin k)) :=
    { toFun := fun σ => τ.trans σ
      invFun := fun σ => τ.trans σ
      left_inv := fun σ => by ext i; simp [τ]
      right_inv := fun σ => by ext i; simp [τ] }
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  apply Fintype.card_congr
  apply e.subtypeEquiv
  intro σ
  simp only [firstOrders, Finset.mem_filter, Finset.mem_univ, true_and]
  change IsFirst σ A j ↔ IsFirst (τ.trans σ) A h
  unfold IsFirst
  simp only [hj, hh, true_and, Equiv.trans_apply, show τ h = j by simp [τ]]
  constructor
  · exact fun hs i hi => hs (τ i) ((hτ i).2 hi)
  · intro hs i hi
    have h' := hs (τ i) ((hτ i).2 hi)
    simpa [τ] using h'

theorem firstOrders_partition {A : Finset (Fin k)} {j : Fin k} (hj : j ∈ A) :
    A.card * (firstOrders A j).card = Fintype.card (Equiv.Perm (Fin k)) := by
  let firstOf (σ : Equiv.Perm (Fin k)) : Fin k := first σ A ⟨j, hj⟩
  have hpart : (Finset.univ : Finset (Equiv.Perm (Fin k))).card =
      ∑ h ∈ A, (Finset.univ.filter fun σ => firstOf σ = h).card :=
    Finset.card_eq_sum_card_fiberwise (f := firstOf) fun σ _ => (first_isFirst σ A ⟨j, hj⟩).1
  have hset (h : Fin k) : (Finset.univ.filter fun σ => firstOf σ = h) = firstOrders A h := by
    ext σ
    simp only [firstOrders, Finset.mem_filter, Finset.mem_univ, true_and]
    have hs := first_isFirst σ A ⟨j, hj⟩
    constructor
    · intro he
      change first σ A _ = h at he
      exact he ▸ hs
    · exact hs.eq
  calc
    _ = ∑ h ∈ A, (firstOrders A j).card := by simp
    _ = ∑ h ∈ A, (firstOrders A h).card := Finset.sum_congr rfl fun h hh => firstOrders_card_eq hj hh
    _ = _ := by simpa only [hset, Finset.card_univ] using hpart.symm

def activeAt (z : Fin k → ℝ) (r : ℝ) : Finset (Fin k) :=
  Finset.univ.filter fun j => ternary r (z j) ≠ 0

theorem mem_activeAt {z : Fin k → ℝ} {r : ℝ} {j : Fin k} :
    j ∈ activeAt z r ↔ ternary r (z j) ≠ 0 := by simp [activeAt]

def priorityWeight (σ : Equiv.Perm (Fin k)) (j : Fin k) : ℤ := (k : ℤ) - (σ j : ℕ)

theorem priorityWeight_pos (σ : Equiv.Perm (Fin k)) (j : Fin k) : 0 < priorityWeight σ j := by
  have h := (σ j).isLt
  unfold priorityWeight
  omega

theorem priorityWeight_antitone {σ : Equiv.Perm (Fin k)} {i j : Fin k} (h : σ i < σ j) :
    priorityWeight σ j < priorityWeight σ i := by
  change (σ i : ℕ) < (σ j : ℕ) at h
  unfold priorityWeight
  omega

/-- The signed priority of the first violating coordinate, or zero. -/
noncomputable def code (z : Fin k → ℝ) (r : ℝ) (σ : Equiv.Perm (Fin k)) : ℤ :=
  if h : (activeAt z r).Nonempty then
    let j := first σ (activeAt z r) h
    ternary r (z j) * priorityWeight σ j
  else 0

theorem code_eq_of_first {z : Fin k → ℝ} {r : ℝ} {σ : Equiv.Perm (Fin k)} {j : Fin k}
    (h : IsFirst σ (activeAt z r) j) : code z r σ = ternary r (z j) * priorityWeight σ j := by
  have hn : (activeAt z r).Nonempty := ⟨j, h.1⟩
  rw [code, dite_eq_left hn, (first_isFirst σ _ hn).eq h]

theorem code_bounds_of_front {z w : Fin k → ℝ} {r : ℝ} {σ : Equiv.Perm (Fin k)} {j : Fin k}
    (h : IsFirst σ (activeAt z r ∪ activeAt w r) j) :
    (ternary r (z j) ≠ 0 → code z r σ = ternary r (z j) * priorityWeight σ j) ∧
    (ternary r (z j) = 0 → -priorityWeight σ j < code z r σ ∧
      code z r σ < priorityWeight σ j) := by
  constructor
  · intro ht
    exact code_eq_of_first ⟨mem_activeAt.mpr ht, fun i hi => h.2 i (Finset.mem_union_left _ hi)⟩
  · intro ht
    unfold code
    split_ifs with hn
    · let i := first σ (activeAt z r) hn
      have hi : i ∈ activeAt z r := (first_isFirst σ (activeAt z r) hn).1
      have hle := h.2 i (Finset.mem_union_left _ hi)
      have hne : σ j ≠ σ i := by
        intro he
        have he' := σ.injective he
        rw [← he'] at hi
        exact (mem_activeAt.mp hi) ht
      have hlt := priorityWeight_antitone (lt_of_le_of_ne hle hne)
      have hp := priorityWeight_pos σ i
      change -priorityWeight σ j < ternary r (z i) * priorityWeight σ i ∧
        ternary r (z i) * priorityWeight σ i < priorityWeight σ j
      rcases ternary_cases r (z i) with he | he | he <;> rw [he] <;> simp <;> omega
    · have hp := priorityWeight_pos σ j
      omega

/-- An increase in the signed code forces a ternary increase at the first active coordinate. -/
theorem code_increase_first {z w : Fin k → ℝ} {r : ℝ} {σ : Equiv.Perm (Fin k)}
    (h : code z r σ < code w r σ) :
    ∃ j, IsFirst σ (activeAt z r ∪ activeAt w r) j ∧ ternary r (z j) < ternary r (w j) := by
  let A := activeAt z r ∪ activeAt w r
  by_cases hA : A.Nonempty
  · let j := first σ A hA
    have hf : IsFirst σ (activeAt z r ∪ activeAt w r) j := first_isFirst σ A hA
    refine ⟨j, hf, ?_⟩
    obtain ⟨hz, hz₀⟩ := code_bounds_of_front (j := j) hf
    have hsym : IsFirst σ (activeAt w r ∪ activeAt z r) j := by simpa [Finset.union_comm] using hf
    obtain ⟨hw, hw₀⟩ := code_bounds_of_front (j := j) hsym
    have hp := priorityWeight_pos σ j
    have hnonzero : ternary r (z j) ≠ 0 ∨ ternary r (w j) ≠ 0 := by
      simpa only [A, Finset.mem_union, mem_activeAt] using hf.1
    rcases ternary_cases r (z j) with he | he | he <;>
      rcases ternary_cases r (w j) with he' | he' | he' <;>
      simp [he, he'] at hz hz₀ hw hw₀ hnonzero ⊢ <;> omega
  · have hz : ¬ (activeAt z r).Nonempty := fun ⟨j, hj⟩ => hA ⟨j, Finset.mem_union_left _ hj⟩
    have hw : ¬ (activeAt w r).Nonempty := fun ⟨j, hj⟩ => hA ⟨j, Finset.mem_union_right _ hj⟩
    simp [code, hz, hw] at h

end

end DSPP.Logarithmic
