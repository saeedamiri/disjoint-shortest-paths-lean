import DSPP.Logarithmic.SimultaneousCut

open Classical

namespace DSPP.Sparse

open Logarithmic

noncomputable section

variable {k : ℕ}

private theorem harmonicReal_succ (n : ℕ) :
    harmonicReal (n + 1) = harmonicReal n + ((n : ℝ) + 1)⁻¹ := by
  rw [harmonicReal_eq, harmonicReal_eq, harmonic_succ]
  push_cast
  rfl

theorem harmonicReal_mono : Monotone harmonicReal := by
  apply monotone_nat_of_le_succ
  intro n
  rw [harmonicReal_succ]
  exact le_add_of_nonneg_right (by positivity)

@[simp] theorem harmonicReal_zero : harmonicReal 0 = 0 := by simp [harmonicReal]

private theorem harmonicReal_sub_lower {m n : ℕ} (hmn : m ≤ n) :
    ((n - m : ℕ) : ℝ) * (n : ℝ)⁻¹ ≤ harmonicReal n - harmonicReal m := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    simp [hm]
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with he | hlt
    · simp [he]
    have hmn' : m ≤ n := by omega
    have hsub : n + 1 - m = (n - m) + 1 := by omega
    have hi : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ ∨ n = 0 := by
      by_cases hn : n = 0
      · exact Or.inr hn
      · exact Or.inl (inv_anti₀ (by exact_mod_cast Nat.pos_of_ne_zero hn) (by exact_mod_cast Nat.le_succ n))
    have hle : ((n - m : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ)⁻¹) ≤
        ((n - m : ℕ) : ℝ) * (n : ℝ)⁻¹ := by
      rcases hi with hi | rfl
      · exact mul_le_mul_of_nonneg_left hi (by positivity)
      · simp
    rw [hsub, harmonicReal_succ]
    push_cast at hle ⊢
    nlinarith only [hle.trans (ih hmn')]

/-- First element of a priority-ordered set, with `none` for the empty set. -/
def priorityFirst (σ : Equiv.Perm (Fin k)) (A : Finset (Fin k)) : Option (Fin k) :=
  if hn : A.Nonempty then some (first σ A hn) else none

theorem priorityFirst_eq_some {σ : Equiv.Perm (Fin k)} {A : Finset (Fin k)} {j : Fin k} :
    priorityFirst σ A = some j ↔ IsFirst σ A j := by
  by_cases hn : A.Nonempty
  · rw [priorityFirst, dite_eq_left hn, Option.some.injEq]
    exact ⟨fun h => h ▸ first_isFirst σ A hn, fun h => (first_isFirst σ A hn).eq h⟩
  · simp [priorityFirst, Finset.not_nonempty_iff_eq_empty.mp hn, IsFirst]

@[simp] theorem priorityFirst_empty (σ : Equiv.Perm (Fin k)) :
    priorityFirst σ ∅ = none := by simp [priorityFirst]

theorem priorityFirst_eq_none {σ : Equiv.Perm (Fin k)} {A : Finset (Fin k)} :
    priorityFirst σ A = none ↔ A = ∅ := by
  by_cases hn : A.Nonempty
  · simp [priorityFirst, hn, hn.ne_empty]
  · simp [priorityFirst, Finset.not_nonempty_iff_eq_empty.mp hn]

theorem sum_first_indicator {A : Finset (Fin k)} {j : Fin k} (hj : j ∈ A) :
    (∑ σ : Equiv.Perm (Fin k), indicator (IsFirst σ A j)) =
      (Fintype.card (Equiv.Perm (Fin k)) : ℝ) * (A.card : ℝ)⁻¹ := by
  rw [sum_indicator_filter, ← div_eq_mul_inv]
  change ((firstOrders A j).card : ℝ) = _
  apply (eq_div_iff (by exact_mod_cast (Finset.card_pos.mpr ⟨j, hj⟩).ne')).2
  rw [mul_comm]
  exact_mod_cast firstOrders_partition hj

/-- For a nested pair, an order can change its first element only through the added members. -/
theorem sum_first_change_le_of_subset {A B : Finset (Fin k)} (hAB : A ⊆ B) :
    (∑ σ : Equiv.Perm (Fin k), indicator (priorityFirst σ A ≠ priorityFirst σ B)) ≤
      (Fintype.card (Equiv.Perm (Fin k)) : ℝ) * (harmonicReal B.card - harmonicReal A.card) := by
  let K := (Fintype.card (Equiv.Perm (Fin k)) : ℝ)
  have hcard : (B \ A).card = B.card - A.card := Finset.card_sdiff_of_subset hAB
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin k), ∑ j ∈ B \ A, indicator (IsFirst σ B j) := by
      apply Finset.sum_le_sum
      intro σ _
      by_cases h : priorityFirst σ A ≠ priorityFirst σ B
      · rw [show indicator (priorityFirst σ A ≠ priorityFirst σ B) = 1 by simp [indicator, h]]
        have hn : B.Nonempty := by
          by_contra he
          have hb := Finset.not_nonempty_iff_eq_empty.mp he
          have ha : A = ∅ := Finset.subset_empty.mp (hb ▸ hAB)
          simp [ha, hb] at h
        let j := first σ B hn
        have hj : IsFirst σ B j := first_isFirst σ B hn
        have hja : j ∉ A := by
          intro hja
          have hA : IsFirst σ A j := ⟨hja, fun i hi => hj.2 i (hAB hi)⟩
          exact h (priorityFirst_eq_some.mpr hA |>.trans (priorityFirst_eq_some.mpr hj).symm)
        have hmem : j ∈ B \ A := Finset.mem_sdiff.mpr ⟨hj.1, hja⟩
        rw [show (1 : ℝ) = indicator (IsFirst σ B j) by simp [indicator, hj]]
        exact Finset.single_le_sum (fun i _ => indicator_nonneg (IsFirst σ B i)) hmem
      · simp only [not_ne_iff.mp h, ne_eq, not_true_eq_false, indicator, ite_false]
        exact Finset.sum_nonneg fun j _ => indicator_nonneg _
    _ = ∑ j ∈ B \ A, ∑ σ : Equiv.Perm (Fin k), indicator (IsFirst σ B j) := Finset.sum_comm
    _ = K * (((B.card - A.card : ℕ) : ℝ) * (B.card : ℝ)⁻¹) := by
      simp_rw [Finset.sum_congr rfl (fun j hj => sum_first_indicator (Finset.mem_sdiff.mp hj).1)]
      simp only [Finset.sum_const, nsmul_eq_mul, hcard]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonicReal_sub_lower (Finset.card_le_card hAB)) (by positivity)

/-- Insert the new set's members before deleting any old members. The sum of the
two harmonic increments bounds the count of orders whose first element changes. -/
theorem sum_first_change_le (A B : Finset (Fin k)) :
    (∑ σ : Equiv.Perm (Fin k), indicator (priorityFirst σ A ≠ priorityFirst σ B)) ≤
      (Fintype.card (Equiv.Perm (Fin k)) : ℝ) *
        (2 * (harmonicReal (A ∪ B).card - harmonicReal A.card) +
          (harmonicReal A.card - harmonicReal B.card)) := by
  let M := A ∪ B
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin k), (indicator (priorityFirst σ A ≠ priorityFirst σ M) +
        indicator (priorityFirst σ B ≠ priorityFirst σ M)) := by
      apply Finset.sum_le_sum
      intro σ _
      apply indicator_le_add_of_imp
      intro h
      by_cases he : priorityFirst σ A = priorityFirst σ M
      · exact Or.inr (by intro h'; exact h (he.trans h'.symm))
      · exact Or.inl he
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      have hA := sum_first_change_le_of_subset (k := k) (Finset.subset_union_left (s₁ := A) (s₂ := B))
      have hB := sum_first_change_le_of_subset (k := k) (Finset.subset_union_right (s₁ := A) (s₂ := B))
      linarith only [hA, hB]

private def rankPrefix (τ : Equiv.Perm (Fin k)) (m : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun j => (τ j : ℕ) < m

private theorem rankPrefix_card (τ : Equiv.Perm (Fin k)) {m : ℕ} (hm : m ≤ k) :
    (rankPrefix τ m).card = m := by
  have h : (rankPrefix τ m).image (fun j => (τ j : ℕ)) = Finset.range m := by
    ext t
    simp only [Finset.mem_image, rankPrefix, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro ht
      refine ⟨τ.symm ⟨t, ht.trans_le hm⟩, ?_, ?_⟩ <;> simp [ht]
  have hi : Function.Injective (fun j => (τ j : ℕ)) := Fin.val_injective.comp τ.injective
  rw [← Finset.card_image_of_injective _ hi, h, Finset.card_range]

private theorem rankPrefix_succ (τ : Equiv.Perm (Fin k)) {m : ℕ} (hm : m < k) :
    rankPrefix τ (m + 1) = insert (τ.symm ⟨m, hm⟩) (rankPrefix τ m) := by
  ext i
  have hz : i = τ.symm ⟨m, hm⟩ ↔ (τ i : ℕ) = m := by
    rw [Equiv.eq_symm_apply]
    exact Fin.ext_iff
  simp only [rankPrefix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hz]
  omega

private theorem harmonic_rankPrefix (τ : Equiv.Perm (Fin k)) (A : Finset (Fin k))
    {m : ℕ} (hm : m ≤ k) :
    harmonicReal (A ∪ rankPrefix τ m).card - harmonicReal A.card ≤
      ∑ j ∈ rankPrefix τ m \ A, (((τ j : ℕ) : ℝ) + 1)⁻¹ := by
  induction m with
  | zero => simp [rankPrefix]
  | succ m ih =>
    have hmk : m < k := by omega
    let j := τ.symm ⟨m, hmk⟩
    let P := rankPrefix τ m
    have hjs : (τ j : ℕ) = m := by simp [j]
    have hjp : j ∉ P := by simp [P, rankPrefix, hjs]
    have hsucc : rankPrefix τ (m + 1) = insert j P := rankPrefix_succ τ hmk
    have hE := ih (by omega)
    rw [hsucc]
    by_cases hja : j ∈ A
    · have h₁ : A ∪ insert j P = A ∪ P := by ext i; simp only [Finset.mem_union, Finset.mem_insert]; grind
      have h₂ : insert j P \ A = P \ A := by ext i; simp only [Finset.mem_sdiff, Finset.mem_insert]; grind
      rwa [h₁, h₂]
    · have hnot : j ∉ A ∪ P := by simp [hja, hjp]
      have h₁ : A ∪ insert j P = insert j (A ∪ P) := by ext i; simp only [Finset.mem_union, Finset.mem_insert]; grind
      have h₂ : insert j P \ A = insert j (P \ A) := by ext i; simp only [Finset.mem_sdiff, Finset.mem_insert]; grind
      have hnot' : j ∉ P \ A := by simp [hjp]
      have hcard : m ≤ (A ∪ P).card := by
        rw [← rankPrefix_card τ (show m ≤ k by omega)]
        exact Finset.card_le_card Finset.subset_union_right
      have hrec : (((A ∪ P).card : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hcard)
      rw [h₁, h₂, Finset.card_insert_of_notMem hnot, Finset.sum_insert hnot', harmonicReal_succ, hjs]
      linarith only [hrec, hE]

/-- The insertion cost is bounded by the reciprocal head ranks of the new members. -/
theorem harmonic_insert_bound (z : Fin k → ℝ) (r : ℝ) (A : Finset (Fin k))
    (τ : Equiv.Perm (Fin k)) (hτ : ∀ i j, τ i ≤ τ j → z j ≤ z i) :
    harmonicReal (A ∪ Finset.univ.filter (fun j => r < z j)).card - harmonicReal A.card ≤
      ∑ j ∈ Finset.univ.filter (fun j => r < z j) \ A, (((τ j : ℕ) : ℝ) + 1)⁻¹ := by
  let B : Finset (Fin k) := Finset.univ.filter (fun j => r < z j)
  have hB : B = rankPrefix τ B.card := by
    have hc : B.card ≤ k := by simpa using B.card_le_univ
    apply Finset.eq_of_subset_of_card_le _ (by rw [rankPrefix_card τ hc])
    intro j hj
    simp only [rankPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
    have hp : rankPrefix τ ((τ j : ℕ) + 1) ⊆ B := by
      intro i hi
      have hii : (τ i : ℕ) < (τ j : ℕ) + 1 := (Finset.mem_filter.mp hi).2
      have hji : z j ≤ z i := hτ i j (by change (τ i : ℕ) ≤ (τ j : ℕ); omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hj).2).trans_le hji⟩
    have hm : (τ j : ℕ) + 1 ≤ k := (τ j).isLt
    have := Finset.card_le_card hp
    rw [rankPrefix_card τ hm] at this
    omega
  change harmonicReal (A ∪ B).card - harmonicReal A.card ≤ ∑ j ∈ B \ A, _
  have h := harmonic_rankPrefix τ A (m := B.card) (by simpa using B.card_le_univ)
  rwa [← hB] at h

end

end DSPP.Sparse
