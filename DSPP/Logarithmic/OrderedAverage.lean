import DSPP.Logarithmic.Priority
import DSPP.Logarithmic.Filled

open Classical

namespace DSPP.Logarithmic

noncomputable section

variable {k : ℕ}

theorem exists_decreasing_rank (m : Fin k → ℝ) :
    ∃ τ : Equiv.Perm (Fin k), ∀ i j, τ i ≤ τ j → m j ≤ m i := by
  let key : Fin k → Lex (ℝ × Fin k) := fun j => toLex (-m j, j)
  have hinj : Function.Injective key := fun _ _ h => congrArg (fun t => (ofLex t).2) h
  let S := Finset.univ.image key
  have hc : S.card = k := by simp [S, Finset.card_image_of_injective _ hinj]
  let e : Fin k ≃ S := Equiv.ofBijective (fun j => ⟨key j, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun ⟨_, h⟩ => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
      exact ⟨j, rfl⟩⟩
  let ο := S.orderIsoOfFin hc
  refine ⟨e.trans ο.symm.toEquiv, fun i j h => ?_⟩
  have hkey : key i ≤ key j := ο.symm.le_iff_le.mp h
  change toLex (-m i, i) ≤ toLex (-m j, j) at hkey
  rcases Prod.Lex.toLex_le_toLex.mp hkey with hlt | ⟨he, _⟩ <;> linarith

theorem rank_le_active_card {z w : Fin k → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (τ : Equiv.Perm (Fin k))
    (hτ : ∀ i j, τ i ≤ τ j → max |z j| |w j| ≤ max |z i| |w i|)
    {j : Fin k} (hj : j ∈ activeAt z r ∪ activeAt w r) :
    (τ j : ℕ) + 1 ≤ (activeAt z r ∪ activeAt w r).card := by
  have hactive (i : Fin k) : i ∈ activeAt z r ∪ activeAt w r ↔ r < max |z i| |w i| := by
    simp only [Finset.mem_union, mem_activeAt, ne_eq, ternary_zero_iff hr, not_le, lt_max_iff]
  let A := activeAt z r ∪ activeAt w r
  let I := (Finset.univ : Finset (Fin k)).filter fun i => τ i ≤ τ j
  have hI : I.image τ = Finset.Iic (τ j) := by
    ext p
    simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hp; exact ⟨τ.symm p, by simpa using hp, τ.apply_symm_apply p⟩
  have hc : I.card = (τ j : ℕ) + 1 := by
    rw [← Finset.card_image_of_injective I τ.injective, hI, Fin.card_Iic]
  rw [← hc]
  apply Finset.card_le_card
  intro i hi
  exact (hactive i).2 (((hactive j).1 hj).trans_le (hτ i j (Finset.mem_filter.mp hi).2))

theorem sum_indicator_filter {ι : Type*} (S : Finset ι) (P : ι → Prop) :
    ∑ i ∈ S, indicator (P i) = ((S.filter P).card : ℝ) := by
  simp only [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : P i <;> simp [indicator, hi]

/-- Count increases over all priority orders at a fixed radius, using the decreasing
deviation rank to bound the probability of being first among active coordinates. -/
theorem sum_code_increases_le (z w : Fin k → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (τ : Equiv.Perm (Fin k))
    (hτ : ∀ i j, τ i ≤ τ j → max |z j| |w j| ≤ max |z i| |w i|) :
    (∑ σ : Equiv.Perm (Fin k), indicator (code z r σ < code w r σ)) ≤
      ∑ j : Fin k, ((Fintype.card (Equiv.Perm (Fin k)) : ℝ) / ((τ j : ℕ) + 1)) *
        indicator (ternary r (z j) < ternary r (w j)) := by
  let A := activeAt z r ∪ activeAt w r
  let T := fun j => ternary r (z j) < ternary r (w j)
  let P := fun (σ : Equiv.Perm (Fin k)) (j : Fin k) => IsFirst σ A j ∧ T j
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin k), ∑ j, indicator (P σ j) := by
      apply Finset.sum_le_sum
      intro σ _
      by_cases hi : code z r σ < code w r σ
      · obtain ⟨j, hj⟩ := code_increase_first hi
        have hone : indicator (P σ j) = 1 := by simp [indicator, P, A, T, hj]
        rw [show indicator (code z r σ < code w r σ) = 1 by simp [indicator, hi], ← hone]
        exact Finset.single_le_sum (fun i _ => indicator_nonneg (P σ i)) (Finset.mem_univ j)
      · simp only [indicator, ite_eq_right hi]
        exact Finset.sum_nonneg fun i _ => indicator_nonneg (P σ i)
    _ = ∑ j, ∑ σ : Equiv.Perm (Fin k), indicator (P σ j) := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      by_cases ht : T j
      · have hj : j ∈ A := by
          simp only [A, Finset.mem_union, mem_activeAt]
          by_contra! h
          simp [T, h.1, h.2] at ht
        have hq := rank_le_active_card hr τ hτ hj
        have hf := firstOrders_partition hj
        have hle : ((τ j : ℕ) + 1) * (firstOrders A j).card ≤ Fintype.card (Equiv.Perm (Fin k)) :=
          (Nat.mul_le_mul_right _ hq).trans_eq hf
        change (∑ σ : Equiv.Perm (Fin k), indicator (IsFirst σ A j ∧ T j)) ≤ _ * indicator (T j)
        rw [show indicator (T j) = 1 by simp [indicator, ht], mul_one]
        simp only [ht, and_true]
        rw [sum_indicator_filter]
        change ((firstOrders A j).card : ℝ) ≤ _
        apply (le_div_iff₀ (by positivity)).2
        have hcast : (((τ j : ℕ) : ℝ) + 1) * ((firstOrders A j).card : ℝ) ≤
            (Fintype.card (Equiv.Perm (Fin k)) : ℝ) := by exact_mod_cast hle
        rwa [mul_comm]
      · change (∑ σ : Equiv.Perm (Fin k), indicator (IsFirst σ A j ∧ T j)) ≤ _ * indicator (T j)
        simp [ht, indicator]

variable {a b : ℝ} {excluded : Finset ℝ} (grid : RadiusGrid a b excluded)

theorem weighted_ternary_increase {z w : ℝ} (hab : a < b)
    (hz : z ∈ excluded) (hw : w ∈ excluded) (hnz : -z ∈ excluded) (hnw : -w ∈ excluded)
    {l : ℝ} (hl : 0 ≤ l) (hd : w - z ≤ l) :
    grid.weighted (fun r => indicator (ternary r z < ternary r w)) ≤ 2 * l := by
  by_cases he : z ≤ w
  · let f := fun r => indicator (-w < r ∧ r < -z)
    let g := fun r => indicator (z < r ∧ r < w)
    have hle : grid.weighted (fun r => indicator (ternary r z < ternary r w)) ≤
        grid.weighted f + grid.weighted g := by
      rw [← grid.weighted_add]
      apply grid.weighted_mono _ _ hab
      intro r _ _ hn
      have hz' : r ≠ z := fun h => hn (h ▸ hz)
      have hw' : r ≠ -w := fun h => hn (h ▸ hnw)
      exact indicator_le_add_of_imp (ternary_increase_threshold hz' hw')
    have hf : grid.weighted f ≤ -z - -w := grid.weighted_interval hnw hnz (by linarith)
    have hg : grid.weighted g ≤ w - z := grid.weighted_interval hz hw he
    linarith
  · have hle : grid.weighted (fun r => indicator (ternary r z < ternary r w)) ≤
        grid.weighted (fun _ => 0) := by
      apply grid.weighted_mono _ _ hab
      intro r _ _ hn
      have hz' : r ≠ z := fun h => hn (h ▸ hz)
      have hw' : r ≠ -w := fun h => hn (h ▸ hnw)
      have hi : ¬ (ternary r z < ternary r w) := by
        intro h
        rcases ternary_increase_threshold hz' hw' h with h | h <;> linarith
      simp [indicator, hi]
    rw [grid.weighted_const hab, mul_zero] at hle
    linarith

/-- Expected code increases on one arc, multiplied by the radius range length and the
number of priority permutations. -/
theorem weighted_code_increases (z w : Fin k → ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hz : ∀ j, z j ∈ excluded ∧ -(z j) ∈ excluded)
    (hw : ∀ j, w j ∈ excluded ∧ -(w j) ∈ excluded)
    {l : ℝ} (hl : 0 ≤ l) (hd : ∀ j, w j - z j ≤ l) :
    grid.weighted (fun r => ∑ σ : Equiv.Perm (Fin k), indicator (code z r σ < code w r σ)) ≤
      (Fintype.card (Equiv.Perm (Fin k)) : ℝ) * (2 * l) *
        (∑ j : Fin k, (((j : ℕ) : ℝ) + 1)⁻¹) := by
  obtain ⟨τ, hτ⟩ := exists_decreasing_rank (fun j => max |z j| |w j|)
  let K := (Fintype.card (Equiv.Perm (Fin k)) : ℝ)
  let q := fun j : Fin k => (((j : ℕ) : ℝ) + 1)
  let hcoef := fun j => K / q (τ j)
  let inc := fun j r => indicator (ternary r (z j) < ternary r (w j))
  calc
    _ ≤ grid.weighted (fun r => ∑ j : Fin k, hcoef j * inc j r) := by
      apply grid.weighted_mono _ _ hab
      exact fun r hr _ _ => sum_code_increases_le z w (ha.trans hr.le) τ hτ
    _ = ∑ j : Fin k, hcoef j * grid.weighted (inc j) := by
      rw [grid.weighted_sum]
      exact Finset.sum_congr rfl fun j _ => grid.weighted_mul _ _
    _ ≤ ∑ j : Fin k, hcoef j * (2 * l) := by
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (weighted_ternary_increase grid hab (hz j).1 (hw j).1 (hz j).2 (hw j).2 hl (hd j))
        (by positivity)
    _ = _ := by
      simp only [hcoef, K, div_eq_mul_inv]
      calc
        _ = ∑ j : Fin k, (Fintype.card (Equiv.Perm (Fin k)) : ℝ) * (2 * l) * (q (τ j))⁻¹ :=
          Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by rw [← Finset.mul_sum]; congr 1; exact Equiv.sum_comp τ (fun j => (q j)⁻¹)

end

end DSPP.Logarithmic
