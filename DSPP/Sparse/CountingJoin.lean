import DSPP.Sparse.CountingNetwork
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Cast.Order.Ring

namespace DSPP.Sparse

open scoped BigOperators

/-- Each setting supplies one word for every neighboring group. Within a group,
`accept` tests all child table bits and all equalities internal to the group. -/
structure CountingJoin (g : ℕ) where
  length : Fin g → ℕ
  legal : Fin g → List Bool → Bool
  accept : Fin g → List Bool → Bool
  capacity : Fin g → Fin g → ℕ
  label : Fin g → Fin g → List Bool → List Bool

namespace CountingJoin

variable {g : ℕ} (J : CountingJoin g)

private def indicator (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

def network : CountingNetwork g where
  length := J.length
  legal := J.legal
  weight a x := indicator (J.accept a x = true)
  capacity := J.capacity
  interaction a b x y := indicator (J.label a b x = J.label b a y)
  factor a b x θ := indicator (J.label a b x = θ)

structure Valid (P : ℕ) : Prop where
  positiveBudget : 1 ≤ P
  lengthBound : ∀ a, J.length a ≤ P
  capacityBound : ∀ a, ∑ b ∈ Finset.univ.erase a, J.capacity a b ≤ P
  symmetricCapacity : ∀ a b, J.capacity a b = J.capacity b a
  labelLength : ∀ a b, a ≠ b → ∀ x ∈ J.network.settings a,
    (J.label a b x).length = J.capacity a b

private theorem indicator_abs_lt_two (p : Prop) [Decidable p] : |indicator p| < 2 := by
  by_cases hp : p <;> simp [indicator, hp, abs_of_nonneg]

theorem network_valid {P : ℕ} (h : J.Valid P) : J.network.Valid P 1 := by
  refine ⟨h.positiveBudget, Nat.le_refl _, h.lengthBound, h.capacityBound,
    h.symmetricCapacity, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b _ x _ y _
    by_cases he : J.label a b x = J.label b a y
    · simp [network, indicator, he]
    · simp [network, indicator, he, Ne.symm he]
  · intro a b hab x hx y _
    change indicator (J.label a b x = J.label b a y) =
      ∑ θ ∈ bitWords (J.capacity a b),
        indicator (J.label a b x = θ) * indicator (J.label b a y = θ)
    rw [Finset.sum_eq_single (J.label a b x)]
    · by_cases he : J.label a b x = J.label b a y
      · simp [indicator, he]
      · simp [indicator, he, Ne.symm he]
    · intro θ _ hθ
      simp [indicator, Ne.symm hθ]
    · simp [h.labelLength a b hab x hx]
  · intro a x _
    simpa [network] using indicator_abs_lt_two (J.accept a x = true)
  · intro a b _ x _ y _
    simpa [network] using indicator_abs_lt_two (J.label a b x = J.label b a y)
  · intro a b _ x _ θ _
    simpa [network] using indicator_abs_lt_two (J.label a b x = θ)

def Accepted (z : Fin g → List Bool) : Prop :=
  (∀ a, J.accept a (z a) = true) ∧
  (∀ p ∈ CountingNetwork.pairs g, J.label p.1 p.2 (z p.1) = J.label p.2 p.1 (z p.2))

instance (z : Fin g → List Bool) : Decidable (J.Accepted z) := by
  unfold Accepted
  infer_instance

private theorem weight_product (z : Fin g → List Bool) :
    (∏ a, J.network.weight a (z a)) *
      (∏ p ∈ CountingNetwork.pairs g, J.network.interaction p.1 p.2 (z p.1) (z p.2)) =
      indicator (J.Accepted z) := by
  by_cases h : J.Accepted z
  · have hweight : (∏ a, J.network.weight a (z a)) = 1 :=
      Finset.prod_eq_one fun a _ => by simp [network, indicator, h.1 a]
    have hinter :
        (∏ p ∈ CountingNetwork.pairs g, J.network.interaction p.1 p.2 (z p.1) (z p.2)) = 1 :=
      Finset.prod_eq_one fun p hp => by simp [network, indicator, h.2 p hp]
    simp [hweight, hinter, indicator, h]
  · simp only [indicator, h, ↓reduceIte]
    by_cases hw : ∀ a, J.accept a (z a) = true
    · have hbad : ¬ ∀ p ∈ CountingNetwork.pairs g,
          J.label p.1 p.2 (z p.1) = J.label p.2 p.1 (z p.2) := fun he => h ⟨hw, he⟩
      push Not at hbad
      obtain ⟨p, hp, hn⟩ := hbad
      rw [Finset.prod_eq_zero hp (by simp [network, indicator, hn]), mul_zero]
    · push Not at hw
      obtain ⟨a, ha⟩ := hw
      rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [network, indicator, ha]), zero_mul]

theorem value_eq_count : J.network.value =
    ((Fintype.piFinset J.network.settings).filter (J.Accepted ·)).card := by
  simp [CountingNetwork.value, weight_product, indicator]

theorem value_pos_iff : 0 < J.network.value ↔
    ∃ z, (∀ a, z a ∈ J.network.settings a) ∧ J.Accepted z := by
  rw [value_eq_count, Nat.cast_pos, Finset.card_pos]
  simp [Finset.Nonempty, Fintype.mem_piFinset]

end CountingJoin
end DSPP.Sparse
