import DSPP.Sparse.SolverTotalExponent

namespace DSPP.Sparse

open scoped BigOperators

namespace EncodedFactors

variable {n k c x a : ℕ}

/-- Sum a ceiling for each completed assignment in prefix order. The
    ceiling includes every child, including those after a rejection. -/
def directAssignmentWork (F : EncodedFactors n k c x a) : ℕ :=
  EndpointQuery.sumPrefixes a x fun z =>
    (1 + ∑ i : Fin c,
      (F.childAnswer i (F.endpointQuery.localSetting i z) (F.children.get i).ports.length).2)

theorem directAssignmentWork_eq_sum (F : EncodedFactors n k c x a) :
    F.directAssignmentWork = ∑ z : EndpointQuery.Assignment x a,
      (1 + ∑ i : Fin c,
        (F.childAnswer i (F.endpointQuery.localSetting i z) (F.children.get i).ports.length).2) :=
  EndpointQuery.sumPrefixes_eq_sum _ _ _

theorem assignments_le_directAssignmentWork (F : EncodedFactors n k c x a) :
    a ^ x ≤ F.directAssignmentWork := by
  rw [directAssignmentWork_eq_sum]
  calc
    _ = ∑ _ : EndpointQuery.Assignment x a, 1 := by simp [EndpointQuery.Assignment]
    _ ≤ _ := Finset.sum_le_sum fun _ _ => by omega

theorem directAssignmentWork_le (F : EncodedFactors n k c x a) {d : ℕ}
    (hn : n ≤ d) (hk : k ≤ d) (hc : c ≤ d)
    (hp : ∀ i, (F.children.get i).ports.length ≤ d)
    (ht : ∀ i, (F.children.get i).templates.length ≤ d) (hf : F.conditions.length ≤ d) :
    F.directAssignmentWork ≤ Fintype.card (EndpointQuery.Assignment x a) *
      (1 + d * childWorkBound d d d d d d) := by
  rw [directAssignmentWork_eq_sum]
  let W := childWorkBound d d d d d d
  calc
    _ ≤ ∑ _ : EndpointQuery.Assignment x a, (1 + d * W) := by
      apply Finset.sum_le_sum
      intro z _
      apply Nat.add_le_add_left
      calc
        _ ≤ ∑ _ : Fin c, W := Finset.sum_le_sum fun i _ =>
          (F.childAnswer_work i _ _).trans (childWorkBound_mono hn hk (hp i) (hp i) (ht i) hf)
        _ = c * W := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hc
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, W]

end EncodedFactors

namespace EncodedTable

open Instance Logarithmic CrossingPattern

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {G : Instance V k}

theorem directAssignments_at_level_le (input : TableInput G) (level : Option ℕ)
    (arity width sparseLimit crossings : ℕ) (hLevel : joinLevel level arity = none)
    (hCross : crossings ≤ joinLimit arity width sparseLimit) :
    Fintype.card (EndpointQuery.Assignment crossings (arcAlphabet input).length) ≤
      (Fintype.card V + 2) ^ directExponent level width sparseLimit := by
  by_cases hb : arity ≤ 2
  · have hCross' : crossings ≤ 2 * width := by simpa [joinLimit, hb] using hCross
    apply (binaryAssignments_le input crossings width hCross').trans
    apply Nat.pow_le_pow_right (by positivity)
    cases level with
    | none =>
      change 4 * width ≤ 2 * max (2 * width) sparseLimit
      have h := Nat.mul_le_mul_left 2 (le_max_left (2 * width) sparseLimit)
      omega
    | some _ => rfl
  · have hNone : level = none := by simpa [joinLevel, hb] using hLevel
    have hCross' : crossings ≤ sparseLimit := by simpa [joinLimit, hb] using hCross
    rw [hNone, directExponent]
    apply (directAssignments_le input crossings).trans
    exact Nat.pow_le_pow_right (by positivity)
      (Nat.mul_le_mul_left 2 (hCross'.trans (le_max_right _ _)))

end EncodedTable

/-- State copying and provider scans multiply the native operation count by a
    fixed power of the larger of the state and retained-record envelopes. -/
theorem grouped_tape_growth {X A B u v w : ℝ} {degree operations retained state : ℕ}
    (hX : 1 ≤ X) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hOps : (operations : ℝ) + 1 ≤ A * X ^ (u + v))
    (hRetainedState : (retained : ℝ) + state + 2 ≤ B * X ^ w + 2 * X ^ u) :
    (finiteTapeCharge degree operations retained state : ℝ) ≤
      ((degree : ℝ) * A * (B + 2) ^ degree) * X ^ (u + v + degree * max w u) := by
  have h₁ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (le_max_left w u)) hB
  have h₂ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (le_max_right w u))
    (by norm_num : (0 : ℝ) ≤ 2)
  exact finiteTapeCharge_le hX hA (by linarith) hOps
    (hRetainedState.trans (by rw [add_mul]; exact add_le_add h₁ h₂))

end DSPP.Sparse
