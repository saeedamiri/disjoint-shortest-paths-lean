import DSPP.Sparse.SolverBitBudget
import DSPP.Sparse.SolverTotalWork

namespace DSPP.Sparse.EncodedTable

open Instance Logarithmic CrossingPattern

variable {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} {G : Instance V k}

noncomputable def roundedBitBudget (M : CountingMachine) (R : ℝ)
    (N k C₀ C₁ degree preparation : ℕ) : ℕ :=
  ⌈(localBitCoefficient M k C₁ degree : ℝ) *
    ((N : ℝ) + 2) ^ localBitExponent M R k C₀ C₁ degree preparation⌉₊

theorem conditionedBitTrial_le_budget [NeZero k] (M : CountingMachine) (e : ℕ → ℝ) (R : ℝ)
    (C₀ C₁ degree preparation : ℕ) (hM : M.Counted e R C₀ C₁) (hR : 0 ≤ R)
    (hPreparation : max 28 (4 * C₁) ≤ preparation) (hn : 0 < n)
    (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k)
    {size : ℕ} (hSize : size ≤ Fintype.card V) (U : Finset V)
    (ds : List (Demand V k)) (hDs : ds ∈ demandLists input (solverWidth k) U)
    (children : Finset (Finset V)) (hChildren : children ∈ orderedSplits input T U)
    (hArity : children.card ≤ 2 * k + 1) (p : CrossingPattern V k)
    (hm : p ∈ CrossingPattern.enumerate ds (listedChildren input children)
      (joinLimit children.card (solverWidth k) (solverCrossings k)))
    (conditions : List (Fin p.length × Id input)) (hLen : conditions.length ≤ p.length) :
    let W := solverWidth k
    let S := solverCrossings k
    let level := selectedLevel M k
    let trie := stages M level input index T W S size
    conditionedBitTrial M degree level input index W S trie ds (listedChildren input children)
      children.card p conditions ≤ roundedBitBudget M R n k C₀ C₁ degree preparation := by
  let W := solverWidth k
  let S := solverCrossings k
  let level := selectedLevel M k
  let trie := stages M level input index T W S size
  let cs := listedChildren input children
  have hCard : Fintype.card V = n := (Fintype.card_congr index).trans (Fintype.card_fin n)
  have hRow := stages_bits_le_power M level input index T W S size hSize
  rw [hCard] at hRow
  have hPartition : Partition U children := by
    have hTest := (Finset.mem_filter.mp ((mem_orderedSplits input T U children).mp hChildren)).2
    rw [Bool.and_eq_true] at hTest
    exact (partitionTest_correct U children).mp hTest.1
  have hc : cs.length ≤ 2 * k + 1 := (listedChildren_length input hPartition).le.trans hArity
  have hd : ds.length ≤ W := (demandLists_spec input hDs).2.1
  have hp := conditionedBitTrial_le M e R C₀ C₁ degree preparation hM hR hPreparation hn
    input index trie hRow ds p (listedChildren_nodup input children) hd hc hm conditions hLen
  exact (Nat.cast_le (α := ℝ)).mp (hp.trans (Nat.le_ceil _))

theorem bitPatternChargeBound [NeZero k] (M : CountingMachine) (e : ℕ → ℝ) (R : ℝ)
    (C₀ C₁ degree preparation : ℕ) (hM : M.Counted e R C₀ C₁) (hR : 0 ≤ R)
    (hPreparation : max 28 (4 * C₁) ≤ preparation) (hn : 0 < n)
    (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k) :
    let W := solverWidth k
    let S := solverCrossings k
    let level := selectedLevel M k
    ∀ size < input.vertices.length + 1, PatternChargeBound input T W S
      (roundedBitBudget M R n k C₀ C₁ degree preparation)
      (bitTrial M degree level input index W S (stages M level input index T W S size)) := by
  intro W S level size hs U hU ds hDs children hChildren hArity p hm
  rw [input.length_vertices] at hs
  rw [bitTrial_eq_conditioned]
  exact conditionedBitTrial_le_budget M e R C₀ C₁ degree preparation hM hR hPreparation hn input index T
    (by omega) U ds hDs children hChildren hArity p hm [] (by simp)

/-- Every replay allowance contains a repeated sweep, all possible row and
    split probes at the selected cell, and all prefixes of its selected code. -/
noncomputable def bitReplayAllowance (M : CountingMachine) (R : ℝ)
    (N k C₀ C₁ degree preparation : ℕ) : ℕ :=
  let W := solverWidth k
  let S := solverCrossings k
  let B := roundedBitBudget M R N k C₀ C₁ degree preparation
  sweepSlots N k W S B + replayProbeSlots N k W S B B

def bitTraversalWorkOn (M : CountingMachine) (degree : ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k)
    (s t : Fin k → V) (localReplay : Finset V → Finset (Demand V k) → ℕ) : ℕ :=
  let W := solverWidth k
  let S := solverCrossings k
  let level := selectedLevel M k
  let trial := bitTrial M degree level input index W S
  traversalWork M level input index T W S s t trial fun U D =>
    tableVisitWork M level input index T W S U.card trial + localReplay U D

theorem replayProbeSlots_le (N k width sparseLimit B : ℕ) :
    replayProbeSlots N k width sparseLimit B B ≤
      4 * sweepSlots N k width sparseLimit B +
        (N + 2) ^ 2 * (max (2 * width) sparseLimit + 1) * (B + 1) := by
  let P := patternVisitLimit k width sparseLimit B
  let S := splitSlots N k * (P + 1)
  let D := (k * N ^ 2 + 1) ^ width
  let L := max (2 * width) sparseLimit
  let R := rowSlots N k width
  have hOneD : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
  have hD : D ≤ R := by
    unfold R rowSlots
    simpa only [one_mul] using Nat.mul_le_mul_right D
      (Nat.one_le_of_lt (by positivity : 0 < ((N + 2) ^ k) ^ 2 * (((N + 2) ^ k) ^ 2 + 1)))
  have hOneR : 1 ≤ R := hOneD.trans hD
  have hOneS : 1 ≤ splitSlots N k := by apply Nat.one_le_of_lt; unfold splitSlots; positivity
  have hP : P ≤ S := by
    have h := Nat.mul_le_mul_right (P + 1) hOneS
    unfold S
    omega
  have hSweep : R * (1 + S) ≤ sweepSlots N k width sparseLimit B := by
    unfold sweepSlots
    change R * (1 + S) ≤ (N + 1) * (rowSlots N k 0 + R * (1 + S))
    have h := Nat.mul_le_mul (show 1 ≤ N + 1 by omega) (Nat.le_add_left (R * (1 + S)) (rowSlots N k 0))
    simpa only [one_mul] using h
  have hDemand : D * (2 + S) ≤ 2 * (R * (1 + S)) := by
    calc
      _ ≤ R * (2 * (1 + S)) := Nat.mul_le_mul hD (by omega)
      _ = _ := by ring
  have hSplit : S ≤ R * (1 + S) := by
    simpa only [one_mul] using Nat.mul_le_mul hOneR (show S ≤ 1 + S by omega)
  have hLocal : D * (2 + S) + S + P ≤ 4 * sweepSlots N k width sparseLimit B := by
    have h := Nat.mul_le_mul_left 4 hSweep
    omega
  have hPrefix : N ^ 2 * L + 1 ≤ (N + 2) ^ 2 * (L + 1) := by
    have hN : N ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add (Nat.mul_le_mul_right L hN) (Nat.one_le_pow _ _ (by omega))
  exact Nat.add_le_add hLocal (Nat.mul_le_mul_right _ hPrefix)

private theorem bitBudget_cast_le (M : CountingMachine) (R : ℝ)
    (n k C₀ C₁ degree preparation : ℕ) :
    let W := solverWidth k
    let S := solverCrossings k
    let B := roundedBitBudget M R n k C₀ C₁ degree preparation
    (B : ℝ) + sweepConstant k W S ≤
      ((localBitCoefficient M k C₁ degree : ℝ) + 1 + sweepConstant k W S) *
        ((n : ℝ) + 2) ^ localBitExponent M R k C₀ C₁ degree preparation := by
  let W := solverWidth k
  let S := solverCrossings k
  let B := roundedBitBudget M R n k C₀ C₁ degree preparation
  let A := localBitCoefficient M k C₁ degree
  let X := (n : ℝ) + 2
  let eta := localBitExponent M R k C₀ C₁ degree preparation
  have hX : 1 ≤ X := by unfold X; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hPow : 1 ≤ X ^ eta := Real.one_le_rpow hX (localBitExponent_nonnegative M R k C₀ C₁ degree preparation)
  have hB : (B : ℝ) ≤ (A : ℝ) * X ^ eta + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  change (B : ℝ) + sweepConstant k W S ≤ ((A : ℝ) + 1 + sweepConstant k W S) * X ^ eta
  rw [add_mul, add_mul, one_mul]
  exact add_le_add (hB.trans (add_le_add le_rfl hPow))
    (by simpa using mul_le_mul_of_nonneg_left hPow (Nat.cast_nonneg (sweepConstant k W S) : (0 : ℝ) ≤ _))

def bitTraversalCoefficient (M : CountingMachine) (k C₁ degree : ℕ) : ℕ :=
  let W := solverWidth k
  let S := solverCrossings k
  let P := patternCoefficient k W S
  let A := localBitCoefficient M k C₁ degree + 1 + sweepConstant k W S
  (6 * P + max (2 * W) S + 1) * A + structuralCoefficient k W

theorem bitTraversalWorkOn_le [NeZero k] (M : CountingMachine) (e : ℕ → ℝ) (R : ℝ)
    (C₀ C₁ degree preparation : ℕ) (hM : M.Counted e R C₀ C₁) (hR : 0 ≤ R)
    (hPreparation : max 28 (4 * C₁) ≤ preparation) (hn : 0 < n)
    (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k) (s t : Fin k → V)
    (hV : (Finset.univ : Finset V).Nonempty)
    (localReplay : Finset V → Finset (Demand V k) → ℕ)
    (hLocal : ∀ U D, localReplay U D ≤
      let B := roundedBitBudget M R n k C₀ C₁ degree preparation
      replayProbeSlots n k (solverWidth k) (solverCrossings k) B B) :
    ((bitTraversalWorkOn M degree input index T s t localReplay +
      structuralSlots n k (solverWidth k) : ℕ) : ℝ) ≤
      bitTraversalCoefficient M k C₁ degree * ((n : ℝ) + 2) ^ totalExponent M R k C₀ C₁ (degree + 2) preparation := by
  let W := solverWidth k
  let S := solverCrossings k
  let level := selectedLevel M k
  let charges := bitTrial M degree level input index W S
  let B := roundedBitBudget M R n k C₀ C₁ degree preparation
  let C := bitReplayAllowance M R n k C₀ C₁ degree preparation
  let P := patternCoefficient k W S
  let L := max (2 * W) S
  let A := localBitCoefficient M k C₁ degree + 1 + sweepConstant k W S
  let eta := localBitExponent M R k C₀ C₁ degree preparation
  let X := (n : ℝ) + 2
  let e' := 12 * k + 2 * W + 1
  let replay := fun (U : Finset V) (D : Finset (Demand V k)) =>
    tableVisitWork M level input index T W S U.card charges + localReplay U D
  have hCard : Fintype.card V = n := (Fintype.card_congr index).trans (Fintype.card_fin n)
  have hTrial := bitPatternChargeBound M e R C₀ C₁ degree preparation hM hR hPreparation hn input index T
  have hReplay : ∀ U D, replay U D ≤ C := by
    intro U D
    apply Nat.add_le_add _ (hLocal U D)
    have hSize : U.card ≤ n := hCard ▸ U.card_le_univ
    have hCells : (orderedCells input T).length ≤ rowSlots n k 0 := by
      rw [orderedCells_length, rowSlots, pow_zero, Nat.mul_one, ← hCard, ← cellDescription_card]
      exact cells_bound T
    refine (tableVisitWork_le M level input index T W S U.card B charges ?_).trans ?_
    · intro size hs
      apply hTrial size
      rw [input.length_vertices, hCard]
      omega
    · unfold sweepSlots
      rw [hCard]
      exact Nat.mul_le_mul (hSize.trans (Nat.le_succ n)) (Nat.add_le_add_right hCells _)
  have hTrialCast : (B : ℝ) + sweepConstant k W S ≤ A * X ^ eta := by
    simpa only [A, Nat.cast_add, Nat.cast_one] using bitBudget_cast_le M R n k C₀ C₁ degree preparation
  have hNatReplay : C ≤ (5 * P + L + 1) * (n + 2) ^ e' * (B + sweepConstant k W S) := by
    have h : replayProbeSlots n k W S B B ≤
        4 * sweepSlots n k W S B + ((n + 2) ^ 2 * (L + 1)) * (B + 1) := replayProbeSlots_le n k W S B
    have hConst : 1 ≤ sweepConstant k W S := by unfold sweepConstant; omega
    have he : 2 ≤ e' := by unfold e'; have := Nat.pos_of_ne_zero (NeZero.ne k); omega
    have hv : (n + 2) ^ 2 ≤ (n + 2) ^ e' := Nat.pow_le_pow_right (by omega) he
    calc
      C ≤ 5 * sweepSlots n k W S B + ((n + 2) ^ 2 * (L + 1)) * (B + 1) := by
        change sweepSlots n k W S B + replayProbeSlots n k W S B B ≤ _
        omega
      _ ≤ 5 * (P * (n + 2) ^ e' * (B + sweepConstant k W S)) +
          ((n + 2) ^ e' * (L + 1)) * (B + sweepConstant k W S) := by
        apply Nat.add_le_add (Nat.mul_le_mul_left _ (sweepSlots_le_power n k W S B))
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hv) (Nat.add_le_add_left hConst _)
      _ = _ := by ring
  have hReplayCast : (C : ℝ) ≤ (((5 * P + L + 1 : ℕ) : ℝ) * A) * X ^ ((e' : ℝ) + eta) := by
    have hX : 0 < X := by unfold X; positivity
    calc
      _ ≤ ((5 * P + L + 1 : ℕ) : ℝ) * X ^ e' * ((B : ℝ) + sweepConstant k W S) := by
        simpa only [X, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
          (Nat.cast_le (α := ℝ)).mpr hNatReplay
      _ ≤ ((5 * P + L + 1 : ℕ) : ℝ) * X ^ e' * (A * X ^ eta) :=
        mul_le_mul_of_nonneg_left hTrialCast (by positivity)
      _ = _ := by rw [Real.rpow_add hX, Real.rpow_natCast]; ring
  have h := traversalWork_le_power M level input index T W S s t hV charges replay B C hTrial hReplay
    (coeffTrial := A) (coeffReplay := ((5 * P + L + 1 : ℕ) : ℝ) * A) (by positivity) (by positivity)
    (localBitExponent_nonnegative M R k C₀ C₁ degree preparation)
    (by rw [hCard]; exact hTrialCast) (by rw [hCard]; exact hReplayCast)
  rw [hCard] at h
  have hCoefficient : (bitTraversalCoefficient M k C₁ degree : ℝ) =
      (P : ℝ) * A + ((5 * P + L + 1 : ℕ) : ℝ) * A + structuralCoefficient k W := by
    unfold bitTraversalCoefficient
    change (((6 * P + L + 1) * A + structuralCoefficient k W : ℕ) : ℝ) = _
    push_cast
    ring
  change ((bitTraversalWorkOn M degree input index T s t localReplay +
    structuralSlots n k W : ℕ) : ℝ) ≤ _
  rw [← structural_add_localBitExponent, hCoefficient]
  exact h

end DSPP.Sparse.EncodedTable
