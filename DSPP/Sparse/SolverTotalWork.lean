import DSPP.Sparse.SolverOperationCharge
import DSPP.Sparse.SolverDecision

namespace DSPP.Sparse.EncodedTable

open Instance Logarithmic

variable {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} {G : Instance V k}

/-- Full cell, split and row construction budgets, including deduplication
    probes. Every recovery node may rebuild the stage tables. -/
def structuralSlots (N k width : ℕ) : ℕ :=
  let cells := rowSlots N k 0 + 1
  let splits := splitSlots N k + 1
  let rows := (k * N ^ 2 + 1) ^ width + 1
  (N + 2) ^ 4 * (cells ^ 2 + cells * (cells ^ 2 * splits ^ 2 + (width + 1) * rows ^ 2))

def structuralCoefficient (k width : ℕ) : ℕ :=
  9 + 3 * (9 * (5 + k.factorial) ^ 2 + (width + 1) * ((k + 1) ^ width + 1) ^ 2)

theorem structuralSlots_le (N k width : ℕ) :
    structuralSlots N k width ≤ structuralCoefficient k width * (N + 2) ^ structuralExponent k width := by
  let X := N + 2
  let S := 5 + k.factorial
  let R := (k + 1) ^ width + 1
  let E := 28 * k + 4 * width
  have hX : 0 < X := by unfold X; omega
  have hMono {a b : ℕ} (h : a ≤ b) : X ^ a ≤ X ^ b := Nat.pow_le_pow_right hX h
  have hOne (a : ℕ) : 1 ≤ X ^ a := Nat.one_le_pow _ _ hX
  have hCells : rowSlots N k 0 + 1 ≤ 3 * X ^ (4 * k) := by
    have h := rowSlots_le N k 0
    simp only [pow_zero, mul_one, Nat.mul_zero, add_zero] at h
    have h₀ := hOne (4 * k)
    change rowSlots N k 0 ≤ 2 * X ^ (4 * k) at h
    omega
  have hSplits : splitSlots N k + 1 ≤ S * X ^ (8 * k) := by
    have h := splitSlots_le N k
    change splitSlots N k ≤ (4 + k.factorial) * X ^ (8 * k) at h
    unfold S
    rw [show 5 + k.factorial = (4 + k.factorial) + 1 by omega, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add h (hOne _)
  have hRows : (k * N ^ 2 + 1) ^ width + 1 ≤ R * X ^ (2 * width) := by
    have hBase : k * N ^ 2 + 1 ≤ (k + 1) * X ^ 2 := by
      have hN : N ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (by unfold X; omega) _
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hN) (hOne _)
    have h := Nat.pow_le_pow_left hBase width
    rw [Nat.mul_pow, ← pow_mul] at h
    unfold R
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add h (hOne _)
  have h₀ : (3 * X ^ (4 * k)) ^ 2 ≤ 9 * X ^ E := by
    rw [mul_pow, ← pow_mul]
    exact Nat.mul_le_mul_left _ (hMono (by unfold E; omega))
  have h₁ : (3 * X ^ (4 * k)) * ((3 * X ^ (4 * k)) ^ 2 * (S * X ^ (8 * k)) ^ 2) ≤
      (3 * (9 * S ^ 2)) * X ^ E := by
    have he : (3 * X ^ (4 * k)) * ((3 * X ^ (4 * k)) ^ 2 * (S * X ^ (8 * k)) ^ 2) =
        (3 * (9 * S ^ 2)) * X ^ (28 * k) := by
      rw [show 28 * k = 4 * k + (4 * k * 2 + 8 * k * 2) by omega, pow_add, pow_add, pow_mul, pow_mul]
      ring
    rw [he]
    exact Nat.mul_le_mul_left _ (hMono (by unfold E; omega))
  have h₂ : (3 * X ^ (4 * k)) * ((width + 1) * (R * X ^ (2 * width)) ^ 2) ≤
      (3 * ((width + 1) * R ^ 2)) * X ^ E := by
    have he : (3 * X ^ (4 * k)) * ((width + 1) * (R * X ^ (2 * width)) ^ 2) =
        (3 * ((width + 1) * R ^ 2)) * X ^ (4 * k + (2 * width) * 2) := by
      rw [pow_add, pow_mul]
      ring
    rw [he]
    exact Nat.mul_le_mul_left _ (hMono (by unfold E; omega))
  have hTotal : structuralSlots N k width ≤ X ^ 4 * (structuralCoefficient k width * X ^ E) := by
    unfold structuralSlots
    apply Nat.mul_le_mul_left
    calc
      _ ≤ (3 * X ^ (4 * k)) ^ 2 + (3 * X ^ (4 * k)) *
          ((3 * X ^ (4 * k)) ^ 2 * (S * X ^ (8 * k)) ^ 2 + (width + 1) * (R * X ^ (2 * width)) ^ 2) := by gcongr
      _ ≤ 9 * X ^ E + (3 * (9 * S ^ 2)) * X ^ E + (3 * ((width + 1) * R ^ 2)) * X ^ E := by
        rw [mul_add, ← add_assoc]
        exact Nat.add_le_add (Nat.add_le_add h₀ h₁) h₂
      _ = _ := by unfold structuralCoefficient S R; ring
  refine hTotal.trans ?_
  rw [show X ^ 4 * (structuralCoefficient k width * X ^ E) =
      structuralCoefficient k width * X ^ (E + 4) by rw [pow_add]; ring]
  exact Nat.mul_le_mul_left _ (hMono (by unfold E structuralExponent; omega))

def sweepSlots (N k width sparseLimit B : ℕ) : ℕ :=
  (N + 1) * (rowSlots N k 0 + rowSlots N k width *
    (1 + splitSlots N k * (patternVisitLimit k width sparseLimit B + 1)))

def patternCoefficient (k width sparseLimit : ℕ) : ℕ :=
  2 * (k + 1) ^ width * (4 + k.factorial) * patternSlots k width sparseLimit

def sweepConstant (k width sparseLimit : ℕ) : ℕ :=
  width * (2 * k + 1) ^ 2 + max (2 * width) sparseLimit + 6

theorem sweepSlots_le_power (N k width sparseLimit B : ℕ) :
    sweepSlots N k width sparseLimit B ≤ patternCoefficient k width sparseLimit *
      (N + 2) ^ (12 * k + 2 * width + 1) * (B + sweepConstant k width sparseLimit) := by
  let R := rowSlots N k width
  let S := splitSlots N k
  let P := patternSlots k width sparseLimit
  let L := max (2 * width) sparseLimit
  let A := width * (2 * k + 1) ^ 2
  have hS : 0 < S := by unfold S splitSlots; positivity
  have hP : 0 < P := by unfold P patternSlots; positivity
  have hRow : rowSlots N k 0 ≤ R := by
    unfold R rowSlots
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (Nat.zero_le width))
  have hPS : 1 ≤ S * P := Nat.succ_le_of_lt (Nat.mul_pos hS hP)
  have hAlphabet : S * (A + 2) ≤ S * P * (A + 2) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left S (by simpa using Nat.mul_le_mul_right (A + 2) hP)
  have hInner : R + R * (1 + S * (A + 1 + P * (L + B + 2) + 1)) ≤
      R * (S * P) * (B + (A + L + 6)) := by
    have hb : 2 + S * (A + 1 + P * (L + B + 2) + 1) ≤ S * P * (B + (A + L + 6)) := by
      calc
        _ = 2 + S * (A + 2) + S * P * (L + B + 2) := by ring
        _ ≤ 2 * (S * P) + S * P * (A + 2) + S * P * (L + B + 2) := by
          refine Nat.add_le_add (Nat.add_le_add ?_ hAlphabet) (Nat.le_refl _)
          simpa using Nat.mul_le_mul_left 2 hPS
        _ = _ := by ring
    convert Nat.mul_le_mul_left R hb using 1 <;> ring
  have hPattern := totalPatternSlots_le_power N k width sparseLimit
  change R * S * P ≤ patternCoefficient k width sparseLimit * (N + 2) ^ (12 * k + 2 * width) at hPattern
  calc
    _ ≤ (N + 1) * (R * (S * P) * (B + sweepConstant k width sparseLimit)) := by
      unfold sweepSlots patternVisitLimit sweepConstant
      apply Nat.mul_le_mul_left
      exact (Nat.add_le_add_right hRow _).trans hInner
    _ ≤ (N + 2) * ((patternCoefficient k width sparseLimit * (N + 2) ^ (12 * k + 2 * width)) *
        (B + sweepConstant k width sparseLimit)) := by
      apply Nat.mul_le_mul (by omega)
      apply Nat.mul_le_mul_right
      rw [← Nat.mul_assoc]
      exact hPattern
    _ = _ := by rw [pow_succ]; ring

/-- Charge the root table sweep and, on a positive answer, the replay. The
    local replay charge covers its selected cell's row, split and code work. -/
def traversalWork (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (T : Comparisons V k) (width sparseLimit : ℕ) (s t : Fin k → V)
    (trial : EncodedRowTrie → Finset V → List (Demand V k) → Finset (Finset V) → CrossingPattern V k → ℕ)
    (replay : Finset V → Finset (Demand V k) → ℕ) : ℕ :=
  let fuel := input.vertices.length + 1
  tableVisitWork M level input index T width sparseLimit fuel trial +
    if decideRoot M level input index T width sparseLimit s t then
      (recoverEntryCounted M level input index T width sparseLimit replay fuel Finset.univ
        (rootDemands s t).toFinset).2
    else 0

theorem traversalWork_le (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (T : Comparisons V k) (width sparseLimit : ℕ) (s t : Fin k → V) (hV : (Finset.univ : Finset V).Nonempty)
    (trial : EncodedRowTrie → Finset V → List (Demand V k) → Finset (Finset V) → CrossingPattern V k → ℕ)
    (replay : Finset V → Finset (Demand V k) → ℕ) (B C : ℕ)
    (hTrial : ∀ size < input.vertices.length + 1, PatternChargeBound input T width sparseLimit B
      (trial (stages M level input index T width sparseLimit size)))
    (hReplay : ∀ U D, replay U D ≤ C) :
    traversalWork M level input index T width sparseLimit s t trial replay ≤
      sweepSlots (Fintype.card V) k width sparseLimit B + (Fintype.card V + 1) * Fintype.card V * C := by
  let fuel := input.vertices.length + 1
  have hCells : (orderedCells input T).length ≤ rowSlots (Fintype.card V) k 0 := by
    rw [orderedCells_length, rowSlots, pow_zero, Nat.mul_one, ← cellDescription_card]
    exact cells_bound T
  have hDecision := tableVisitWork_le M level input index T width sparseLimit fuel B trial hTrial
  have hSweep : tableVisitWork M level input index T width sparseLimit fuel trial ≤
      sweepSlots (Fintype.card V) k width sparseLimit B := by
    refine hDecision.trans ?_
    unfold sweepSlots fuel
    rw [input.length_vertices]
    gcongr
  have hRecover := recoverEntryCounted_work_le M level input index T width sparseLimit replay C fuel hReplay hV
    (rootDemands s t).toFinset
  unfold traversalWork
  apply Nat.add_le_add hSweep
  split
  · simpa only [Finset.card_univ, fuel, input.length_vertices] using hRecover
  · exact Nat.zero_le _

/-- Full row and split probe counts at one replay cell, plus the single ordered
    pattern search and its conditioned prefix attempts. -/
def replayProbeSlots (N k width sparseLimit trial conditioned : ℕ) : ℕ :=
  let pattern := patternVisitLimit k width sparseLimit trial
  let split := splitSlots N k * (pattern + 1)
  let demand := (k * N ^ 2 + 1) ^ width
  demand * (2 + split) + split + pattern + (N ^ 2 * max (2 * width) sparseLimit + 1) * (conditioned + 1)

/-- Use the native operations of the actual grouped or direct run at each trial.
    The replay node charge includes the actual prior table sweep and an upper
    budget for all local probes. `conditioned` bounds a single prefix attempt. -/
def nativeTraversalWork (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (T : Comparisons V k) (width sparseLimit trial conditioned : ℕ) (s t : Fin k → V) : ℕ :=
  let charges := operationTrials M level input index width
  traversalWork M level input index T width sparseLimit s t charges fun U _ =>
    tableVisitWork M level input index T width sparseLimit U.card charges +
      replayProbeSlots (Fintype.card V) k width sparseLimit trial conditioned

theorem nativeTraversalWork_le (M : CountingMachine) (level : Option ℕ) (input : TableInput G)
    (index : V ≃ Fin n) (T : Comparisons V k) (width sparseLimit trial conditioned : ℕ) (s t : Fin k → V)
    (hV : (Finset.univ : Finset V).Nonempty)
    (hTrial : ∀ size < input.vertices.length + 1, PatternChargeBound input T width sparseLimit trial
      (operationTrials M level input index width (stages M level input index T width sparseLimit size))) :
    let N := Fintype.card V
    nativeTraversalWork M level input index T width sparseLimit trial conditioned s t ≤
      sweepSlots N k width sparseLimit trial + (N + 1) * N *
        (sweepSlots N k width sparseLimit trial + replayProbeSlots N k width sparseLimit trial conditioned) := by
  let charges := operationTrials M level input index width
  let N := Fintype.card V
  unfold nativeTraversalWork
  apply traversalWork_le M level input index T width sparseLimit s t hV charges _ trial _ hTrial
  intro U D
  apply Nat.add_le_add_right
  have hSize : U.card ≤ N := U.card_le_univ
  have hCells : (orderedCells input T).length ≤ rowSlots N k 0 := by
    rw [orderedCells_length, rowSlots, pow_zero, Nat.mul_one, ← cellDescription_card]
    exact cells_bound T
  refine (tableVisitWork_le M level input index T width sparseLimit U.card trial charges ?_).trans ?_
  · intro size hs
    apply hTrial size
    rw [input.length_vertices]
    omega
  · unfold sweepSlots
    exact Nat.mul_le_mul (hSize.trans (Nat.le_succ N))
      (Nat.add_le_add_right hCells _)

/-- Combine a bound on complete pattern trials with a bound on the local work
    at each entered replay node. The extra stage and tree visits add three
    powers of the vertex count in total. -/
theorem traversalWork_le_power (M : CountingMachine) (level : Option ℕ) (input : TableInput G)
    (index : V ≃ Fin n) (T : Comparisons V k) (width sparseLimit : ℕ) (s t : Fin k → V)
    (hV : (Finset.univ : Finset V).Nonempty)
    (trial : EncodedRowTrie → Finset V → List (Demand V k) → Finset (Finset V) → CrossingPattern V k → ℕ)
    (replay : Finset V → Finset (Demand V k) → ℕ) (B C : ℕ)
    (hTrial : ∀ size < input.vertices.length + 1, PatternChargeBound input T width sparseLimit B
      (trial (stages M level input index T width sparseLimit size)))
    (hReplay : ∀ U D, replay U D ≤ C)
    {coeffTrial coeffReplay eta : ℝ} (hCoeffTrial : 0 ≤ coeffTrial) (hCoeffReplay : 0 ≤ coeffReplay)
    (hEta : 0 ≤ eta)
    (hBoundTrial : (B : ℝ) + sweepConstant k width sparseLimit ≤ coeffTrial * ((Fintype.card V : ℝ) + 2) ^ eta)
    (hBoundReplay : (C : ℝ) ≤ coeffReplay * ((Fintype.card V : ℝ) + 2) ^
      (((12 * k + 2 * width + 1 : ℕ) : ℝ) + eta)) :
    ((traversalWork M level input index T width sparseLimit s t trial replay +
      structuralSlots (Fintype.card V) k width : ℕ) : ℝ) ≤
      (patternCoefficient k width sparseLimit * coeffTrial + coeffReplay + structuralCoefficient k width) *
        ((Fintype.card V : ℝ) + 2) ^ ((structuralExponent k width : ℝ) + eta) := by
  let N := Fintype.card V
  let X := (N : ℝ) + 2
  let r := 12 * k + 2 * width + 1
  let e := (structuralExponent k width : ℝ) + eta
  have hX : 1 ≤ X := by unfold X; linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hStep : (r : ℝ) + eta + 2 ≤ e := by
    unfold e structuralExponent r
    push_cast
    linarith only [show (0 : ℝ) ≤ k from Nat.cast_nonneg k, show (0 : ℝ) ≤ width from Nat.cast_nonneg width]
  have hSweep : (sweepSlots N k width sparseLimit B : ℝ) ≤
      patternCoefficient k width sparseLimit * coeffTrial * X ^ e := by
    have h : sweepSlots N k width sparseLimit B ≤ patternCoefficient k width sparseLimit *
        (N + 2) ^ r * (B + sweepConstant k width sparseLimit) := sweepSlots_le_power N k width sparseLimit B
    have hCast : (sweepSlots N k width sparseLimit B : ℝ) ≤
        patternCoefficient k width sparseLimit * X ^ r * ((B : ℝ) + sweepConstant k width sparseLimit) := by
      simpa only [X, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr h
    apply hCast.trans
    calc
      _ ≤ patternCoefficient k width sparseLimit * X ^ r * (coeffTrial * X ^ eta) :=
        mul_le_mul_of_nonneg_left hBoundTrial (by positivity)
      _ = patternCoefficient k width sparseLimit * coeffTrial * X ^ ((r : ℝ) + eta) := by
        rw [Real.rpow_add hXpos, Real.rpow_natCast]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) (by positivity)
  have hReplay' : ((N + 1) * N * C : ℕ) ≤ (N + 2) ^ 2 * C := by
    apply Nat.mul_le_mul_right
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hRecover : (((N + 1) * N * C : ℕ) : ℝ) ≤ coeffReplay * X ^ e := by
    have hCast : (((N + 1) * N * C : ℕ) : ℝ) ≤ X ^ (2 : ℕ) * C := by
      simpa only [X, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hReplay'
    apply hCast.trans
    calc
      _ ≤ X ^ (2 : ℕ) * (coeffReplay * X ^ ((r : ℝ) + eta)) :=
        mul_le_mul_of_nonneg_left hBoundReplay (by positivity)
      _ = coeffReplay * X ^ ((r : ℝ) + eta + 2) := by
        rw [← Real.rpow_natCast X 2, Real.rpow_add hXpos ((r : ℝ) + eta) 2]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hStep) hCoeffReplay
  have hStructure : (structuralSlots N k width : ℝ) ≤ structuralCoefficient k width * X ^ e := by
    have hCast : (structuralSlots N k width : ℝ) ≤ structuralCoefficient k width * X ^ structuralExponent k width := by
      simpa only [X, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using
        (Nat.cast_le (α := ℝ)).mpr (structuralSlots_le N k width)
    apply hCast.trans
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by unfold e; linarith)) (by positivity)
  have hTraverse := traversalWork_le M level input index T width sparseLimit s t hV trial replay B C hTrial hReplay
  rw [Nat.cast_add]
  have hCast : (traversalWork M level input index T width sparseLimit s t trial replay : ℝ) ≤
      (sweepSlots N k width sparseLimit B : ℝ) + (((N + 1) * N * C : ℕ) : ℝ) :=
    ((Nat.cast_le (α := ℝ)).mpr hTraverse).trans_eq (Nat.cast_add _ _)
  apply (add_le_add hCast (le_rfl : (structuralSlots N k width : ℝ) ≤ _)).trans
  change _ ≤ (patternCoefficient k width sparseLimit * coeffTrial + coeffReplay + structuralCoefficient k width) * X ^ e
  calc
    _ ≤ patternCoefficient k width sparseLimit * coeffTrial * X ^ e + coeffReplay * X ^ e +
        structuralCoefficient k width * X ^ e := add_le_add (add_le_add hSweep hRecover) hStructure
    _ = _ := by ring

end DSPP.Sparse.EncodedTable
