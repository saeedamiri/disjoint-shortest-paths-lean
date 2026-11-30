import DSPP.Logarithmic.PreparedBitFront
import DSPP.Logarithmic.CellBitStage

namespace DSPP.Logarithmic.Preprocess

open DirectedInput

namespace IndexedBinaryInput

variable {N m k : Nat} (I : IndexedBinaryInput N m k)

/-- Replay the indexed solver in a bit-cost random-access model. Arithmetic
uses the signed widths and linear or schoolbook charges of `ArithmeticStep`.
Each padded field access uses `cellFieldWork`, with a preprocessing-local
address width during preparation and the table address width thereafter.
The second projection counts operations of the solver. The cost model treats
measurement bookkeeping as external.

On the ready branch the cell stage receives the prepared arrays, label table
and sorted vertex list from the measured front end. The fixed handoff charge
covers dispatch and installing the table interface and its handles. -/
def indexedBitReplay : Option (Vector (List (Fin m × Fin N)) k) × Nat :=
  let front := I.preparedBitFront
  let staged := match front.1 with
    | .empty h => (some (Vector.ofFn fun i => Fin.elim0 (Fin.cast h i)), I.cellWordWork)
    | .conflict | .unreachable _ => (none, 0)
    | .ready b hb vs hvs =>
      I.preparedCellStageWithInput b hb (I.preparedTableWithOrder b hb vs hvs)
  (staged.1, front.2 + staged.2 + 16 * I.cellWordWork)

theorem indexedBitReplay_stages :
    I.indexedBitReplay = (I.cellStage.1, I.preparedBitFront.2 + I.cellStage.2 +
      16 * I.cellWordWork) := by
  have hr : (match I.preparedBitFront.1 with
    | .empty h => (some (Vector.ofFn fun i => Fin.elim0 (Fin.cast h i)), I.cellWordWork)
    | .conflict | .unreachable _ => (none, 0)
    | .ready b hb vs hvs =>
      I.preparedCellStageWithInput b hb (I.preparedTableWithOrder b hb vs hvs)) = I.cellStage := by
    rw [I.preparedBitFront_result]
    by_cases hz : k = 0
    · simp [preparedBitFrontSpec, cellStage, hz]
    · by_cases hc : conflictingTerminals I.sources.get I.targets.get = true
      · simp [preparedBitFrontSpec, cellStage, hz, hc]
      · by_cases h : (prepareBinary I.weights I.tails.get I.heads.get I.sources.get I.targets.get
          (normalizedIndex N k) (List.finRange m)).data.reachable = true
        · simp [preparedBitFrontSpec, cellStage, hz, hc, h, preparedForInput,
            preparedTableWithOrder_result, preparedCellStage, preparedTableForInput]
        · simp [preparedBitFrontSpec, cellStage, hz, hc, h, preparedForInput]
  unfold indexedBitReplay
  dsimp only
  rw [hr]

theorem indexedBitReplay_result : I.indexedBitReplay.1 = I.solve := by
  rw [I.indexedBitReplay_stages]
  exact I.cellStage_result

/-- Both memory arenas use the same field instruction. The preparation
arena has a local address context. -/
theorem preparedAccess_fieldWork :
    I.preparedAccess = cellFieldWork (16 * I.dimensionBound ^ 2)
      (16 * I.dimensionBound ^ 2 - 1) := by
  have h := Nat.one_le_pow 2 I.dimensionBound I.dimensions_le.1
  unfold preparedAccess cellFieldWork
  omega

theorem indexedBitReplay_slots :
    I.indexedBitReplay.2 ≤ (I.slots + 1) * (10 ^ 14 * I.dimensionBound ^ 15) := by
  let x := I.dimensionBound
  have hx := I.dimensions_le.1
  have h5 : x ^ 5 ≤ x ^ 15 := Nat.pow_le_pow_right hx (by decide)
  have h8 : x ^ 8 ≤ x ^ 15 := Nat.pow_le_pow_right hx (by decide)
  have hpos : 1 ≤ x ^ 5 := Nat.one_le_pow 5 x hx
  have hword : I.cellWordWork ≤ 4001 * x ^ 5 := by
    unfold cellWordWork cellAddressBits cellFieldWork
    change 2000 * x ^ 5 + 2000 * x ^ 5 + 1 ≤ 4001 * x ^ 5
    omega
  have hfront : I.preparedBitFront.2 ≤ 27000 * x ^ 8 := I.preparedBitFront_polynomial
  have hcell := I.cellStage_polynomial
  rw [I.indexedBitReplay_stages, Nat.add_mul, Nat.one_mul]
  change I.preparedBitFront.2 + I.cellStage.2 + 16 * I.cellWordWork ≤
    I.slots * (10 ^ 14 * x ^ 15) + 10 ^ 14 * x ^ 15
  change I.cellStage.2 ≤ I.slots * (10 ^ 14 * x ^ 15) at hcell
  omega

/-- A distinct table address can be reserved for every allocation in the
composed replay, even when the addresses also include the prepared input. -/
theorem indexedBitReplay_addressWidth {a : Nat} (ha : a ≤ I.indexedBitReplay.2) :
    a.size ≤ I.cellAddressBits :=
  I.cellAddress_fits (ha.trans I.indexedBitReplay_slots)

private theorem indexedSlots_explicit :
    I.slots + 1 ≤ 37 * I.dimensionBound ^ 4 +
      originalCoefficient k * (N + 1) ^ originalExponent k := by
  let x := I.dimensionBound
  let n₀ := preparedDimension N k
  obtain ⟨hx, _, hm, hk, hp, hn, hw, _⟩ := I.dimensions_le
  change 1 ≤ x at hx
  change n₀ + 1 ≤ x at hn
  have h1 : x ≤ x ^ 4 := by
    simpa using Nat.pow_le_pow_right hx (show 1 ≤ 4 by decide)
  have h2 : x ^ 2 ≤ x ^ 4 := Nat.pow_le_pow_right hx (by decide)
  have h3 : x ^ 3 ≤ x ^ 4 := Nat.pow_le_pow_right hx (by decide)
  have hb : binaryPrepareVisits n₀ k m ≤ 18 * x ^ 4 := by
    refine (binaryPrepareVisits_le n₀ k m).trans ?_
    calc
      _ ≤ x + (x + x + x + x) + (x * x + (x + x + x + x)) +
          (x * (x + x * (x + x * x)) + x * x * x + x * (x + x + x) + x) := by gcongr <;> omega
      _ = x ^ 4 + 2 * x ^ 3 + 5 * x ^ 2 + 10 * x := by ring
      _ ≤ _ := by omega
  calc
    _ ≤ m + (1 + 5 * k ^ 2 + binaryPrepareVisits n₀ k m + (n₀ + 1) ^ 2 +
          pairCount k * (n₀ + solverWidth (pairCount k) + 1) +
          originalCoefficient k * (N + 1) ^ originalExponent k) + (k + 1) := by
      simpa only [n₀, preparedDimension, ← Nat.add_assoc] using
        Nat.add_le_add_right I.indexedRationalDSPP.2.2 1
    _ ≤ (x + (1 + 5 * x ^ 2 + 18 * x ^ 4 + x ^ 2 + x * (x + x + x) +
          originalCoefficient k * (N + 1) ^ originalExponent k)) + x := by gcongr <;> omega
    _ = 1 + 2 * x + 9 * x ^ 2 + 18 * x ^ 4 +
          originalCoefficient k * (N + 1) ^ originalExponent k := by ring
    _ ≤ _ := by
      have h4 := Nat.one_le_pow 4 x hx
      change _ ≤ 37 * x ^ 4 + _
      omega

/-- The measured binary solver returns the production answer on every indexed
input. For `L = explicitInputBits`, the work bound has a fixed polynomial
factor in `L`, additive polynomial setup inside that factor, and a search
term with exponent `54540 * (k * (k + 1).log2)`. -/
theorem indexedBinaryDSPP :
    let L := I.explicitInputBits
    I.indexedBitReplay.1 = I.solve ∧
    (I.indexedBitReplay.1.isSome = true ↔ I.graphInput.HasSolution) ∧
    (∀ P, I.indexedBitReplay.1 = some P →
      I.graphInput.graph.IsVertexSolution I.sources.get I.targets.get P.get) ∧
    I.indexedBitReplay.2 ≤ 10 ^ 14 * (200000 * L ^ 2) ^ 15 *
      (37 * (200000 * L ^ 2) ^ 4 + originalCoefficient k * (N + 1) ^ originalExponent k) := by
  refine ⟨I.indexedBitReplay_result, ?_, ?_, ?_⟩
  · rw [I.indexedBitReplay_result]
    exact I.solve_correct
  · rw [I.indexedBitReplay_result]
    exact fun _ => I.solve_sound
  · rw [Nat.mul_comm]
    exact I.indexedBitReplay_slots.trans (Nat.mul_le_mul_right _ I.indexedSlots_explicit)

end IndexedBinaryInput

end DSPP.Logarithmic.Preprocess
