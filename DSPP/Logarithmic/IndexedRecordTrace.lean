import DSPP.Logarithmic.IndexedTrace
import DSPP.Logarithmic.TraceBounds

namespace DSPP.Logarithmic.Preprocess

open DirectedInput

namespace IndexedBinaryInput

variable {N m p : Nat} (I : IndexedBinaryInput N m p)

/-- Dispatch and replay the indexed entry using the measured table record
probes. Setup and recovery still use their slot counts. -/
def recordTrace : Option (Vector (List (Fin m × Fin N)) p) × Nat :=
  let index := normalizedIndex N p
  let n := N + (pairCount p + pairCount p)
  let arcs := List.finRange m
  if hz : p = 0 then (some (Vector.ofFn fun i => Fin.elim0 (Fin.cast hz i)), m + 1 + p)
  else
    let check := 1 + 5 * p ^ 2
    if conflictingTerminals I.sources.get I.targets.get then (none, m + check + p)
    else
      let prepared := prepareBinary I.weights I.tails.get I.heads.get I.sources.get I.targets.get
        index arcs
      let before := check + binaryPrepareVisits n p arcs.length
      if prepared.data.reachable then
        let input := binaryTableInput I.weights I.tails.get I.heads.get I.sources.get I.targets.get
          index arcs List.mem_finRange prepared rfl
        let tests := preparedCellTests prepared.data index
        let cells := cellsFor tests input.vertices
        let table := tableRecordTraceAt input (solverWidth (pairCount p)) cells source sink
        let front := before + (n + 1) ^ 2 + pairCount p * (n + solverWidth (pairCount p) + 1)
        ((table.1.map (ArcScan.recoverWithTable index prepared.labels)).map Vector.ofFn,
          m + (front + (cellGenerationSlots tests input.vertices + table.2)) + p)
      else (none, m + before + p)

theorem recordTrace_result : I.recordTrace.1 = I.solve := by
  by_cases hz : p = 0
  · simp [recordTrace, solve, solveRational, hz]
  · by_cases hc : conflictingTerminals I.sources.get I.targets.get = true
    · simp [recordTrace, solve, solveRational, hz, hc]
    · by_cases hr : (prepareBinary I.weights I.tails.get I.heads.get I.sources.get I.targets.get
        (normalizedIndex N p) (List.finRange m)).data.reachable = true
      · simp [recordTrace, solve, solveRational, hz, hc, hr, tableRecordTraceAt_result, solveNormalizedAt]
      · simp [recordTrace, solve, solveRational, hz, hc, hr]

/-- This factor refines table row visits into bounded constituent record
operations. It depends only on the normalized dimensions. -/
def indexedRowProbeFactor : Nat :=
  rowProbeFactor (N + (pairCount p + pairCount p))
    (max (solverWidth (pairCount p)) (pairCount p))

theorem recordTrace_visits :
    I.recordTrace.2 ≤ I.slots * indexedRowProbeFactor (N := N) (p := p) := by
  let w := solverWidth (pairCount p)
  let f := indexedRowProbeFactor (N := N) (p := p)
  have hf : 1 ≤ f := rowProbeFactor_pos ..
  have hscale (a : Nat) : a ≤ a * f := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left a hf
  have withTable {a b c u v : Nat} (h : u ≤ v * f) :
      a + (b + (c + u)) + p ≤ (a + (b + (c + v)) + p) * f := by
    calc
      _ ≤ a * f + (b * f + (c * f + v * f)) + p * f :=
        Nat.add_le_add (Nat.add_le_add (hscale _) (Nat.add_le_add (hscale _)
          (Nat.add_le_add (hscale _) h))) (hscale _)
      _ = _ := by ring
  change _ ≤ _ * f
  unfold recordTrace slots rationalSlots
  dsimp only
  split
  · exact hscale _
  · split
    · exact hscale _
    · split
      · let _ : NeZero (pairCount p) := ⟨by have := two_le_pairCount p; omega⟩
        unfold normalizedSlots
        apply withTable
        let index := normalizedIndex N p
        let arcs := List.finRange m
        let prepared := prepareBinary I.weights I.tails.get I.heads.get I.sources.get I.targets.get index arcs
        let input := binaryTableInput I.weights I.tails.get I.heads.get I.sources.get I.targets.get
          index arcs List.mem_finRange prepared rfl
        let cells := cellsFor (preparedCellTests prepared.data index) input.vertices
        simpa [f, indexedRowProbeFactor, card_vertex, w] using
          tableRecordTraceAt_visits input w cells source sink
      · exact hscale _

theorem indexedRowProbeFactor_le :
    indexedRowProbeFactor (N := N) (p := p) ≤ 31 * I.dimensionBound ^ 4 := by
  let x := I.dimensionBound
  let n := N + (pairCount p + pairCount p)
  let w := max (solverWidth (pairCount p)) (pairCount p)
  obtain ⟨hx, _, _, _, hp, hn, hw, _⟩ := I.dimensions_le
  change 1 ≤ x at hx
  change n + 1 ≤ x at hn
  have hw' : w ≤ x := max_le (by omega) (by omega)
  have hD : w * (2 * w + 1) ≤ 3 * x ^ 2 := by
    calc
      _ ≤ x * (2 * x + x) := Nat.mul_le_mul hw' (by omega)
      _ = _ := by ring
  have hD' : w * (2 * w + 1) + 1 ≤ 4 * x ^ 2 := by
    have := Nat.one_le_pow 2 x hx
    omega
  have hx₂ : x ^ 2 ≤ x ^ 4 := Nat.pow_le_pow_right hx (by decide)
  have hx₄ : 1 ≤ x ^ 4 := Nat.one_le_pow 4 x hx
  unfold indexedRowProbeFactor rowProbeFactor
  change 3 + 2 * n * (n + 1) + 2 * (w * (2 * w + 1)) * (w * (2 * w + 1) + 1) ≤ 31 * x ^ 4
  calc
    _ ≤ 3 + 2 * x * x + 2 * (3 * x ^ 2) * (4 * x ^ 2) := by gcongr <;> omega
    _ = 3 + 2 * x ^ 2 + 24 * x ^ 4 := by ring
    _ ≤ _ := by omega

theorem recordTrace_polynomial :
    I.recordTrace.2 ≤ I.slots * (31 * I.dimensionBound ^ 4) :=
  I.recordTrace_visits.trans (Nat.mul_le_mul_left _ I.indexedRowProbeFactor_le)

end IndexedBinaryInput

end DSPP.Logarithmic.Preprocess
