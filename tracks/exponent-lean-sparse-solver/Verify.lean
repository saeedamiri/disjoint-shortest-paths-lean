import DSPP.Sparse.SolverChecks

namespace DSPP.Sparse.Verification

open DSPP.Logarithmic DSPP.Logarithmic.Preprocess DSPP.Logarithmic.DirectedInput
open IndexedBinaryInput

private def unusedCounter : CountingMachine where
  seed := 0
  run _ _ := ⟨0, 0, 0, 0⟩

#guard runSparseWire unusedCounter ((2, 0, 1), [(), ()], [], [(0, 1)]) == some (false, none)
#guard (runSparseWire unusedCounter ((2, 0, 0), [()], [], [])).isNone
#guard (runSparseWire unusedCounter ((1, 0, 1), [()], [], [(0, 1)])).isNone

private def parallelInput : IndexedBinaryInput 2 2 1 where
  tails := #v[0, 0]
  heads := #v[1, 1]
  sources := #v[0]
  targets := #v[1]
  numerators := #v[3, 1]
  denominators := #v[2, 2]
  numerator_pos i := by fin_cases i <;> decide
  denominator_pos i := by fin_cases i <;> decide

private def index := normalizedIndex 2 1

private def prepared := prepareBinary parallelInput.weights parallelInput.tails.get parallelInput.heads.get
  parallelInput.sources.get parallelInput.targets.get index (List.finRange 2)

private def input := binaryTableInput parallelInput.weights parallelInput.tails.get parallelInput.heads.get
  parallelInput.sources.get parallelInput.targets.get index (List.finRange 2) List.mem_finRange prepared rfl

#guard (fromGraphWire parallelInput.toGraphWire).isSome
#guard prepared.data.reachable
#guard ((ArcScan.recoverWithTable index prepared.labels fun i =>
  if i.val = 0 then [source i, core 0, core 1, sink i] else [source i, sink i]) 0).map
    (fun (e, v) => (e.val, v.val)) == [(1, 1)]

private abbrev V := Vertex (Fin 2) 1

private def comparisons := cappedComparisons prepared.data.table index source sink
private def leftBox : BoxDescription V 2 :=
  (fun _ => none, fun i => if i = 0 then some (some (core 0)) else none)
private def rightBox : BoxDescription V 2 :=
  (fun i => if i = 0 then some (some (core 1)) else none, fun _ => none)
private def leftCell := comparisons.boxMask leftBox
private def rightCell := comparisons.boxMask rightBox
private def children : List (Finset V) := [leftCell, rightCell]
private def demand : Demand V 2 := (0, core 1, core 0)
private def pattern : CrossingPattern V 2 :=
  (List.range 7).map fun i =>
    if i % 2 = 0 then (demand, rightCell, leftCell) else (demand, leftCell, rightCell)

#guard leftCell.card == 2 && rightCell.card == 4
#guard decide (leftCell ∪ rightCell = Finset.univ ∧ Disjoint leftCell rightCell)
#guard pattern.check [demand] children (solverWidth 2)
#guard EncodedTable.joinLevel (some 0) children.length == none
#guard decide (pattern.length ≤ EncodedTable.joinLimit children.length (solverWidth 2) (solverCrossings 2))

private def factors := EncodedTable.encode input index .empty pattern [demand] children
private def arcBits := arcIdentifierBits input

#guard ((factors.allowed.get ⟨0, by decide⟩).toList).all (!·)

private theorem directUsesProduct (M : CountingMachine) :
    EncodedTable.patternCounter M none arcBits factors factors =
      (Finset.univ.filter fun z => factors.endpointQuery.accepts z = true).card :=
  factors.endpointQuery.directCount_exact

private theorem directUsesPrefixes (M : CountingMachine) :
    EncodedTable.patternCounter M none arcBits factors factors =
      factors.endpointQuery.directCount := rfl

private def productSlots {n k c x a : ℕ} (_ : EncodedFactors n k c x a) : ℕ := a ^ x

private theorem productSlots_eq {n k c x a : ℕ} (F : EncodedFactors n k c x a) :
    productSlots F = (Finset.univ : Finset (EndpointQuery.Assignment x a)).card := by
  simp [productSlots, EndpointQuery.Assignment]

private def chargedDirectFootprint {n k c x a : ℕ} (F : EncodedFactors n k c x a) (b : ℕ) : ℕ :=
  let Q := F.directPrepared b
  let d := F.queryEnvelope 1 b
  let I := CountingMachineInput.ofNetwork 0 Q.budget 1 (Q.plan.countingJoin b F).network
  Q.retainedTapeEnvelope d (40 * (I.bits + 1)) + (d + 1) ^ 4 + 2

#eval (chargedDirectFootprint factors arcBits, productSlots factors)

private def productFitsLedger : Bool := decide (productSlots factors ≤ chargedDirectFootprint factors arcBits)

/--
error: Expression
  productFitsLedger
did not evaluate to `true`
-/
#guard_msgs in
#guard productFitsLedger

end DSPP.Sparse.Verification
