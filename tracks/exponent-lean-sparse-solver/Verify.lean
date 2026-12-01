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

#guard 4 * factors.directWorkingBits arcBits ≤ chargedDirectFootprint factors arcBits
#guard factors.directWorkingBits arcBits < productSlots factors

private def shortFactors : EncodedFactors 1 1 1 1 2 where
  arcs := #v[(0, 0), (0, 0)]
  allowed := #v[#v[true, false]]
  children := #v[⟨#v[true], [0], []⟩]
  rows := .ofKeys [[true, false]]

#guard EncodedTable.patternCounter unusedCounter none 2 shortFactors shortFactors == 1
#guard EncodedTable.patternCounter unusedCounter none 2 shortFactors
  (shortFactors.setConditions [(0, 1)]) == 0
#guard (shortFactors.directScan 2).1 == 1
#guard ((shortFactors.setConditions [(0, 1)]).directScan 2).1 == 0
#guard decide ((shortFactors.directScan 2).2 ≤ shortFactors.directBitCharge 2 2)
#guard EndpointQuery.prefixNodes 2 3 == 15
#guard EndpointQuery.prefixNodes 0 3 == 1
#guard (groupAssignmentScans (g := 2) (c := 4) (by decide)
  (fun t => if t = 0 then 5 else if t = 1 then 4 else if t = 2 then 3 else 2)).1 == [1, 0, 1, 0]

open Groundwork in
#guard PreparedQueries.readCount (wd (some (197 : ℤ))) == some 197

open Groundwork in
#guard PreparedQueries.readCount (wd (some (-19 : ℤ))) == some 0

private def emptyDemandRows := EncodedRowTrie.ofKeys
  [EncodedTable.key (k := 2) index leftCell [], EncodedTable.key (k := 2) index rightCell []]

private def measuredJoin := EncodedTable.measuredTryJoin 32 unusedCounter 2 none
  input index 0 0 emptyDemandRows Finset.univ [] children.toFinset

private def measuredReplay := EncodedTable.measuredTraceJoin 32 unusedCounter 2 none
  input index 0 0 emptyDemandRows Finset.univ [] children.toFinset

#guard measuredJoin.1
#guard 0 < measuredJoin.2
#guard measuredReplay.1.isSome && (measuredReplay.1.getD []).isEmpty
#guard measuredJoin.2 < measuredReplay.2

private def measuredUnreachable := measuredSparseWire unusedCounter 2
  ((2, 0, 1), [(), ()], [], [(0, 1)])

#guard measuredUnreachable.1 == some (false, none)
#guard 0 < measuredUnreachable.2
#guard (measuredSparseWire unusedCounter 2 ((1, 0, 0), [], [], [])).1.isNone

end DSPP.Sparse.Verification
