import DSPP.Sparse.SolverOuterDriver

namespace DSPP.Logarithmic.Preprocess.IndexedBinaryInput

open DirectedInput Sparse

private def shortWire : GraphWire := ((2, 1, 1), [(), ()], [(0, 1, 3, 2)], [(0, 1)])
private def badHeader : GraphWire := ((3, 1, 1), [(), ()], [(0, 1, 3, 2)], [(0, 1)])
private def badDenominator : GraphWire := ((2, 1, 1), [(), ()], [(0, 1, 3, 0)], [(0, 1)])

#guard (decodeGraphWireWithWork (graphWireFieldWork shortWire) shortWire).1.isSome
#guard (decodeGraphWireWithWork (graphWireFieldWork badHeader) badHeader).1.isNone
#guard (decodeGraphWireWithWork (graphWireFieldWork badDenominator) badDenominator).1.isNone
#guard (decodeGraphWireWithWork 100 badHeader).2 < (decodeGraphWireWithWork 100 badDenominator).2

private def fixedMachine : CountingMachine where
  seed := 1
  run := fun _ _ => ⟨0, 0, 0, 0⟩

private def unavailable : GraphWire := ((2, 0, 1), [(), ()], [], [(0, 1)])
private def unreachableRun := runSparseWireWithOuterWork fixedMachine
  (fun _ _ _ _ _ => ((false, none), 0)) unavailable

#guard unreachableRun.1 == some (false, none)
#guard 0 < unreachableRun.2

private def recoveredLabels : Option WitnessWire :=
  (decodeGraphWireWithWork (graphWireFieldWork shortWire) shortWire).1.map fun B =>
    let b := B.preparedBitData.1
    let Q (i : Fin (pairCount 1)) : List (Vertex (Fin 2) 1) :=
      if i = originalPair ⟨0, by decide⟩ then [source i, core 0, core 1, sink i]
      else [source i, sink i]
    let recovered := recoverWithWork B.preparedAccess (normalizedIndex 2 1) b.labels Q
    (witnessWireWithWork B.preparedAccess recovered.1).1

#guard recoveredLabels == some [[(0, 1)]]

private def labelCopyCharged : Bool :=
  match (decodeGraphWireWithWork (graphWireFieldWork shortWire) shortWire).1 with
  | none => false
  | some B =>
    let updated := B.preparedScanStep B.weights.denominatorProduct ArcScan.empty (.inl ⟨0, by decide⟩)
    decide (4 * (preparedDimension 2 1 * preparedDimension 2 1) * B.preparedAccess ≤ updated.2)

#guard labelCopyCharged

#print axioms decodeGraphWireWithWork_result
#print axioms decodeGraphWireWithWork_le
#print axioms sparseOuterFrontWithWork_result
#print axioms sparseOuterFrontWithWork_le
#print axioms runSparseWireWithOuterWork_result
#print axioms runSparseWireWithOuterWork_le

end DSPP.Logarithmic.Preprocess.IndexedBinaryInput
