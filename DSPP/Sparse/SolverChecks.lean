import DSPP.Sparse.SolverRationalWork

namespace DSPP.Sparse

#guard heightFloor 3 == 1
#guard heightFloor 4 == 2
#guard (groupAssignment (g := 2) (c := 4) (by decide) fun t =>
  if t = 0 then 5 else if t = 1 then 4 else if t = 2 then 3 else 2).toList == [1, 0, 1, 0]
#guard CountingMachine.labelBits 2 (3 * 2 ^ 8) 1 4 == 97

#print axioms EncodedTable.decideRoot_correct
#print axioms EncodedTable.recoverRoot_sound
#print axioms EncodedTable.recoverRoot_correct
#print axioms EncodedTable.totalPatternSlots_le_power
#print axioms EncodedTable.pattern_network_bounds
#print axioms PreparedQueries.counted_run_bounds
#print axioms groupedLogCharge_le
#print axioms Logarithmic.Preprocess.IndexedBinaryInput.solveSparse_correct
#print axioms Logarithmic.Preprocess.IndexedBinaryInput.decideSparse_correct
#print axioms EncodedTable.recoverEntryCounted_result
#print axioms EncodedTable.traversalWork_le_power
#print axioms PreparedQueries.sequentialFootprint_le_pow
#print axioms grouped_tape_growth
#print axioms totalExponent_le
#print axioms originalVertexPower_le
#print axioms Logarithmic.Preprocess.IndexedBinaryInput.nativeSparseWork_le

end DSPP.Sparse
