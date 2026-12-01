import DSPP
import DSPP.Sparse.SolverDirectEnumeration
import DSPP.Sparse.SolverOuterCertificate
import DSPP.Sparse.SolverPreparedTape
import DSPP.Sparse.SolverPrefixCharge
import DSPP.Sparse.SolverRationalCertificate
import DSPP.Sparse.SolverRationalWork
import DSPP.Sparse.SolverWireCertificate

namespace DSPP.Sparse

open Logarithmic.Preprocess.IndexedBinaryInput

#guard heightFloor 3 == 1
#guard heightFloor 4 == 2
#guard (groupAssignment (g := 2) (c := 4) (by decide) fun t =>
  if t = 0 then 5 else if t = 1 then 4 else if t = 2 then 3 else 2).toList == [1, 0, 1, 0]
#guard CountingMachine.labelBits 2 (3 * 2 ^ 8) 1 4 == 97
#guard EndpointQuery.countPrefixes 2 3 (fun z => z 0 == z 1) == 4

private def unreachableInput : Logarithmic.Preprocess.IndexedBinaryInput 2 0 1 where
  tails := #v[]
  heads := #v[]
  sources := #v[0]
  targets := #v[1]
  numerators := #v[]
  denominators := #v[]
  numerator_pos e := e.elim0
  denominator_pos e := e.elim0

example (M : CountingMachine) : unreachableInput.runSparse M = (false, none) := by
  rfl

private def invalidDenominator : GraphWire :=
  ((1, 1, 0), [()], [(0, 0, 1, 0)], [])

#guard (!(fromGraphWire invalidDenominator).isSome)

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
#print axioms CountingProvider.exists_counted_prepared_tape
#print axioms exists_concrete_rational_solver
#print axioms EncodedFactors.directScan_work
#print axioms PreparedQueries.protocol_and_tape_le
#print axioms EncodedTable.conditionedPreparedTape
#print axioms EncodedTable.conditionedJoinExecution
#print axioms EncodedTable.conditionedPatternExecution_cost
#print axioms EncodedTable.observedPrefix_le
#print axioms EncodedTable.observedBitTraversalWork_le
#print axioms Logarithmic.Preprocess.IndexedBinaryInput.sparseBitWork_le_manuscript
#print axioms exists_rational_solver_bit_envelope
#print axioms exists_rational_wire_driver
#print axioms EncodedTable.joinCallsRealized_of_tape
#print axioms EncodedTable.outerFieldWork_fits
#print axioms EncodedTable.measuredReadyStage_le
#print axioms Logarithmic.Preprocess.IndexedBinaryInput.measuredSparseWire_result
#print axioms Logarithmic.Preprocess.IndexedBinaryInput.measuredSparseWire_le_manuscript
#print axioms exists_measured_rational_wire_driver

end DSPP.Sparse
