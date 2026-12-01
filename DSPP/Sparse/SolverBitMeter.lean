import DSPP.Sparse.SolverEncoding

namespace DSPP.Sparse

/-- Charge the complete represented provider and metadata at each tape step,
    including the arithmetic state from the native solver's run. -/
def preparedBitCharge {n k c x a : ℕ} (M : CountingMachine) (j dimension degree : ℕ)
    (Q : PreparedQueries n k c x a (M.groups j)) : ℕ :=
  let N := (Q.plan.countingJoin Q.width Q.factors).network
  let I := CountingMachineInput.ofNetwork j Q.budget 1 N
  let out := Q.run M j dimension
  degree * (out.operations + 1) * (Q.sequentialFootprint dimension + 40 * (I.bits + 1) +
    6 * (M.groups j + Q.budget) + 48 + out.stateSize + 2) ^ degree

end DSPP.Sparse
