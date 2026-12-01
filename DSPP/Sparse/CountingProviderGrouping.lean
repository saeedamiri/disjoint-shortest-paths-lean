import DSPP.Sparse.CountingAdapterGrouping
import DSPP.Sparse.CountingProviderSimulation

namespace DSPP.Sparse.CountingProvider

open Groundwork Groundwork.TM Printed ExplicitCost QueryMachines CountingAdapter

/-- Apply the finite provider to the actual grouping program and the metadata
written by the arithmetic wrapper. The provider and the grouping program are
fixed before receiving either the record or the network metadata. -/
theorem exists_grouped_tape (seed C₀ C₁ : ℕ) (E : QueryMachine TableQuery ℤ CliqueInput ℤ)
    (hE : E.PolyTimeSteps) :
    ∃ (tape : Host.FrIO) (degree : ℕ),
      ∀ {n k c x a g b : ℕ} (Q : PreparedQueries n k c x a g)
        (hv : (Q.plan.countingJoin Q.width Q.factors).network.Valid Q.budget 1)
        (I : CountingMachineInput) (v : ℤ) (p : Profile),
        execute seed C₀ C₁ E I (Q.wire b) = some (v, p) →
        ∃ K, boundedCountingLevel seed I.level I.lengths.length = some K ∧
          let input := groupingInputOn K I
          tape.Within (withIO [] (st (wd (encode Q, input) ++ []) [] [] []))
            (degree * (p.operations + 1) * (len (encode Q, input) + size (encode Q) +
              p.stateSize + providerSpace (encode Q) g Q.budget + 2) ^ degree)
            (withIO [true] (st (wd (some v : Option ℤ) ++ []) [] [] [])) := by
  obtain ⟨tape, d, hTape⟩ := exists_prepared_tape (groupingProgram seed E) (groupingProgram_poly seed E hE)
  refine ⟨tape, d, fun Q hv I v p h => ?_⟩
  unfold execute at h
  cases hK : boundedCountingLevel seed I.level I.lengths.length with
  | none => simp [hK] at h
  | some K =>
    refine ⟨K, hK, ?_⟩
    dsimp only
    exact hTape Q hv (groupingInputOn K I) _ v p (by simpa only [hK, Option.bind_some] using h)

end DSPP.Sparse.CountingProvider
