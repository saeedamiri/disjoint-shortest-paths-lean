import DSPP.Sparse.CountingAdapterCosts
import DSPP.Sparse.CountingAdapterTape

namespace DSPP.Sparse.CountingAdapter

open Groundwork Groundwork.TM QueryMachines

/-- A fixed finite-alphabet simulator for a query machine with a verified
stepped provider. The proof uses the prices and peak size measured by `drive`.
The provider's state space and the retained context enter the tape bound. -/
theorem exists_priced_simulation {α C : Type} [Enc α] [Enc C] [HasSize C]
    (M : QueryMachine CountingQuery.Wire ℤ α ℤ) (R : Stepped (C × CountingQuery.Wire) ℤ)
    [IsPolyT (M.plug R)] :
    ∃ (program : Host.FrIO) (degree : ℕ),
      ∀ (context : C) (input : α) (wire : WireProvider) (fuel : ℕ) (v : ℤ) (p : Profile) (providerSpace : ℕ),
        drive M wire fuel (M.init input) {} = some (v, p) →
        (∀ q a, (wire q).1 = some a → R.Runs (context, q) (price wire q) providerSpace a) →
        program.Within (withIO [] (st (wd (context, input) ++ []) [] [] []))
          (degree * (p.operations + 1) * (len (context, input) + size context + p.stateSize + providerSpace + 2) ^ degree)
          (withIO [true] (st (wd (some v : Option ℤ) ++ []) [] [] [])) := by
  obtain ⟨program, d, hTape⟩ := exists_integerTape (M.plug R)
  refine ⟨program, 3 * d, fun context input wire fuel v p providerSpace hRun hProvider => ?_⟩
  have hPlug := plug_measured_run M R context input wire fuel v p providerSpace hRun hProvider
  apply (hTape (context, input) v _ _ hPlug).mono
  let base := len (context, input) + size context + p.stateSize + providerSpace + 2
  have hBase : len (context, input) + (size context + p.stateSize + providerSpace + 1) + 1 = base := by
    dsimp [base]
    omega
  rw [hBase]
  have hStep : d * (3 * p.operations + 1) ≤ 3 * d * (p.operations + 1) := by
    calc
      _ ≤ d * (3 * (p.operations + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hPow : base ^ d ≤ base ^ (3 * d) :=
    Nat.pow_le_pow_right (by dsimp [base]; omega) (by omega)
  exact Nat.mul_le_mul hStep hPow

end DSPP.Sparse.CountingAdapter
