import DSPP.Sparse.SolverDecision
import DSPP.Sparse.CountingAdapterClosed

namespace DSPP.Sparse

open Groundwork Groundwork.TM Printed ExplicitCost QueryMachines CountingAdapter CountingProvider
open Logarithmic.Preprocess

/-- The native solver reads the count. The prepared tape meter is chosen when
    a concrete grouped request is serialized. -/
def solverMachine (p c C₀ C₁ : ℕ) : CountingMachine :=
  machine (piecesSeed p c) C₀ C₁ (cliqueProgram p c) (fun _ _ _ => 0)

def RationalSolverCorrect (M : CountingMachine) : Prop :=
  ∀ {n m k : ℕ} (input : IndexedBinaryInput n m k),
    (input.decideSparse M = true ↔ input.graphInput.HasSolution) ∧
      ((input.solveSparse M).isSome = true ↔ input.graphInput.HasSolution) ∧
      ∀ P, input.solveSparse M = some P →
        input.graphInput.graph.IsVertexSolution input.sources.get input.targets.get P.get

theorem rationalSolverCorrect_of_exact {M : CountingMachine} (hM : M.Exact) : RationalSolverCorrect M := by
  intro n m k input
  exact ⟨input.decideSparse_correct M hM, input.solveSparse_correct M hM, fun _ => input.solveSparse_sound M hM⟩

/-- Charge the complete represented provider and metadata at each tape step,
    including the arithmetic state from the native solver's run. -/
def preparedBitCharge {n k c x a : ℕ} (M : CountingMachine) (j dimension degree : ℕ)
    (Q : PreparedQueries n k c x a (M.groups j)) : ℕ :=
  let N := (Q.plan.countingJoin Q.width Q.factors).network
  let I := CountingMachineInput.ofNetwork j Q.budget 1 N
  let out := Q.run M j dimension
  degree * (out.operations + 1) * (Q.sequentialFootprint dimension + 40 * (I.bits + 1) +
    6 * (M.groups j + Q.budget) + 48 + out.stateSize + 2) ^ degree

theorem preparedBitCharge_covers_meter {n k c x a : ℕ} (p q C₀ C₁ j dimension degree : ℕ)
    (Q : PreparedQueries n k c x a ((solverMachine p q C₀ C₁).groups j)) :
    let M := solverMachine p q C₀ C₁
    let measured := machine (piecesSeed p q) C₀ C₁ (cliqueProgram p q) (preparedTapeMeter Q dimension degree)
    (Q.run measured j dimension).value = (Q.run M j dimension).value ∧
      (Q.run measured j dimension).bitSteps ≤ preparedBitCharge M j dimension degree Q := by
  let seed := piecesSeed p q
  let E := cliqueProgram p q
  let I := CountingMachineInput.ofNetwork j Q.budget 1 (Q.plan.countingJoin Q.width Q.factors).network
  let wire := Q.wire dimension
  let M := solverMachine p q C₀ C₁
  let measured := machine seed C₀ C₁ E (preparedTapeMeter Q dimension degree)
  cases h : execute seed C₀ C₁ E I wire with
  | none =>
    have empty (meter : TapeMeter) : (machine seed C₀ C₁ E meter).run I wire = ⟨0, 0, 0, 0⟩ := by
      unfold machine
      dsimp only
      rw [h]
    have hMeasured : Q.run measured j dimension = ⟨0, 0, 0, 0⟩ := empty _
    have hNative : Q.run M j dimension = ⟨0, 0, 0, 0⟩ := empty _
    change (Q.run measured j dimension).value = (Q.run M j dimension).value ∧
      (Q.run measured j dimension).bitSteps ≤ preparedBitCharge M j dimension degree Q
    rw [hMeasured, hNative]
    exact ⟨rfl, Nat.zero_le _⟩
  | some result =>
    obtain ⟨value, profile⟩ := result
    have hMeasured : Q.run measured j dimension = ⟨value, profile.operations, profile.stateSize,
        preparedTapeMeter Q dimension degree I wire profile⟩ :=
      machine_run_of_execute seed C₀ C₁ E _ I wire value profile h
    have hNative : Q.run M j dimension = ⟨value, profile.operations, profile.stateSize, 0⟩ :=
      machine_run_of_execute seed C₀ C₁ E (fun _ _ _ => 0) I wire value profile h
    change (Q.run measured j dimension).value = (Q.run M j dimension).value ∧
      (Q.run measured j dimension).bitSteps ≤ preparedBitCharge M j dimension degree Q
    unfold preparedBitCharge
    dsimp only
    rw [hMeasured, hNative]
    exact ⟨rfl, le_rfl⟩

/-- The tape accepts any valid prepared grouped request and returns its
    signed count within the caller's bit-step allowance. -/
def PreparedTapeAgrees (M : CountingMachine) (degree : ℕ) (tape : Host.FrIO) : Prop :=
  ∀ {n k children x a : ℕ} (j dimension : ℕ)
    (Q : PreparedQueries n k children x a (M.groups j)),
    Q.plan.Fits Q.factors dimension → Q.width ≤ dimension →
    (Q.plan.countingJoin Q.width Q.factors).network.Valid Q.budget 1 →
    let N := (Q.plan.countingJoin Q.width Q.factors).network
    let I := CountingMachineInput.ofNetwork j Q.budget 1 N
    let input := groupingInputOn (M.level j) I
    let out := Q.run M j dimension
    out.value = N.value ∧
      tape.Within (withIO [] (st (wd (encode Q, input) ++ []) [] [] []))
        (preparedBitCharge M j dimension degree Q)
        (withIO [true] (st (wd (some out.value : Option ℤ) ++ []) [] [] []))

/-- One choice of counting constants and one finite grouped tape serve every
    indexed graph. The native decision and recovery use the same signed count. -/
theorem exists_concrete_rational_solver :
    ∃ (p c C₀ C₁ degree : ℕ) (tape : Host.FrIO),
      let M := solverMachine p c C₀ C₁
      let seed := piecesSeed p c
      M.Counted (Levels.Gen.e (1 / Real.sqrt 2) seed) (↑(3 * seed + 6 : ℕ) : ℝ) C₀ (2 * C₁) ∧
      RationalSolverCorrect M ∧ PreparedTapeAgrees M degree tape := by
  obtain ⟨p, c, C₀, C₁, degree, tape, hCounted, hTape⟩ := exists_counted_prepared_tape
  let M := solverMachine p c C₀ C₁
  have hM : M.Counted (Levels.Gen.e (1 / Real.sqrt 2) (piecesSeed p c))
      (↑(3 * piecesSeed p c + 6 : ℕ) : ℝ) C₀ (2 * C₁) := hCounted _
  refine ⟨p, c, C₀, C₁, degree, tape, hM, rationalSolverCorrect_of_exact hM.exact, ?_⟩
  intro n k children x a j dimension Q hFit hWidth hValid
  obtain ⟨hValue, hExecution⟩ := hTape j dimension Q hFit hWidth hValid
  obtain ⟨hEq, hCharge⟩ := preparedBitCharge_covers_meter p c C₀ C₁ j dimension degree Q
  let I := CountingMachineInput.ofNetwork j Q.budget 1 (Q.plan.countingJoin Q.width Q.factors).network
  let initial := withIO [] (st (wd (encode Q, groupingInputOn (M.level j) I) ++ []) [] [] [])
  let final (v : ℤ) := withIO [true] (st (wd (some v : Option ℤ) ++ []) [] [] [])
  let measured := machine (piecesSeed p c) C₀ C₁ (cliqueProgram p c) (preparedTapeMeter Q dimension degree)
  have hMeasured : tape.Within initial (Q.run measured j dimension).bitSteps
      (final (Q.run measured j dimension).value) := hExecution
  have hOutput := congrArg (fun v => tape.Within initial (preparedBitCharge M j dimension degree Q)
    (final v)) hEq
  exact ⟨hEq.symm.trans hValue, hOutput.mp (hMeasured.mono hCharge)⟩

end DSPP.Sparse
