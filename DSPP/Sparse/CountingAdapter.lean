import DSPP.Sparse.CountingAdapterGrouping
import DSPP.Sparse.CountingAdapterPieces
import CountedInstance.Pairs

namespace DSPP.Sparse.CountingAdapter

open Groundwork Printed ExplicitCost QueryMachines

/-- The tape simulator supplies the bit-step field. It receives the metadata and
the observed operation, state and query counters of the arithmetic run. -/
abbrev TapeMeter := CountingMachineInput → WireProvider → Profile → ℕ

def machine (seed C₀ C₁ : ℕ) (E : QueryMachine TableQuery ℤ CliqueInput ℤ)
    (meter : TapeMeter) : CountingMachine where
  seed := seed
  run I wire :=
    match execute seed C₀ C₁ E I wire with
    | none => ⟨0, 0, 0, 0⟩
    | some (value, p) => ⟨value, p.operations, p.stateSize, meter I wire p⟩

@[simp] theorem machine_value (seed C₀ C₁ : ℕ) (E : QueryMachine TableQuery ℤ CliqueInput ℤ)
    (meter : TapeMeter) (I : CountingMachineInput) (wire : WireProvider) :
    ((machine seed C₀ C₁ E meter).run I wire).value =
      ((execute seed C₀ C₁ E I wire).map Prod.fst).getD 0 := by
  unfold machine
  cases h : execute seed C₀ C₁ E I wire with
  | none => rfl
  | some p => obtain ⟨v, p⟩ := p; rfl

theorem exists_machine_exact (seed C₀ : ℕ) (E : QueryMachine TableQuery ℤ CliqueInput ℤ)
    {e : ℕ → ℝ} (hl : CliqueLevels.Levels (Levels.Gen.K seed) e C₀)
    (hs : CliqueLevels.Solves E (Levels.Gen.K seed) e C₀) :
    ∃ C₁ : ℕ, ∀ meter : TapeMeter, (machine seed C₀ C₁ E meter).Exact := by
  obtain ⟨C₁, hBounds⟩ := exists_execute_bounds seed C₀ E hl hs
  refine ⟨C₁, fun meter j P B N wire hN hw => ?_⟩
  let unitWire : WireProvider := fun w => ((wire w).1, 1)
  obtain ⟨p, hp, _⟩ := hBounds j P B 1 N unitWire hN hw (by decide) (fun _ _ => le_rfl)
  rw [machine_value, execute_value_congr seed C₀ C₁ E _ (wire' := unitWire) (fun _ => rfl), hp]
  rfl

theorem exists_native_machine : ∃ p c C₀ C₁ : ℕ,
    (groupingProgram (piecesSeed p c) (cliqueProgram p c)).PolyTimeSteps ∧
    ∀ meter : TapeMeter, (machine (piecesSeed p c) C₀ C₁ (cliqueProgram p c) meter).Exact := by
  obtain ⟨p, c, C₀, hSeed, hC₀, hPoly, hSolves⟩ := exists_cliqueProgram
  obtain ⟨hLevels, _, _, _⟩ := CountedInstance.thePairsMeetTheClauses (piecesSeed p c) C₀ hSeed hC₀
  obtain ⟨C₁, hExact⟩ := exists_machine_exact (piecesSeed p c) C₀ (cliqueProgram p c) hLevels hSolves
  exact ⟨p, c, C₀, C₁, groupingProgram_poly _ _ hPoly, hExact⟩

end DSPP.Sparse.CountingAdapter
