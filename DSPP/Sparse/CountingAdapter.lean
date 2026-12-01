import DSPP.Sparse.CountingAdapterGrouping
import DSPP.Sparse.CountingAdapterPieces
import CountedInstance.Pairs

namespace DSPP.Sparse.CountingAdapter

open Groundwork Printed ExplicitCost QueryMachines

/-- A caller may record a bit charge separately from the native operation and
state counters. The tape certificate uses the finite prepared provider. -/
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
  change (match execute seed C₀ C₁ E I wire with
    | none => (⟨0, 0, 0, 0⟩ : CountingMachineResult)
    | some (value, p) => ⟨value, p.operations, p.stateSize, meter I wire p⟩).value = _
  cases h : execute seed C₀ C₁ E I wire with
  | none => rfl
  | some p => obtain ⟨v, p⟩ := p; rfl

theorem machine_run_of_execute (seed C₀ C₁ : ℕ) (E : QueryMachine TableQuery ℤ CliqueInput ℤ)
    (meter : TapeMeter) (I : CountingMachineInput) (wire : WireProvider) (v : ℤ) (p : Profile)
    (h : execute seed C₀ C₁ E I wire = some (v, p)) :
    (machine seed C₀ C₁ E meter).run I wire = ⟨v, p.operations, p.stateSize, meter I wire p⟩ := by
  change (match execute seed C₀ C₁ E I wire with
    | none => (⟨0, 0, 0, 0⟩ : CountingMachineResult)
    | some (value, q) => ⟨value, q.operations, q.stateSize, meter I wire q⟩) = _
  rw [h]

/-- A valid input reaches a successful halt even when the network value is zero. -/
def Completes (seed C₀ C₁ : ℕ) (E : QueryMachine TableQuery ℤ CliqueInput ℤ) : Prop :=
  ∀ (j P B : ℕ) (N : CountingNetwork (3 * countingLevel seed j ^ 8)) (wire : WireProvider),
    N.Valid P B → (∀ w, (wire w).1 = N.wireAnswer w) →
    ∃ p, execute seed C₀ C₁ E (.ofNetwork j P B N) wire = some (N.value, p)

theorem exists_machine_counted (seed C₀ : ℕ) (E : QueryMachine TableQuery ℤ CliqueInput ℤ)
    {e : ℕ → ℝ} {R : ℝ} (hSeed : 1 ≤ seed) (hl : CliqueLevels.Levels (Levels.Gen.K seed) e C₀)
    (hs : CliqueLevels.Solves E (Levels.Gen.K seed) e C₀)
    (hRate : ∀ j, e j ≤ R / Real.sqrt (Real.logb 2 (Levels.Gen.K seed j))) :
    ∃ C₁ : ℕ, Completes seed C₀ C₁ E ∧
      ∀ meter : TapeMeter, (machine seed C₀ C₁ E meter).Counted e R C₀ (2 * C₁) := by
  obtain ⟨C₁, hBounds⟩ := exists_execute_bounds seed C₀ E hl hs
  have hCompletes : Completes seed C₀ C₁ E := by
    intro j P B N wire hN hw
    let I := CountingMachineInput.ofNetwork j P B N
    let unitWire : WireProvider := fun w => ((wire w).1, 1)
    obtain ⟨p, hp, _⟩ := hBounds j P B 1 N unitWire hN hw (by decide) (fun _ _ => le_rfl)
    have hValue : (execute seed C₀ C₁ E I wire).map Prod.fst = some N.value := by
      exact (execute_value_congr seed C₀ C₁ E I (wire := wire) (wire' := unitWire) (fun _ => rfl)).trans
        (congrArg (fun out : Option (ℤ × Profile) => out.map Prod.fst) hp)
    change ∃ p, execute seed C₀ C₁ E I wire = some (N.value, p)
    cases hRun : execute seed C₀ C₁ E I wire with
    | none => simp [hRun] at hValue
    | some result =>
      obtain ⟨v, p⟩ := result
      have hv : v = N.value := by simpa only [hRun, Option.map_some, Option.some.injEq] using hValue
      exact ⟨p, by rw [hv]⟩
  refine ⟨C₁, hCompletes, fun meter => ?_⟩
  let M := machine seed C₀ C₁ E meter
  have hExact : M.Exact := by
    intro j P B N wire hN hw
    obtain ⟨p, hp⟩ := hCompletes j P B N wire hN hw
    change ((machine seed C₀ C₁ E meter).run _ wire).value = _
    rw [machine_value]
    exact congrArg (fun out : Option (ℤ × Profile) => (out.map Prod.fst).getD 0) hp
  refine ⟨hSeed, ?_, ?_, hExact, ?_⟩
  · intro j
    have hK : (1 : ℝ) ≤ Levels.Gen.K seed j := by exact_mod_cast (show 1 ≤ Levels.Gen.K seed j by have := hl.K_two j; omega)
    have hLog := Real.logb_nonneg (b := 2) (by norm_num) hK
    exact (by positivity : 0 ≤ 1 / Real.logb 2 (Levels.Gen.K seed j) ^ C₀).trans (hl.e_ge j)
  · intro j
    change e j ≤ R / Real.sqrt (Real.logb 2 (countingLevel seed j))
    rw [countingLevel_eq_K]
    exact hRate j
  · intro j P B price N wire hN hw hPrice hQuery
    dsimp only
    let K := countingLevel seed j
    let g := 3 * K ^ 8
    let lam := CountingMachine.labelBits K g P N.totalCapacity
    let width := CountingMachine.cliqueBits K g P B
    let I := CountingMachineInput.ofNetwork j P B N
    let base := (g : ℝ) * ((P : ℝ) + B)
    obtain ⟨p, hp, hop, hspace, _⟩ := hBounds j P B price N wire hN hw hPrice hQuery
    have hRun : M.run I wire = ⟨N.value, p.operations, p.stateSize, meter I wire p⟩ := by
      exact machine_run_of_execute seed C₀ C₁ E meter I wire N.value p hp
    have hClique := CountingMachine.cliqueBound_le_ceiling (e j) K C₀ lam width
    have hG : (1 : ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g from M.groups_pos j)
    have hP : (1 : ℝ) ≤ P := by exact_mod_cast hN.positiveLengthBudget
    have hSum : (1 : ℝ) ≤ (P : ℝ) + B := hP.trans (le_add_of_nonneg_right (Nat.cast_nonneg B))
    have hBase : 1 ≤ base := by
      unfold base
      simpa only [one_mul] using mul_le_mul hG hSum (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
    change (↑(M.run I wire).operations : ℝ) ≤ ((K : ℝ) ^ g +
      (CountingMachine.cliqueCeiling (e j) K C₀ lam width : ℝ) * (2 : ℝ) ^ (2 * (g : ℝ) * P / K) * price) *
      base ^ (2 * C₁) ∧
      (↑(M.run I wire).stateSize : ℝ) ≤ (CountingMachine.cliqueCeiling (e j) K C₀ lam width : ℝ) +
        (base + (2 * K).size + 1) ^ (2 * C₁)
    rw [hRun]
    constructor
    · apply hop.trans
      change ((K : ℝ) ^ g + CountingMachine.cliqueBound (e j) K C₀ lam width * _ * _) * base ^ C₁ ≤ _
      refine mul_le_mul ?_ (pow_le_pow_right₀ hBase (by omega)) (by positivity) (by positivity)
      have hMul := mul_le_mul_of_nonneg_right hClique
        (by positivity : 0 ≤ (2 : ℝ) ^ (2 * (g : ℝ) * P / K))
      exact add_le_add_right (mul_le_mul_of_nonneg_right hMul (Nat.cast_nonneg price)) _
    · exact hspace.trans (add_le_add_left hClique _)

theorem exists_native_machine : ∃ p c C₀ C₁ : ℕ,
    (groupingProgram (piecesSeed p c) (cliqueProgram p c)).PolyTimeSteps ∧
    Completes (piecesSeed p c) C₀ C₁ (cliqueProgram p c) ∧
    ∀ meter : TapeMeter, (machine (piecesSeed p c) C₀ C₁ (cliqueProgram p c) meter).Counted
      (Levels.Gen.e (1 / Real.sqrt 2) (piecesSeed p c)) (↑(3 * piecesSeed p c + 6 : ℕ) : ℝ) C₀ (2 * C₁) := by
  obtain ⟨p, c, C₀, hSeed, hC₀, hPoly, hSolves⟩ := exists_cliqueProgram
  obtain ⟨hLevels, _, _, hRate⟩ := CountedInstance.thePairsMeetTheClauses (piecesSeed p c) C₀ hSeed hC₀
  obtain ⟨C₁, hComplete, hCounted⟩ := exists_machine_counted (piecesSeed p c) C₀ (cliqueProgram p c)
    (by omega) hLevels hSolves (by simpa only [MainTheoremForms.lg] using hRate)
  exact ⟨p, c, C₀, C₁, groupingProgram_poly _ _ hPoly, hComplete, hCounted⟩

end DSPP.Sparse.CountingAdapter

#print axioms DSPP.Sparse.CountingAdapter.exists_native_machine
