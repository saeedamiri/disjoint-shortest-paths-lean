import DSPP.Sparse.CountingAdapter
import DSPP.Sparse.CountingAdapterInput
import DSPP.Sparse.CountingProviderBounds
import DSPP.Sparse.CountingProviderGrouping

namespace DSPP.Sparse.CountingProvider

open Groundwork Groundwork.TM Printed ExplicitCost QueryMachines CountingAdapter

/-- The tape retains the grouping metadata and the complete exported record,
including the child table, while carrying the current counting state. -/
def preparedTapeMeter {n k c x a g : ℕ} (Q : PreparedQueries n k c x a g) (b degree : ℕ) : TapeMeter :=
  fun input _ profile => degree * (profile.operations + 1) *
    (Q.sequentialFootprint b + 40 * (input.bits + 1) + 6 * (g + Q.budget) + 48 + profile.stateSize + 2) ^ degree

/-- A polynomial bound on the trie size contributes twice its exponent to the
retained input size, including the copied keys. Every tape operation pays for
that retained input and the suspended arithmetic state. -/
theorem preparedTapeMeter_le_power {n k c x a g b degree N A B T u s r : ℕ}
    (Q : PreparedQueries n k c x a g) (I : CountingMachineInput) (wire : WireProvider) (p : Profile)
    (hOps : p.operations + 1 ≤ T * (N + 2) ^ u)
    (hPayload : 468 * (b + 1) ^ 4 + 40 * (I.bits + 1) + 6 * (g + Q.budget) + 48 +
      p.stateSize + 2 ≤ A * (N + 2) ^ s)
    (hTrie : Q.factors.rows.bits + 1 ≤ B * (N + 2) ^ r) :
    preparedTapeMeter Q b degree I wire p ≤
      degree * T * (A + 27 * B ^ 2) ^ degree * (N + 2) ^ (u + degree * max s (2 * r)) := by
  have hRows : 3 * PreparedQueries.sequentialRowBits Q.factors.rows ≤ 27 * B ^ 2 * (N + 2) ^ (2 * r) := by
    unfold PreparedQueries.sequentialRowBits
    calc
      _ = 27 * (Q.factors.rows.bits + 1) ^ 2 := by ring
      _ ≤ 27 * (B * (N + 2) ^ r) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hTrie _)
      _ = _ := by rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm r 2]; ring
  have hRoof := scan_budget_le (degree := degree) hOps hPayload hRows
  unfold preparedTapeMeter PreparedQueries.sequentialFootprint
  convert hRoof using 2; ac_rfl

/-- The pinned construction supplies fixed piece and grouping constants, a
counted arithmetic program, and a single finite tape program for all prepared
inputs. `preparedTapeMeter` bounds the closed run when the caller provides the
represented wire. Both programs return the same signed integer. -/
theorem exists_counted_prepared_tape :
    ∃ (p c C₀ C₁ degree : ℕ) (tape : Host.FrIO),
      let seed := piecesSeed p c
      let E := cliqueProgram p c
      (∀ meter : TapeMeter, (machine seed C₀ C₁ E meter).Counted
        (Levels.Gen.e (1 / Real.sqrt 2) seed) (↑(3 * seed + 6 : ℕ) : ℝ) C₀ (2 * C₁)) ∧
      ∀ {n k children x a : ℕ} (j b : ℕ)
        (Q : PreparedQueries n k children x a (3 * countingLevel seed j ^ 8)),
        Q.plan.Fits Q.factors b → Q.width ≤ b →
        (Q.plan.countingJoin Q.width Q.factors).network.Valid Q.budget 1 →
        let N := (Q.plan.countingJoin Q.width Q.factors).network
        let I := CountingMachineInput.ofNetwork j Q.budget 1 N
        let input := groupingInputOn (countingLevel seed j) I
        let M := machine seed C₀ C₁ E (preparedTapeMeter Q b degree)
        let out := M.run I (Q.wire b)
        out.value = N.value ∧
          tape.Within (withIO [] (st (wd (encode Q, input) ++ []) [] [] [])) out.bitSteps
            (withIO [true] (st (wd (some out.value : Option ℤ) ++ []) [] [] [])) := by
  obtain ⟨p, c, C₀, C₁, hPoly, hComplete, hCounted⟩ := exists_native_machine
  let seed := piecesSeed p c
  let E := cliqueProgram p c
  obtain ⟨tape, d, hTape⟩ := exists_grouped_tape seed C₀ C₁ E hPoly
  refine ⟨p, c, C₀, C₁, d, tape, hCounted, ?_⟩
  intro n k children x a j b Q hFit hWidth hv
  let K := countingLevel seed j
  let g := 3 * K ^ 8
  let N := (Q.plan.countingJoin Q.width Q.factors).network
  let I := CountingMachineInput.ofNetwork j Q.budget 1 N
  let input := groupingInputOn K I
  let M := machine seed C₀ C₁ E (preparedTapeMeter Q b d)
  obtain ⟨profile, hRun⟩ := hComplete j Q.budget 1 N (Q.wire b) hv (Q.wire_value b)
  obtain ⟨level, hLevel, hWithin⟩ := hTape Q hv I N.value profile hRun
  have hK : K ≤ g := by
    have h := Nat.le_self_pow (by decide : 8 ≠ 0) K
    dsimp [g]
    omega
  have hLength : I.lengths.length = g := List.length_ofFn
  have hRead : boundedCountingLevel seed I.level I.lengths.length = some K := by
    change boundedCountingLevel seed j I.lengths.length = some K
    rw [hLength, boundedCountingLevel_spec, ite_eq_left hK]
  have hEq : level = K := Option.some.inj (hLevel.symm.trans hRead)
  subst level
  have hInput := groupingInputOn_len_le I K (by rwa [hLength])
  have hEncoded := record_le_sequentialFootprint Q hFit hWidth
  have hBase : len (encode Q, input) + size (encode Q) + profile.stateSize + providerSpace (encode Q) g Q.budget + 2 ≤
      Q.sequentialFootprint b + 40 * (I.bits + 1) + 6 * (g + Q.budget) + 48 + profile.stateSize + 2 := by
    rw [len_pair]
    change len input ≤ _ at hInput
    unfold providerSpace
    omega
  have hExecution : M.run I (Q.wire b) = ⟨N.value, profile.operations, profile.stateSize,
      preparedTapeMeter Q b d I (Q.wire b) profile⟩ := by
    exact machine_run_of_execute seed C₀ C₁ E (preparedTapeMeter Q b d) I (Q.wire b) N.value profile hRun
  change (M.run I (Q.wire b)).value = N.value ∧
    tape.Within (withIO [] (st (wd (encode Q, input) ++ []) [] [] [])) (M.run I (Q.wire b)).bitSteps
      (withIO [true] (st (wd (some (M.run I (Q.wire b)).value : Option ℤ) ++ []) [] [] []))
  simp only [hExecution]
  refine ⟨True.intro, ?_⟩
  exact hWithin.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBase _))

end DSPP.Sparse.CountingProvider

#print axioms DSPP.Sparse.CountingProvider.exists_counted_prepared_tape
