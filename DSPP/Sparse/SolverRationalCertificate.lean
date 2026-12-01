import DSPP.Sparse.SolverRationalBit
import DSPP.Sparse.SolverConcrete

namespace DSPP.Sparse

open Groundwork Groundwork.TM CountingAdapter
open Logarithmic DirectedInput Preprocess

/-- Fixed native counting parameters and a finite tape for the prepared
    queries, together with the rational driver's result and work envelope. -/
theorem exists_rational_solver_bit_envelope :
    ∃ (p c C₀ C₁ degree C : ℕ) (tape : Host.FrIO),
      let M := solverMachine p c C₀ C₁
      PreparedTapeAgrees M degree tape ∧
      ∀ {n m k : ℕ} (input : IndexedBinaryInput n m k),
        let out := input.runSparse M
        (out.1 = true ↔ input.graphInput.HasSolution) ∧
        (out.2.isSome = true ↔ input.graphInput.HasSolution) ∧
        (∀ P, out.2 = some P → input.graphInput.graph.IsVertexSolution input.sources.get input.targets.get P.get) ∧
        (input.sparseBitWork M degree : ℝ) ≤
          60000000 * (input.explicitInputBits : ℝ) ^ 8 +
            IndexedBinaryInput.sparseParameterFactor M (2 * C₁) degree C k *
              ((n : ℝ) + 2) ^ (2 * C * manuscriptExponent (pairCount k)) := by
  obtain ⟨p, c, C₀, C₁, degree, tape, hCounted, hCorrect, hTape⟩ := exists_concrete_rational_solver
  let M := solverMachine p c C₀ C₁
  let R := (↑(3 * piecesSeed p c + 6 : ℕ) : ℝ)
  let preparation := max 28 (4 * (2 * C₁))
  let C := ⌈IndexedBinaryInput.indexedExponentFactor M R C₀ (2 * C₁) degree preparation⌉₊
  have hC : IndexedBinaryInput.indexedExponentFactor M R C₀ (2 * C₁) degree preparation ≤ C :=
    Nat.le_ceil _
  refine ⟨p, c, C₀, C₁, degree, C, tape, hTape, ?_⟩
  intro n m k input
  obtain ⟨hDecision, hRecovery, hSound⟩ := hCorrect input
  dsimp only
  rw [input.runSparse_result M]
  exact ⟨hDecision, hRecovery, hSound, input.sparseBitWork_le_manuscript M _ R C₀ (2 * C₁) degree preparation C hCounted
    (by positivity) le_rfl hC⟩

end DSPP.Sparse
