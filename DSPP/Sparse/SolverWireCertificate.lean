import DSPP.Sparse.SolverRationalCertificate
import DSPP.Sparse.SolverWire

namespace DSPP.Logarithmic.Preprocess.IndexedBinaryInput

open Groundwork Sparse

variable {n m k : ℕ} (input : IndexedBinaryInput n m k)

-- REVIEW [P1]: Refine the graph driver's bit-cost execution to this ledger.
-- The strict direct assignment product exceeds its local retained-space allowance in Verify.lean.
/-- Include the scans that validate and decode the explicit graph record in
    the driver's work envelope. -/
def sparseWireWork (M : CountingMachine) (degree : ℕ) : ℕ :=
  input.sparseBitWork M degree + (len input.toGraphWire + 1) ^ 4

theorem sparseWireWork_le (M : CountingMachine) (degree : ℕ) {amount : ℝ}
    (hWork : (input.sparseBitWork M degree : ℝ) ≤ 60000000 * (input.explicitInputBits : ℝ) ^ 8 + amount) :
    (input.sparseWireWork M degree : ℝ) ≤ 60000016 * (len input.toGraphWire : ℝ) ^ 8 + amount := by
  let L := len input.toGraphWire
  have hL : 0 < L := by
    have h := input.explicitInputBits_le_len_toGraphWire
    unfold L
    unfold explicitInputBits at h
    omega
  have hDecode : (L + 1) ^ 4 ≤ 16 * L ^ 8 := by
    calc
      _ ≤ (2 * L) ^ 4 := Nat.pow_le_pow_left (by omega) _
      _ = 16 * L ^ 4 := by rw [Nat.mul_pow]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (by decide))
  have hDecode' : (((L + 1) ^ 4 : ℕ) : ℝ) ≤ 16 * (L : ℝ) ^ 8 := by exact_mod_cast hDecode
  have hSize : (input.explicitInputBits : ℝ) ≤ L := by exact_mod_cast input.explicitInputBits_le_len_toGraphWire
  have hPrepare := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hSize 8) (by norm_num : (0 : ℝ) ≤ 60000000)
  unfold sparseWireWork
  rw [Nat.cast_add]
  change (input.sparseBitWork M degree : ℝ) + (((L + 1) ^ 4 : ℕ) : ℝ) ≤ 60000016 * (L : ℝ) ^ 8 + amount
  linarith only [hWork, hPrepare, hDecode']

end DSPP.Logarithmic.Preprocess.IndexedBinaryInput

namespace DSPP.Sparse

open Groundwork Groundwork.TM
open Logarithmic Preprocess DirectedInput

/-- Fixed native constants define the executable graph driver on first-order
    records. The same choice supplies the certified grouped subroutine. -/
theorem exists_rational_wire_driver :
    ∃ (p c C₀ C₁ degree C : ℕ) (tape : Host.FrIO),
      let M := solverMachine p c C₀ C₁
      PreparedTapeAgrees M degree tape ∧
      ∀ {n m k : ℕ} (input : IndexedBinaryInput n m k),
        let out := input.runSparse M
        IndexedBinaryInput.runSparseWire M input.toGraphWire =
          some (out.1, out.2.map IndexedBinaryInput.witnessWire) ∧
        (out.1 = true ↔ input.graphInput.HasSolution) ∧
        (out.2.isSome = true ↔ input.graphInput.HasSolution) ∧
        (∀ P, out.2 = some P → input.graphInput.graph.IsVertexSolution input.sources.get input.targets.get P.get) ∧
        (input.sparseWireWork M degree : ℝ) ≤
          60000016 * (len input.toGraphWire : ℝ) ^ 8 +
            IndexedBinaryInput.sparseParameterFactor M (2 * C₁) degree C k *
              ((n : ℝ) + 2) ^ (2 * C * manuscriptExponent (pairCount k)) := by
  obtain ⟨p, c, C₀, C₁, degree, C, tape, hTape, hMain⟩ := exists_rational_solver_bit_envelope
  refine ⟨p, c, C₀, C₁, degree, C, tape, hTape, ?_⟩
  intro n m k input
  obtain ⟨hDecision, hRecovery, hSound, hWork⟩ := hMain input
  exact ⟨input.runSparseWire_toGraphWire _, hDecision, hRecovery, hSound, input.sparseWireWork_le _ degree hWork⟩

end DSPP.Sparse
