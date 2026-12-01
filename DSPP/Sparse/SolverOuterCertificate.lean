import DSPP.Sparse.SolverOuterPower
import DSPP.Sparse.SolverOuterDriver
import DSPP.Sparse.SolverPreparedTape
import DSPP.Sparse.SolverWireCertificate

namespace DSPP.Logarithmic.Preprocess.IndexedBinaryInput

open DirectedInput Sparse Groundwork

variable {n m k : ℕ} (B : IndexedBinaryInput n m k)

local notation "N₀" => preparedDimension n k
local notation "K₀" => pairCount k
local notation "ι₀" => normalizedIndex n k

/-- The ready stage connected to the priced joins. The field allowance
depends on the normalized dimensions and parameter setup. The sparse
execution uses binary addresses and payloads at their actual widths. -/
def measuredSparseReady (M : CountingMachine) (degree : ℕ) : B.SparseReadyRun :=
  fun _ _ prepared setup =>
    let (level, width, cap) := setup
    let field := EncodedTable.outerFieldWork N₀ K₀ width cap
    EncodedTable.measuredReadyStage field M degree level prepared.1 ι₀ prepared.2 width cap source sink

theorem measuredSparseReady_agrees (M : CountingMachine) (degree : ℕ) :
    B.SparseReadyAgrees M (B.measuredSparseReady M degree) := by
  intro p hp prepared setup
  obtain ⟨level, width, cap⟩ := setup
  exact EncodedTable.measuredReadyStage_result _ M degree level prepared.1 ι₀ prepared.2 width cap source sink

def measuredSparseWire (M : CountingMachine) (degree : ℕ) (wire : GraphWire) :
    PreparedBitRun (Option ResultWire) :=
  runSparseWireWithOuterWork M (fun input => input.measuredSparseReady M degree) wire

theorem measuredSparseWire_result (M : CountingMachine) (degree : ℕ) (wire : GraphWire) :
    (measuredSparseWire M degree wire).1 = runSparseWire M wire := by
  exact runSparseWireWithOuterWork_result M _ (fun input => input.measuredSparseReady_agrees M degree) wire

theorem measuredReadyExponent_le_indexed (M : CountingMachine) (R : ℝ)
    (k C₀ C₁ degree preparation : ℕ) :
    EncodedTable.measuredReadyExponent M R k C₀ C₁ degree preparation ≤
      indexedBitExponent M R k C₀ C₁ degree preparation := by
  have h0 : 3 ≤ structuralExponent k (Sparse.solverWidth k) := by unfold structuralExponent; omega
  have h : (3 : ℝ) ≤ structuralExponent k (Sparse.solverWidth k) := by exact_mod_cast h0
  unfold EncodedTable.measuredReadyExponent indexedBitExponent
  rw [← structural_add_localBitExponent]
  push_cast
  linarith

def measuredSparseParameter (M : CountingMachine) (C₁ degree C k : ℕ) : ℕ :=
  let K := pairCount k
  (solverSetupWithWork M K).2 +
    EncodedTable.measuredReadyCoefficient K (Sparse.solverWidth K) (solverCrossings K) *
      (EncodedTable.localBitCoefficient M K C₁ degree + 2) * (K + 1) ^ (C * K ^ 2)

set_option maxHeartbeats 800000 in
theorem measuredSparseWire_le_manuscript (M : CountingMachine) (e : ℕ → ℝ) (R : ℝ)
    (C₀ C₁ degree preparation C : ℕ) (hM : M.Counted e R C₀ C₁) (hR : 0 ≤ R)
    (hPreparation : max 28 (4 * C₁) ≤ preparation)
    (hC : indexedExponentFactor M R C₀ C₁ degree preparation ≤ C) :
    ((measuredSparseWire M degree B.toGraphWire).2 : ℝ) ≤
      (33000 * 32 ^ 8 + 9000 : ℕ) * (len B.toGraphWire : ℝ) ^ 8 +
        measuredSparseParameter M C₁ degree C k * ((n : ℝ) + 2) ^ (2 * C * manuscriptExponent K₀) := by
  let K := K₀
  let N := N₀
  let W := Sparse.solverWidth K
  let S := solverCrossings K
  let J := EncodedTable.roundedBitBudget M R N K C₀ C₁ degree preparation
  let budget := EncodedTable.measuredReadyBudget (EncodedTable.outerFieldWork N K W S) N K W S J
  let E := EncodedTable.measuredReadyExponent M R K C₀ C₁ degree preparation
  let A := EncodedTable.measuredReadyCoefficient K W S * (EncodedTable.localBitCoefficient M K C₁ degree + 2)
  let V := (K + 1) ^ (C * K ^ 2)
  let P := ((n : ℝ) + 2) ^ (2 * C * manuscriptExponent K)
  have hK : 2 ≤ K := two_le_pairCount k
  let : NeZero K := ⟨by omega⟩
  have hN : 0 < N := by unfold N preparedDimension; omega
  have hReady p hp prepared :
      (B.measuredSparseReady M degree p hp prepared (selectedLevel M K, W, S)).2 ≤ budget := by
    exact EncodedTable.measuredReadyStage_le (EncodedTable.outerFieldWork N K W S) M degree
      prepared.1 ι₀ prepared.2 e R C₀ C₁ preparation hM hM.exact hR hPreparation hN
  have hWork := B.runSparseWireWithOuterWork_le M hM.exact
    (fun input => input.measuredSparseReady M degree) (B.measuredSparseReady_agrees M degree) budget hReady
  have hMeasure : ((measuredSparseWire M degree B.toGraphWire).2 : ℝ) ≤
      (33000 * 32 ^ 8 + 9000 : ℕ) * (len B.toGraphWire : ℝ) ^ 8 + (solverSetupWithWork M K).2 + budget := by
    exact_mod_cast hWork
  have hB : (budget : ℝ) ≤ (A : ℝ) * ((N : ℝ) + 2) ^ E :=
    EncodedTable.measuredReadyBudget_real M R N K C₀ C₁ degree preparation
  have hE : 0 ≤ E := by
    unfold E EncodedTable.measuredReadyExponent
    exact add_nonneg (by positivity) (localBitExponent_nonnegative M R K C₀ C₁ degree preparation)
  have hS : 0 ≤ sparseExponent K := (Nat.cast_nonneg K : 0 ≤ (K : ℝ)).trans (linear_le_sparseExponent K)
  have hr : E ≤ (C : ℝ) * sparseExponent K :=
    (measuredReadyExponent_le_indexed M R K C₀ C₁ degree preparation).trans <|
      (indexedBitExponent_le M hM.positiveSeed R hR K C₀ C₁ degree preparation).trans
        (mul_le_mul_of_nonneg_right hC hS)
  have hpairs : pairCount K = K := by rw [pairCount_eq_max, max_eq_right hK]
  have hOrig := originalVertexPower_le n K C hK hE (by simpa only [hpairs] using hr)
  rw [hpairs] at hOrig
  have hPow : ((N : ℝ) + 2) ^ E ≤ (V : ℝ) * P := by
    simpa only [N, preparedDimension, V, P, Nat.cast_add, Nat.cast_ofNat] using hOrig
  have hBudget := hB.trans (mul_le_mul_of_nonneg_left hPow (Nat.cast_nonneg A))
  have hMan : 0 ≤ manuscriptExponent K := by
    have h := sparseExponent_le_manuscript K
    linarith
  have hBase : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hP : 1 ≤ P := Real.one_le_rpow hBase (by positivity)
  have hSetup : ((solverSetupWithWork M K).2 : ℝ) ≤ (solverSetupWithWork M K).2 * P := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hP
      (Nat.cast_nonneg (solverSetupWithWork M K).2 : 0 ≤ ((solverSetupWithWork M K).2 : ℝ))
  refine hMeasure.trans ?_
  let front := (33000 * 32 ^ 8 + 9000 : ℕ) * (len B.toGraphWire : ℝ) ^ 8
  apply (add_le_add (add_le_add (le_refl front) hSetup) hBudget).trans_eq
  change front + (solverSetupWithWork M K).2 * P + (A : ℝ) * ((V : ℝ) * P) =
    front + (((solverSetupWithWork M K).2 + A * V : ℕ) : ℝ) * P
  push_cast
  ring

end DSPP.Logarithmic.Preprocess.IndexedBinaryInput

namespace DSPP.Sparse

open Groundwork Groundwork.TM Logarithmic Preprocess DirectedInput

/-- The work projection of the measured graph driver bounds the same run
whose result projection decides the original problem and returns a witness.
The uniform grouped tape implements the priced count calls. -/
theorem exists_measured_rational_wire_driver :
    ∃ (p c C₀ C₁ degree C : ℕ) (tape : Host.FrIO),
      let M := solverMachine p c C₀ C₁
      PreparedTapeAgrees M degree tape ∧
      EncodedTable.JoinCallsRealized M degree tape ∧
      ∀ {n m k : ℕ} (B : IndexedBinaryInput n m k),
        let out := IndexedBinaryInput.measuredSparseWire M degree B.toGraphWire
        let native := B.runSparse M
        out.1 = some (native.1, native.2.map IndexedBinaryInput.witnessWire) ∧
        (native.1 = true ↔ B.graphInput.HasSolution) ∧
        (native.2.isSome = true ↔ B.graphInput.HasSolution) ∧
        (∀ P, native.2 = some P → B.graphInput.graph.IsVertexSolution B.sources.get B.targets.get P.get) ∧
        (out.2 : ℝ) ≤ (33000 * 32 ^ 8 + 9000 : ℕ) * (len B.toGraphWire : ℝ) ^ 8 +
          IndexedBinaryInput.measuredSparseParameter M (2 * C₁) degree C k *
            ((n : ℝ) + 2) ^ (2 * C * manuscriptExponent (pairCount k)) := by
  obtain ⟨p, c, C₀, C₁, degree, tape, hCounted, hCorrect, hTape⟩ := exists_concrete_rational_solver
  let M := solverMachine p c C₀ C₁
  let R := (↑(3 * CountingAdapter.piecesSeed p c + 6 : ℕ) : ℝ)
  let preparation := max 28 (4 * (2 * C₁))
  let C := ⌈IndexedBinaryInput.indexedExponentFactor M R C₀ (2 * C₁) degree preparation⌉₊
  have hC : IndexedBinaryInput.indexedExponentFactor M R C₀ (2 * C₁) degree preparation ≤ C := Nat.le_ceil _
  refine ⟨p, c, C₀, C₁, degree, C, tape, hTape,
    EncodedTable.joinCallsRealized_of_tape M degree tape hTape, ?_⟩
  intro n m k B
  refine ⟨(IndexedBinaryInput.measuredSparseWire_result M degree _).trans (B.runSparseWire_toGraphWire M), ?_⟩
  obtain ⟨hDecision, hRecovery, hSound⟩ := hCorrect B
  refine ⟨?_, ?_, ?_, B.measuredSparseWire_le_manuscript M _ R C₀ (2 * C₁) degree preparation C
    hCounted (by positivity) le_rfl hC⟩
  · rw [B.runSparse_result]
    exact hDecision
  · rw [B.runSparse_result]
    exact hRecovery
  · rw [B.runSparse_result]
    exact hSound

end DSPP.Sparse
