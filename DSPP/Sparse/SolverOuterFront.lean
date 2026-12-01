import DSPP.Sparse.SolverOuterPrep
import DSPP.Sparse.SolverOuterSetup

namespace DSPP.Logarithmic.Preprocess.IndexedBinaryInput

open DirectedInput Sparse

variable {n m k : ℕ} (B : IndexedBinaryInput n m k)

local notation "N₀" => preparedDimension n k
local notation "K₀" => pairCount k

/-- The sparse front end retains the labels for extraction, the sorted
vertices and lookup tables on the ready branch, and the parameter setup
used by both decision and replay. -/
structure SparseOuterFront where
  data : BinaryPrepared (Fin m) N₀ k
  agrees : data = B.preparedForInput
  ready : Option (B.SparsePrepared data agrees × (Option ℕ × ℕ × ℕ))

def sparseOuterFrontWithWork (M : CountingMachine) : PreparedBitRun (B.SparseOuterFront) :=
  let data := B.preparedBitData
  have h : data.1 = B.preparedForInput := B.preparedBitData_result
  if data.1.data.reachable then
    let cache := B.sparseCachesWithWork data.1 h
    let setup := solverSetupWithWork M K₀
    (⟨data.1, h, some (cache.1, setup.1)⟩, data.2 + cache.2 + setup.2 + 16 * B.preparedAccess)
  else (⟨data.1, h, none⟩, data.2 + 16 * B.preparedAccess)

theorem sparseOuterFrontWithWork_result (M : CountingMachine) :
    (B.sparseOuterFrontWithWork M).1 =
      ⟨B.preparedForInput, rfl,
        if B.preparedForInput.data.reachable then
          some (((B.preparedTableForInput B.preparedForInput rfl).cacheTests (normalizedIndex n k),
            cacheComparisons (cappedComparisons B.preparedForInput.data.table (normalizedIndex n k) source sink)
              (normalizedIndex n k)),
            (selectedLevel M K₀, Sparse.solverWidth K₀, solverCrossings K₀))
        else none⟩ := by
  unfold sparseOuterFrontWithWork
  dsimp only
  simp only [B.preparedBitData_result, sparseCachesWithWork_result, solverSetupWithWork_result]
  split <;> rfl

theorem sparseOuterFrontWithWork_le (M : CountingMachine) :
    (B.sparseOuterFrontWithWork M).2 ≤ 30000 * B.preparedSizeBound ^ 8 + (solverSetupWithWork M K₀).2 := by
  let x := B.preparedSizeBound
  have hP := B.preparedBitData_polynomial
  change B.preparedBitData.2 ≤ 12000 * x ^ 8 at hP
  have hC := B.sparseCachesWithWork_le
  have h2 : x ^ 2 ≤ x ^ 8 := Nat.pow_le_pow_right B.preparationDimensions_le.1 (by decide)
  unfold sparseOuterFrontWithWork
  dsimp only
  split
  · have hCache : (B.sparseCachesWithWork B.preparedBitData.1 B.preparedBitData_result).2 ≤ 17000 * x ^ 8 := by
      simpa only [B.preparedBitData_result] using hC
    change B.preparedBitData.2 + _ + (solverSetupWithWork M K₀).2 + 16 * (32 * x ^ 2) ≤
      30000 * x ^ 8 + (solverSetupWithWork M K₀).2
    omega
  · change B.preparedBitData.2 + 16 * (32 * x ^ 2) ≤ 30000 * x ^ 8 + (solverSetupWithWork M K₀).2
    omega

end DSPP.Logarithmic.Preprocess.IndexedBinaryInput
