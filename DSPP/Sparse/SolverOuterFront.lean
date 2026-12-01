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

private def readyFrontWithWork (M : CountingMachine) (data : BinaryPrepared (Fin m) N₀ k)
    (h : data = B.preparedForInput) : PreparedBitRun (B.SparseOuterFront) :=
  if data.data.reachable then
    let cache := B.sparseCachesWithWork data h
    let setup := solverSetupWithWork M K₀
    (⟨data, h, some (cache.1, setup.1)⟩, cache.2 + setup.2)
  else (⟨data, h, none⟩, 0)

private theorem readyFrontWithWork_result (M : CountingMachine) (data : BinaryPrepared (Fin m) N₀ k)
    (h : data = B.preparedForInput) :
    (B.readyFrontWithWork M data h).1 =
      ⟨B.preparedForInput, rfl,
        if B.preparedForInput.data.reachable then
          some (((B.preparedTableForInput B.preparedForInput rfl).cacheTests (normalizedIndex n k),
            cacheComparisons (cappedComparisons B.preparedForInput.data.table (normalizedIndex n k) source sink)
              (normalizedIndex n k)),
            (selectedLevel M K₀, Sparse.solverWidth K₀, solverCrossings K₀))
        else none⟩ := by
  subst data
  cases he : B.preparedForInput.data.reachable <;>
    simp [readyFrontWithWork, he, B.sparseCachesWithWork_result, solverSetupWithWork_result]

def sparseOuterFrontWithWork (M : CountingMachine) : PreparedBitRun (B.SparseOuterFront) :=
  let data := B.preparedBitData
  let front := B.readyFrontWithWork M data.1 B.preparedBitData_result
  (front.1, data.2 + front.2 + 16 * B.preparedAccess)

theorem sparseOuterFrontWithWork_result (M : CountingMachine) :
    (B.sparseOuterFrontWithWork M).1 =
      ⟨B.preparedForInput, rfl,
        if B.preparedForInput.data.reachable then
          some (((B.preparedTableForInput B.preparedForInput rfl).cacheTests (normalizedIndex n k),
            cacheComparisons (cappedComparisons B.preparedForInput.data.table (normalizedIndex n k) source sink)
              (normalizedIndex n k)),
            (selectedLevel M K₀, Sparse.solverWidth K₀, solverCrossings K₀))
        else none⟩ :=
  readyFrontWithWork_result B M _ _

private theorem readyFrontWithWork_le (M : CountingMachine) (data : BinaryPrepared (Fin m) N₀ k)
    (h : data = B.preparedForInput) :
    (B.readyFrontWithWork M data h).2 ≤ 17000 * B.preparedSizeBound ^ 8 + (solverSetupWithWork M K₀).2 := by
  subst data
  unfold readyFrontWithWork
  split
  · exact Nat.add_le_add_right B.sparseCachesWithWork_le _
  · exact Nat.zero_le _

theorem sparseOuterFrontWithWork_le (M : CountingMachine) :
    (B.sparseOuterFrontWithWork M).2 ≤ 30000 * B.preparedSizeBound ^ 8 + (solverSetupWithWork M K₀).2 := by
  let x := B.preparedSizeBound
  have hP := B.preparedBitData_polynomial
  change B.preparedBitData.2 ≤ 12000 * x ^ 8 at hP
  have hC := B.readyFrontWithWork_le M B.preparedBitData.1 B.preparedBitData_result
  change _ ≤ 17000 * x ^ 8 + (solverSetupWithWork M K₀).2 at hC
  have h2 : x ^ 2 ≤ x ^ 8 := Nat.pow_le_pow_right B.preparationDimensions_le.1 (by decide)
  change B.preparedBitData.2 + (B.readyFrontWithWork M B.preparedBitData.1 B.preparedBitData_result).2 +
    16 * (32 * x ^ 2) ≤ 30000 * x ^ 8 + (solverSetupWithWork M K₀).2
  omega

end DSPP.Logarithmic.Preprocess.IndexedBinaryInput
