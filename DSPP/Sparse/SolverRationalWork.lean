import DSPP.Sparse.SolverTotalWork

namespace DSPP.Logarithmic.Preprocess.IndexedBinaryInput

open DirectedInput Sparse

variable {n m k : ℕ} (B : IndexedBinaryInput n m k) (M : CountingMachine)

/-- Native work for the explicit rational entry point. The table traversal uses
    the same prepared role arcs and capped comparisons as decision and recovery. -/
def nativeSparseWork (trial conditioned : ℕ) : ℕ :=
  let index := normalizedIndex n k
  let b := prepareBinary B.weights B.tails.get B.heads.get B.sources.get B.targets.get index (List.finRange m)
  let base := B.sparsePreparationVisits
  if b.data.reachable then
    let input := binaryTableInput B.weights B.tails.get B.heads.get B.sources.get B.targets.get
      index (List.finRange m) List.mem_finRange b rfl
    let comparisons := cappedComparisons b.data.table index source sink
    let K := pairCount k
    let W := Sparse.solverWidth K
    let S := Sparse.solverCrossings K
    base + EncodedTable.structuralSlots (n + (K + K)) K W +
      EncodedTable.nativeTraversalWork M (selectedLevel M K) input index comparisons W S trial conditioned source sink
  else base

private theorem normalizedVerticesNonempty : (Finset.univ : Finset (Vertex (Fin n) k)).Nonempty := by
  let i : Fin (pairCount k) := ⟨0, (by have := two_le_pairCount k; omega)⟩
  exact ⟨source i, Finset.mem_univ _⟩

theorem nativeSparseWork_le (trial conditioned : ℕ)
    (hTrial :
      let index := normalizedIndex n k
      let b := prepareBinary B.weights B.tails.get B.heads.get B.sources.get B.targets.get index (List.finRange m)
      let input := binaryTableInput B.weights B.tails.get B.heads.get B.sources.get B.targets.get
        index (List.finRange m) List.mem_finRange b rfl
      let T := cappedComparisons b.data.table index source sink
      let K := pairCount k
      let W := Sparse.solverWidth K
      let S := Sparse.solverCrossings K
      let level := selectedLevel M K
      ∀ size < input.vertices.length + 1, EncodedTable.PatternChargeBound input T W S trial
        (EncodedTable.operationTrials M level input index W (EncodedTable.stages M level input index T W S size))) :
    let K := pairCount k
    let N := n + (K + K)
    let W := Sparse.solverWidth K
    let S := Sparse.solverCrossings K
    let sweep := EncodedTable.sweepSlots N K W S trial
    B.nativeSparseWork M trial conditioned ≤
      5000 * B.explicitInputBits ^ 4 + EncodedTable.structuralSlots N K W +
        (sweep + (N + 1) * N * (sweep + EncodedTable.replayProbeSlots N K W S trial conditioned)) := by
  let index := normalizedIndex n k
  let b := prepareBinary B.weights B.tails.get B.heads.get B.sources.get B.targets.get index (List.finRange m)
  let input := binaryTableInput B.weights B.tails.get B.heads.get B.sources.get B.targets.get
    index (List.finRange m) List.mem_finRange b rfl
  let T := cappedComparisons b.data.table index source sink
  let K := pairCount k
  let N := n + (K + K)
  let W := Sparse.solverWidth K
  let S := Sparse.solverCrossings K
  have hCard : Fintype.card (Vertex (Fin n) k) = N := (Fintype.card_congr index).trans (Fintype.card_fin N)
  have hTraversal := EncodedTable.nativeTraversalWork_le M (selectedLevel M K) input index T W S
    trial conditioned source sink (normalizedVerticesNonempty (n := n) (k := k)) hTrial
  rw [hCard] at hTraversal
  have hPrep := B.sparsePreparationVisits_le
  unfold nativeSparseWork
  dsimp only
  split
  · exact Nat.add_le_add (Nat.add_le_add_right hPrep _) hTraversal
  · exact hPrep.trans (by omega)

end DSPP.Logarithmic.Preprocess.IndexedBinaryInput
