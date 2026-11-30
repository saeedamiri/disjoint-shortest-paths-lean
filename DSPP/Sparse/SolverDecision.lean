import DSPP.Sparse.SolverInput

namespace DSPP.Logarithmic.Preprocess

open DirectedInput Sparse

variable {V E : Type*} {n k : ℕ} [Fintype V] [DecidableEq V] [Fintype E]
variable (M : CountingMachine) (B : BinaryWeights E) (src tgt : E → V)
variable (s t : Fin k → V) (index : Vertex V k ≃ Fin n) (arcs : List E) (complete : ∀ e, e ∈ arcs)

/-- Decide a rational input from the positive row trie without replaying a witness. -/
def decideSparseRational : Bool :=
  let b := prepareBinary B src tgt s t index arcs
  if b.data.reachable then
    let input := binaryTableInput B src tgt s t index arcs complete b rfl
    let comparisons := cappedComparisons b.data.table index source sink
    EncodedTable.decideRoot M (selectedLevel M (pairCount k)) input index comparisons
      (Sparse.solverWidth (pairCount k)) (Sparse.solverCrossings (pairCount k)) source sink
  else false

theorem decideSparseRational_correct (hM : M.Exact) :
    decideSparseRational M B src tgt s t index arcs complete = true ↔ (B.input src tgt s t).HasSolution := by
  let b := prepareBinary B src tgt s t index arcs
  let G := binaryModel B src tgt s t index arcs complete b rfl
  let input := binaryTableInput B src tgt s t index arcs complete b rfl
  let T := cappedComparisons b.data.table index source sink
  letI : NeZero (pairCount k) := ⟨by have := two_le_pairCount k; omega⟩
  have hNorm : G.HasSolution ↔ (B.input src tgt s t).HasSolution := by
    unfold G
    rw [binaryModel_eq]
    exact B.integerNormalized_hasSolution_iff src tgt s t
  have hReach : (B.input src tgt s t).HasSolution → b.data.reachable = true := fun h =>
    (prepareBinary_reachable B src tgt s t index arcs complete).mpr
      ((B.integerInput src tgt s t).allReachable_of_hasSolution
        ((B.integerInput src tgt s t).normalize_hasSolution_iff.mp
          ((B.integerNormalized_hasSolution_iff src tgt s t).mpr h)))
  have hRep : Represents G index b.weight := by
    unfold G
    rw [binaryModel_eq]
    exact prepareBinary_represents B src tgt s t index arcs complete
  have hT : T.Correct (capped G) := cappedComparisons_correct hRep
  change (if b.data.reachable then EncodedTable.decideRoot M (selectedLevel M (pairCount k)) input index T
    (Sparse.solverWidth (pairCount k)) (Sparse.solverCrossings (pairCount k)) G.s G.t else false) = true ↔ _
  by_cases hr : b.data.reachable = true
  · rw [if_pos hr]
    exact (EncodedTable.decideRoot_correct M hM _ input index T hT _ _
      (solverWidth_bounds (pairCount k)).1 (solverCrossings_bounds (pairCount k)).1).trans hNorm
  · rw [if_neg hr]
    exact ⟨by simp, fun h => (hr (hReach h)).elim⟩

namespace IndexedBinaryInput

variable {n m k : ℕ} (B : IndexedBinaryInput n m k) (M : CountingMachine)

def decideSparse : Bool :=
  decideSparseRational M B.weights B.tails.get B.heads.get B.sources.get B.targets.get
    (normalizedIndex n k) (List.finRange m) List.mem_finRange

theorem decideSparse_correct (hM : M.Exact) : B.decideSparse M = true ↔ B.graphInput.HasSolution :=
  decideSparseRational_correct M B.weights B.tails.get B.heads.get B.sources.get B.targets.get
    (normalizedIndex n k) (List.finRange m) List.mem_finRange hM

theorem decideSparse_eq_isSome (hM : M.Exact) : B.decideSparse M = (B.solveSparse M).isSome :=
  Bool.eq_iff_iff.mpr ((B.decideSparse_correct M hM).trans (B.solveSparse_correct M hM).symm)

end IndexedBinaryInput
end DSPP.Logarithmic.Preprocess
