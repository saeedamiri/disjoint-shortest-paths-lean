import DSPP.Sparse.EncodedPreparation

namespace DSPP.Sparse

private def oneCrossing : EncodedFactors 2 1 2 1 2 where
  arcs := #v[(0, 1), (1, 0)]
  allowed := #v[#v[true, false]]
  children := #v[
    ⟨#v[true, false], [0], [(0, .fixed 0, .tail 0)]⟩,
    ⟨#v[false, true], [0], [(0, .head 0, .fixed 1)]⟩]
  rows := EncodedRowTrie.ofKeys [EncodedFactors.rowKey (roles := 1) #v[true, false] [(0, 0, 0)],
    EncodedFactors.rowKey (roles := 1) #v[false, true] [(0, 1, 1)]]

private def twoGroups : PreparedQueries 2 1 2 1 2 2 :=
  PreparedQueries.ofFactors oneCrossing #v[0, 1] 1

private def answer (w : CountingQuery.Wire) : Option ℤ := (twoGroups.wire 2 w).1

example : answer (.inl (0, [false])) = some 1 := by decide
example : answer (.inr (.inl (0, [false]))) = some 1 := by decide
example : answer (.inr (.inl (0, [true]))) = some 0 := by decide
example : answer (.inr (.inr (.inl ((0, 1), ([false], [false]))))) = some 1 := by decide
example : answer (.inr (.inr (.inl ((0, 1), ([false], [true]))))) = some 0 := by decide
example : answer (.inr (.inr (.inr ((0, 1), ([false], [false]))))) = some 1 := by decide
example : answer (.inr (.inr (.inr ((0, 1), ([false], [true]))))) = some 0 := by decide
example : answer (.inr (.inr (.inr ((0, 1), ([false], []))))) = none := by decide
example : answer (.inr (.inr (.inl ((0, 0), ([false], [false]))))) = none := by decide
example : answer (.inl (0, [])) = none := by decide
example : answer (.inl (2 ^ 64, [false])) = none := by decide
example : ((twoGroups.fix 0 1).wire 2 (.inr (.inl (0, [false])))).1 = some 0 := by decide
example : ((twoGroups.fix 0 0).wire 2 (.inr (.inl (1, [false])))).1 = some 1 := by decide

private def noSlots : PreparedQueries 0 0 0 0 0 2 :=
  PreparedQueries.ofFactors ⟨#v[], #v[], #v[], .empty, []⟩ #v[] 0

example : (noSlots.wire 2 (.inl (0, []))).1 = some 1 := by decide
example : (noSlots.wire 2 (.inr (.inl (1, [])))).1 = some 1 := by decide
example : (noSlots.wire 2 (.inr (.inr (.inl ((0, 1), ([], [])))))).1 = some 1 := by decide
example : (noSlots.wire 2 (.inr (.inr (.inr ((0, 1), ([], [])))))).1 = some 1 := by decide

private def outOfAlphabet : PreparedQueries 2 1 2 1 2 2 :=
  PreparedQueries.ofFactors oneCrossing #v[0, 1] 2

example : (outOfAlphabet.wire 2 (.inl (0, [false, true]))).1 = some 0 := by decide
example : (outOfAlphabet.wire 2 (.inr (.inl (0, [false, true])))).1 = none := by decide

#print axioms EncodedGroupPlan.value_eq_exactValue
#print axioms EncodedGroupPlan.sum_capacity_le_length
#print axioms EncodedFactors.recoverAssignment_eq
#print axioms EncodedTable.recover_code_sound
#print axioms EncodedTable.prepare_endpointQuery
#print axioms PreparedQueries.wire_value
#print axioms PreparedQueries.wire_work

end DSPP.Sparse
