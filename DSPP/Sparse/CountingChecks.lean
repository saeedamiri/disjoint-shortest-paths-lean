import DSPP.Sparse.CountingBounds
import DSPP.Sparse.CountingJoin
import DSPP.Sparse.CountingLevels

namespace DSPP.Sparse

#print axioms CountingNetwork.answer_factor
#print axioms CountingNetwork.wireAnswer_encode
#print axioms CountingJoin.network_valid
#print axioms CountingJoin.value_pos_iff
#print axioms select_countingLevel_spec
#print axioms selectedCountingLevel_window
#print axioms countingSlack_absorbed
#print axioms harmonic_ratio_le

private def beforeFirst : ℕ → ℕ → Option ℕ := fun j c =>
  if j + 2 ≤ c then some (j + 2) else none

example : selectCountingLevel beforeFirst 4 = none := by decide
example : selectCountingLevel beforeFirst (2 ^ 32) = some 0 := by decide
example : boundedCountingLevel 1 1 15 = none := by decide
example : boundedCountingLevel 1 1 16 = some 16 := by decide

private def sharedEmpty : CountingJoin 2 where
  length _ := 0
  legal _ _ := true
  accept _ _ := true
  capacity _ _ := 0
  label _ _ _ := []

example : sharedEmpty.network.answer (.factor 0 1 [] []) = some 1 := by decide
example : sharedEmpty.network.answer (.factor 0 1 [] [true]) = none := by decide
example : sharedEmpty.network.wireAnswer (.inl (0, [])) = some 1 := by decide
example : sharedEmpty.network.wireAnswer (.inr (.inl (1, []))) = some 1 := by decide
example : sharedEmpty.network.wireAnswer (.inr (.inr (.inl ((0, 1), ([], []))))) = some 1 := by decide
example : sharedEmpty.network.wireAnswer (.inr (.inr (.inl ((0, 0), ([], []))))) = none := by decide
example : sharedEmpty.network.wireAnswer (.inr (.inr (.inr ((0, 1), ([], []))))) = some 1 := by decide
example : sharedEmpty.network.wireAnswer (.inr (.inr (.inr ((0, 2), ([], []))))) = none := by decide
example : sharedEmpty.network.wireAnswer (.inl (2, [])) = none := by decide

end DSPP.Sparse
