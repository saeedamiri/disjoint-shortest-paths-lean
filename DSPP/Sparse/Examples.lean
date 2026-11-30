import DSPP.Sparse.InputHierarchy

namespace DSPP.Sparse

private def sample : Comparisons (Fin 3) 2 := fun _ u v => decide (u.val ≤ v.val)

private def excludeLower : BoxDescription (Fin 3) 2 :=
  (fun _ => some none, fun _ => none)

private def excludeUpper : BoxDescription (Fin 3) 2 :=
  (fun _ => none, fun _ => some none)

-- Equal masks can give different signed partitions.
example : sample.boxMask excludeLower = sample.boxMask excludeUpper := by decide

example : sample.codeTest excludeLower (Equiv.refl _) 0 = some (0, false) := by decide

example : sample.codeTest excludeUpper (Equiv.refl _) 0 = some (0, true) := by decide

example : sample.codeTest excludeUpper (Equiv.swap 0 1) 0 = some (1, true) := by decide

example : partitionTest ({0, 1, 2} : Finset (Fin 3)) {{0}, {1, 2}} = true := by decide

example : partitionTest ({0, 1, 2} : Finset (Fin 3)) {{0, 1, 2}} = false := by decide

end DSPP.Sparse
