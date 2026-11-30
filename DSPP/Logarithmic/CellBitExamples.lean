import DSPP.Logarithmic.CellBitStage

namespace DSPP.Logarithmic.Preprocess

open DirectedInput

private def twoCoordinates : Prepared 2 1 where
  table := Vector.replicate 2 (Vector.replicate 2 none)
  dag := Vector.replicate 1 (Vector.replicate 2 (Vector.replicate 2 false))
  position := #v[#v[-1], #v[2]]
  reachable := true

#guard cellQueryWithWork twoCoordinates (Equiv.refl (Fin 2)) 7 (.coordinate 0 0 1) == (true, 45)
#guard cellQueryWithWork twoCoordinates (Equiv.refl (Fin 2)) 7 (.deviation (fun _ => 0) 1 0 none) ==
  (false, 65)
#guard cellQueryWithWork twoCoordinates (Equiv.refl (Fin 2)) 7
  (.deviation (fun _ => 0) 1 0 (some (1, 0))) == (true, 120)

private def generatedCells := cellsWithWork
  (cellQueryWithWork twoCoordinates (Equiv.refl (Fin 2)) 7) 7 (List.finRange 2)

#guard generatedCells.1 == cellsFor (preparedCellTests twoCoordinates (Equiv.refl (Fin 2)))
  (List.finRange 2)
#guard generatedCells.1.length == 3

private def emptyStageInput : IndexedBinaryInput 2 256 0 where
  tails := Vector.replicate 256 0
  heads := Vector.replicate 256 1
  sources := #v[]
  targets := #v[]
  numerators := Vector.replicate 256 1
  denominators := Vector.replicate 256 1
  numerator_pos := by simp
  denominator_pos := by simp

#guard emptyStageInput.cellStage.1.isSome
#guard emptyStageInput.cellStage.2 == emptyStageInput.cellWordWork

end DSPP.Logarithmic.Preprocess
