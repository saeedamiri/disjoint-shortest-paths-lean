import DSPP

open DSPP.Logarithmic DSPP.Logarithmic.Preprocess

private def arithmetic : Prepared 2 32 where
  table := Vector.replicate 2 (Vector.replicate 2 none)
  dag := Vector.replicate 32 (Vector.replicate 2 (Vector.replicate 2 false))
  position := #v[Vector.replicate 32 0, Vector.replicate 32 1]
  reachable := true

private def badBox : CellIndex (Fin 2) 32 := ((fun _ => some 1, fun _ => none), none)
private def field := cellFieldWork 31 32
private def measured := cellTestWithWork (cellQueryWithWork arithmetic (Equiv.refl (Fin 2)) field) field badBox 0

def main : IO UInt32 := do
  let actual := (preparedCellTests arithmetic (Equiv.refl (Fin 2))).test badBox 0
  let rangeFloor := (List.finRange 32).length * field
  IO.println s!"Solver membership {actual}, replay membership {measured.1}"
  IO.println s!"Membership bits {measured.2}, eager index-range floor {rangeFloor}"
  if actual || measured.1 then return 2
  return if measured.2 < rangeFloor then 1 else 0
