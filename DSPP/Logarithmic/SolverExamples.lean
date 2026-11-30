import DSPP.Logarithmic.IndexedSolver
import DSPP.Logarithmic.PreprocessExamples

namespace DSPP.Logarithmic.Preprocess

private def empty : IndexedBinaryInput 0 0 0 where
  tails := #v[]
  heads := #v[]
  sources := #v[]
  targets := #v[]
  numerators := #v[]
  denominators := #v[]
  numerator_pos e := e.elim0
  denominator_pos e := e.elim0

private def unreachable : IndexedBinaryInput 2 0 1 where
  tails := #v[]
  heads := #v[]
  sources := #v[0]
  targets := #v[1]
  numerators := #v[]
  denominators := #v[]
  numerator_pos e := e.elim0
  denominator_pos e := e.elim0

private def conflicting : IndexedBinaryInput 2 0 2 where
  tails := #v[]
  heads := #v[]
  sources := #v[0, 1]
  targets := #v[1, 1]
  numerators := #v[]
  denominators := #v[]
  numerator_pos e := e.elim0
  denominator_pos e := e.elim0

#guard empty.solve.isSome
#guard unreachable.solve.isNone
#guard conflicting.solve.isNone

private def lineTests : CellTests (Fin 2) 1 where
  coordinateLE _ u v := decide (u ≤ v)
  deviationLE c v i r :=
    let dev (a : Fin 2) := if a = c i then 0 else (1 : ℕ)
    decide (dev v ≤ r.elim 0 fun (a, _) => dev a)

#guard (cellsFor lineTests (List.finRange 2)).length == 3

#guard (Sweep.solve (p := 1) (V := Nat) (fun _ u v => decide (v = u + 1))
  (fun _ => 0) (fun _ => 2) [0, 1, 2]).isSome

#guard (Sweep.solve (p := 2) (V := Nat) (fun _ u v => decide (v = u + 1))
  (fun i => if i = 0 then 0 else 1) (fun i => if i = 0 then 2 else 3)
  [0, 1, 2, 3]).isNone

#guard (Sweep.solve (p := 2) (V := Nat) (fun _ u v => decide (v = u + 1))
  (fun i => if i = 0 then 0 else 2) (fun i => if i = 0 then 1 else 2)
  [0, 1, 2]).isSome


end DSPP.Logarithmic.Preprocess
