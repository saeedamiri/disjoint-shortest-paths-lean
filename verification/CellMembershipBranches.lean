import DSPP

open DSPP.Logarithmic DSPP.Logarithmic.Preprocess DSPP.Logarithmic.DirectedInput

private def tests : CellTests (Fin 2) 32 where
  coordinateLE _ u v := decide (u ≤ v)
  deviationLE c v j r := r.isSome || decide (v = c j)

private def field := cellFieldWork 31 32
private def queryCost : Nat := 1000000
private def work (q : CellQuery (Fin 2) 32) := (q.answer tests, queryCost)
private def box : BoxIndex (Fin 2) 32 := (fun _ => none, fun _ => none)
private def rejectingBox : CellIndex (Fin 2) 32 :=
  ((fun _ => some 1, fun _ => some 0), none)

private def clipped (lo hi : Option (CutIndex (Fin 2) 32)) : CellIndex (Fin 2) 32 :=
  (box, some (fun _ => 0, (lo, hi), none, Equiv.refl _, 0, 64))

private def check (d : CellIndex (Fin 2) 32) (want : Bool) (queries : Nat) : Bool :=
  let actual := tests.test d 0
  let replay := cellTestWithWork work field d 0
  actual == want && replay.1 == want && replay.2 / queryCost == queries &&
    replay.2 % queryCost ≥ 6 * 32 * field

-- Lower threshold rejection skips both the upper threshold and the remaining coordinates.
#guard check rejectingBox false 1
#guard check (box, none) true 0

-- Accepting the lower radius rejects the band before reaching the upper radius or code.
#guard check (clipped (some none) (some none)) false 32

-- A zero radius rejects vertex 1 immediately. A finite radius accepts every coordinate.
private def radiusProbe (hi : CutIndex (Fin 2) 32) (want : Bool) (queries : Nat) : Bool :=
  let d := clipped (some none) (some hi)
  let replay := cellTestWithWork work field d 1
  tests.test d 1 == want && replay.1 == want && replay.2 / queryCost == queries &&
    replay.2 % queryCost ≥ 6 * 32 * field

#guard radiusProbe none false 2
#guard radiusProbe (some (1, 0)) true 35
#guard tests.firstOutside (fun _ => 0) none (Equiv.swap 0 1) 0 == none

private def selective := { tests with deviationLE := fun _ _ j _ => j != 1 }

#guard selective.firstOutside (fun _ => 0) none (Equiv.refl _) 1 == some 1
#guard selective.firstOutside (fun _ => 0) none (Equiv.swap 0 1) 1 == some 0

private def unreachable : Distances 2 := Vector.replicate 2 (Vector.replicate 2 none)
private def reachable : Distances 2 := Vector.replicate 2 (Vector.replicate 2 (some 0))
private def reachProbe (table : Distances 2) :=
  preparedReachability (k := 32) field table (fun _ => 0) (fun _ => 1)

#guard !(reachProbe unreachable).1 && (reachProbe unreachable).2 ≥ 6 * 32 * field
#guard (reachProbe reachable).1 && (reachProbe reachable).2 > (reachProbe unreachable).2

private def clash : IndexedBinaryInput 1 0 32 where
  tails := #v[]
  heads := #v[]
  sources := Vector.replicate 32 0
  targets := Vector.replicate 32 0
  numerators := #v[]
  denominators := #v[]
  numerator_pos e := e.elim0
  denominator_pos e := e.elim0

#guard clash.preparedConflict.1 && clash.preparedConflict.2 ≥ 6 * 32 * clash.preparedAccess

private def line : IndexedBinaryInput 2 1 1 where
  tails := #v[0]
  heads := #v[1]
  sources := #v[0]
  targets := #v[1]
  numerators := #v[1]
  denominators := #v[1]
  numerator_pos e := by fin_cases e; decide
  denominator_pos e := by fin_cases e; decide

private def input := line.preparedTableForInput line.preparedForInput rfl
private def pair := originalPair (0 : Fin 1)
private def leaf := input.leafTrace Finset.univ [(pair, source pair, sink pair)]

#guard leaf.1.isNone && leaf.2 == 1
