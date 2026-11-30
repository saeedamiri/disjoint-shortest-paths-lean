import DSPP.Logarithmic.IndexedRecordTrace
import DSPP.Logarithmic.PreprocessExamples
import DSPP.Logarithmic.RelaxationTrace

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

private def exitWithArcs {k : ℕ} (sources targets : Vector (Fin 2) k) :
    IndexedBinaryInput 2 256 k where
  tails := Vector.replicate 256 0
  heads := Vector.replicate 256 1
  sources := sources
  targets := targets
  numerators := Vector.replicate 256 1
  denominators := Vector.replicate 256 1
  numerator_pos := by simp
  denominator_pos := by simp

#guard (exitWithArcs #v[] #v[]).solve.isSome
#guard (exitWithArcs #v[] #v[]).slots == 257
#guard (exitWithArcs #v[0, 1] #v[1, 1]).solve.isNone
#guard (exitWithArcs #v[0, 1] #v[1, 1]).slots == 279
#guard (exitWithArcs #v[] #v[]).trace.1.isSome
#guard (exitWithArcs #v[] #v[]).trace.2 == 257
#guard (exitWithArcs #v[0, 1] #v[1, 1]).trace.1.isNone
#guard (exitWithArcs #v[0, 1] #v[1, 1]).trace.2 == 279
#guard unreachable.trace.1.isNone
#guard (exitWithArcs #v[] #v[]).recordTrace.1.isSome
#guard (exitWithArcs #v[] #v[]).recordTrace.2 == 257
#guard (exitWithArcs #v[0, 1] #v[1, 1]).recordTrace.1.isNone
#guard unreachable.recordTrace.1.isNone

#guard (relaxArithmetic (some 1) (some 7) (some 9)).1 == some 1
#guard (relaxArithmetic (some 1) (some 7) (some 9)).2.length == 2
#guard (relaxArithmetic (some 1) none (some 9)).2.isEmpty

private def singleton : IndexedBinaryInput 1 0 1 where
  tails := #v[]
  heads := #v[]
  sources := #v[0]
  targets := #v[0]
  numerators := #v[]
  denominators := #v[]
  numerator_pos e := e.elim0
  denominator_pos e := e.elim0

private def singletonTable :=
  let index := IndexedBinaryInput.normalizedIndex 1 1
  let b := prepareBinary singleton.weights singleton.tails.get singleton.heads.get
    singleton.sources.get singleton.targets.get index (List.finRange 0)
  binaryTableInput singleton.weights singleton.tails.get singleton.heads.get singleton.sources.get
    singleton.targets.get index (List.finRange 0) List.mem_finRange b rfl

#guard (singletonTable.rank (DirectedInput.sink (DirectedInput.originalPair (0 : Fin 1)))) == 23

example : (singletonTable.rank (DirectedInput.sink (DirectedInput.originalPair (0 : Fin 1)))).size ≤
    singleton.weights.numeratorBits + singleton.weights.denominatorBits + (45 : ℕ).size :=
  binarySortKey_size _ _ _ _ _ _ _ List.mem_finRange _

private def centerVertex : DirectedInput.Vertex (Fin 1) 1 := DirectedInput.core 0
private def centerDemand : Demand (DirectedInput.Vertex (Fin 1) 1) (DirectedInput.pairCount 1) :=
  (DirectedInput.originalPair 0, centerVertex, centerVertex)

#guard ((entryTrace singletonTable 1 [{centerVertex}] [] {centerVertex} [centerDemand]).1.map
  (fun p => p centerDemand)) == some [centerVertex]

private def centerRow : TableRow (DirectedInput.Vertex (Fin 1) 1) (DirectedInput.pairCount 1) :=
  ⟨{centerVertex}, {centerDemand}, fun _ => [centerVertex]⟩

#guard ((rowRecordTrace {centerVertex} {centerDemand} [centerRow]).1.map
  (fun p => p centerDemand)) == some [centerVertex]
#guard (rowRecordTrace {centerVertex} {centerDemand} [centerRow]).2 == 11

private def singletonSortKeyTrace :=
  let index := IndexedBinaryInput.normalizedIndex 1 1
  let b := prepareBinary singleton.weights singleton.tails.get singleton.heads.get
    singleton.sources.get singleton.targets.get index (List.finRange 0)
  let j := DirectedInput.originalPair (0 : Fin 1)
  sortKeyArithmetic b.data.table (index (DirectedInput.source j))
    (index (DirectedInput.sink j)) (index (DirectedInput.sink j))

#guard singletonSortKeyTrace.1 == 23
#guard singletonSortKeyTrace.2.any (fun op => op.width == 6)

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
