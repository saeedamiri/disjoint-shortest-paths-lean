import DSPP

open DSPP DSPP.Logarithmic DSPP.Logarithmic.Preprocess DSPP.Logarithmic.DirectedInput

#print axioms DSPP.thm_main
#print axioms ExactReal.realDSPP
#print axioms IndexedBinaryInput.indexedBinaryDSPP
#print axioms IndexedBinaryInput.indexedBitReplay_result
#print axioms IndexedBinaryInput.indexedBitReplay_addressWidth
#print axioms IndexedBinaryInput.preparedArenaWidth
#print axioms IndexedBinaryInput.preparedBitFront_result
#print axioms IndexedBinaryInput.preparedBitData_polynomial
#print axioms IndexedBinaryInput.preparedOrder_result
#print axioms IndexedBinaryInput.cellStage_polynomial
#print axioms tableWithBitWork_result
#print axioms tableWithBitWork_work
#print axioms cellsWithWork_work
#print axioms recoverWithWork_result

private def early {m k : Nat} (s t : Vector (Fin 3) k) : IndexedBinaryInput 3 m k where
  tails := Vector.replicate m 0
  heads := Vector.replicate m 2
  sources := s
  targets := t
  numerators := Vector.replicate m 23
  denominators := Vector.replicate m 37
  numerator_pos := by simp
  denominator_pos := by simp

private def nothing (m : Nat) := early (m := m) #v[] #v[]
private def clash (m : Nat) := early (m := m) #v[0, 1] #v[1, 2]

#guard (nothing 256).solve.isSome && (nothing 256).indexedBitReplay.1.isSome
#guard (clash 256).solve.isNone && (clash 256).indexedBitReplay.1.isNone
#guard (nothing 256).slots - (nothing 0).slots == 256
#guard (clash 256).slots - (clash 0).slots == 256
#guard (nothing 256).preparedBitFront.2 / (nothing 256).preparedAccess -
  (nothing 0).preparedBitFront.2 / (nothing 0).preparedAccess == 4 * 256
#guard (clash 256).preparedBitFront.2 ≥ (clash 0).preparedBitFront.2 +
  4 * 256 * (clash 256).preparedAccess
#eval ((nothing 256).slots, (clash 256).slots)

private def route (t : Fin 3) : IndexedBinaryInput 3 5 1 where
  tails := #v[0, 0, 0, 1, 0]
  heads := #v[1, 1, 1, 2, 2]
  sources := #v[0]
  targets := #v[t]
  numerators := #v[5, 7, 14, 1, 3]
  denominators := #v[2, 4, 8, 3, 1]
  numerator_pos i := by fin_cases i <;> decide
  denominator_pos i := by fin_cases i <;> decide

private def index := IndexedBinaryInput.normalizedIndex 3 1
private def prepared := (route 2).preparedBitData.1
private def j := originalPair (0 : Fin 1)

#guard getDistance prepared.data.table (index (source j)) (index (sink j)) == some 402
#guard prepared.data.inD j (index (core 0)) (index (core 1))
#guard !prepared.data.inD j (index (core 0)) (index (core 2))
#guard ArcScan.lookup index prepared.labels (core 0) (core 1) == some (baseArc 1)

private def dagProbe := dagArithmetic prepared.weight prepared.data.table
  (index (source j)) (index (sink j)) (index (core 0)) (index (core 1))
private def keyProbe := sortKeyArithmetic prepared.data.table
  (index (source j)) (index (sink j)) (index (sink j))

#guard dagProbe.1 && (dagProbe.2.map ArithmeticStep.bitWork == [10, 10, 10])
#guard keyProbe.1 == 5633
#guard keyProbe.2.map ArithmeticStep.bitWork == [10, 10, 11, 196, 14]

private def knownPath (i : Fin (pairCount 1)) : List (Vertex (Fin 3) 1) :=
  if i = j then [source i, core 0, core 1, core 2, sink i] else [source i, sink i]

private def recovered := recoverWithWork (route 2).cellWordWork index prepared.labels knownPath

#guard recovered.1.get 0 == [(1, 1), (3, 2)]
#guard recovered.2 > 4 * (route 2).cellWordWork
#guard ((early (m := 7) #v[2] #v[0]).indexedBitReplay).1.isNone

example (I : IndexedBinaryInput 3 5 1) :
    (I.indexedBitReplay.1.isSome = true ↔ I.graphInput.HasSolution) ∧
    (∀ P, I.indexedBitReplay.1 = some P →
      I.graphInput.graph.IsVertexSolution I.sources.get I.targets.get P.get) :=
  ⟨I.indexedBinaryDSPP.2.1, I.indexedBinaryDSPP.2.2.1⟩

private def dummy : IndexedBinaryInput 0 0 0 where
  tails := #v[]
  heads := #v[]
  sources := #v[]
  targets := #v[]
  numerators := #v[]
  denominators := #v[]
  numerator_pos e := e.elim0
  denominator_pos e := e.elim0

private abbrev DV := Vertex (Fin 0) 0
private def dummyTable := dummy.preparedTableForInput dummy.preparedForInput rfl
private def j₀ : Fin (pairCount 0) := ⟨0, by decide⟩
private def ss (i : Fin (pairCount 0)) : DV := source i
private def tt (i : Fin (pairCount 0)) : DV := sink i
private def left : Finset DV := {ss j₀}
private def right : Finset DV := {tt j₀}
private def both : Finset DV := {ss j₀, tt j₀}
private def forward : Demand DV (pairCount 0) := (j₀, ss j₀, tt j₀)
private def backward : Demand DV (pairCount 0) := (j₀, tt j₀, ss j₀)
private def dummyRows : List (TableRow DV (pairCount 0)) :=
  [⟨left, {(j₀, ss j₀, ss j₀)}, fun _ => [ss j₀]⟩,
   ⟨right, {(j₀, tt j₀, tt j₀)}, fun _ => [tt j₀]⟩]

private def splitProbe := countedRecordSplits dummyTable 1 [left, right, both] dummyRows both [forward]
private def tableProbe := tableWithBitWork dummyTable 1 7 [Finset.univ] ss tt

#guard splitProbe.1.map (fun p => p forward) == some [ss j₀, tt j₀]
#guard (countedRecordSplits dummyTable 1 [left, right, both] dummyRows both [backward]).1.isNone
#guard tableProbe.1.isNone
#guard tableProbe.2 > 0
#eval (splitProbe.2, tableProbe.2)
