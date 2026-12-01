import DSPP.Sparse.SolverTable
import DSPP.Sparse.TableRecovery
import Mathlib.Data.List.Find

namespace DSPP.Sparse.EncodedTable

open Instance Logarithmic CrossingPattern

variable {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} {G : Instance V k}

private def chosenPattern (M : CountingMachine) (level : Option ℕ) (input : TableInput G)
    (index : V ≃ Fin n) (trie : EncodedRowTrie) (ds : List (Demand V k))
    (children : Finset (Finset V)) (width sparseLimit : ℕ) : Option (CrossingPattern V k) :=
  let cs := listedChildren input children
  (CrossingPattern.enumerate ds cs (joinLimit children.card width sparseLimit)).find?
    (patternTest M (joinLevel level children.card) input index trie ds cs width)

def traceJoin (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (trie : EncodedRowTrie) (ds : List (Demand V k)) (children : Finset (Finset V))
    (width sparseLimit : ℕ) : Option (List (ArcDemand V k)) :=
  match chosenPattern M level input index trie ds children width sparseLimit with
  | none => none
  | some p =>
    let E := encode input index trie p ds (listedChildren input children)
    (E.recoverAssignment (patternCounter M (joinLevel level children.card) (arcIdentifierBits input) E)).map
      (p.codeOf input)

theorem traceJoin_length (M : CountingMachine) (level : Option ℕ) (input : TableInput G)
    (index : V ≃ Fin n) (trie : EncodedRowTrie) (ds : List (Demand V k))
    (children : Finset (Finset V)) (width sparseLimit : ℕ) {code : List (ArcDemand V k)}
    (h : traceJoin M level input index trie ds children width sparseLimit = some code) :
    code.length ≤ joinLimit children.card width sparseLimit := by
  unfold traceJoin at h
  split at h
  · contradiction
  · rename_i p hp
    unfold chosenPattern at hp
    obtain ⟨z, _, rfl⟩ := Option.map_eq_some_iff.mp h
    simpa only [codeOf, List.length_map, List.length_finRange] using
      (CrossingPattern.mem_enumerate.mp (List.mem_of_find?_eq_some hp)).1

theorem traceJoin_eq (M : CountingMachine) (hM : M.Exact) (level : Option ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (trie : EncodedRowTrie)
    (rows : EndpointRows V k) (hr : Represents index trie rows) (ds : List (Demand V k))
    (children : Finset (Finset V)) (width sparseLimit : ℕ) :
    traceJoin M level input index trie ds children width sparseLimit =
      traceEndpointJoin EndpointCounter.direct input rows ds children width sparseLimit := by
  let cs := listedChildren input children
  let chosenLevel := joinLevel level children.card
  let pool := CrossingPattern.enumerate ds cs (joinLimit children.card width sparseLimit)
  let C : EndpointCounter := fun Q => if children.card ≤ 2 then EndpointCounter.direct Q else EndpointCounter.direct Q
  have hC : @C = @EndpointCounter.direct := by
    funext a b c Q
    simp [C]
  let pEncoded := fun p => patternTest M chosenLevel input index trie ds cs width p
  let pDirect := fun p : CrossingPattern V k => p.check ds cs width && decide (0 < C (p.query input rows ds cs))
  have hPred (p) (hp : p ∈ pool) : pEncoded p = pDirect p := by
    unfold pEncoded pDirect
    rw [hC, patternTest_eq M hM _ input index trie rows hr ds (listedChildren_nodup input children) hp]
    rfl
  have hFind := List.find?_congr hPred
  unfold traceJoin traceEndpointJoin
  change (match pool.find? pEncoded with
    | none => none
    | some p =>
      let E := encode input index trie p ds cs
      (E.recoverAssignment (patternCounter M chosenLevel (arcIdentifierBits input) E)).map (p.codeOf input)) =
    (match pool.find? pDirect with
    | none => none
    | some p => ((p.query input rows ds cs).recoverAssignment C).map (p.codeOf input))
  rw [← hFind]
  cases he : pool.find? pEncoded with
  | none => rfl
  | some p =>
    have hm := List.mem_of_find?_eq_some he
    have hTest := List.find?_some he
    change (p.check ds cs width && _) = true at hTest
    rw [Bool.and_eq_true] at hTest
    have hc := hTest.1
    simp only
    rw [EncodedFactors.recoverAssignment_eq _ _
      (patternCounter_exact M hM chosenLevel input index trie p ds (listedChildren_nodup input children) hm hc),
      encode_endpointQuery input index trie rows hr, hC]

private def chosenEntry (M : CountingMachine) (level : Option ℕ) (input : TableInput G)
    (index : V ≃ Fin n) (T : Comparisons V k) (width sparseLimit : ℕ) (trie : EncodedRowTrie)
    (U : Finset V) (D : Finset (Demand V k)) : Option (List (Demand V k)) :=
  let splits := orderedSplits input T U
  (demandLists input width U).find? fun ds => decide (ds.toFinset = D) &&
    entryOn M level input index width sparseLimit trie U splits ds

private def chosenSplit (M : CountingMachine) (level : Option ℕ) (input : TableInput G)
    (index : V ≃ Fin n) (T : Comparisons V k) (width sparseLimit : ℕ) (trie : EncodedRowTrie)
    (U : Finset V) (ds : List (Demand V k)) : Option (Finset (Finset V)) :=
  (orderedSplits input T U).find? fun children => decide (children.card ≤ 2 * k + 1) &&
    tryJoin M level input index trie ds children width sparseLimit

def concatReplayPaths (ds : List (Demand V k)) (cs : List (Finset V))
    (records : List (Finset V × TableWitness V k)) (code : List (ArcDemand V k)) : TableWitness V k :=
  storePaths ds fun d => (subChain code d).flatMap fun t =>
    match owner cs t.2.1 with
    | none => []
    | some A => (((records.find? fun rec => decide (rec.1 = A)).map Prod.snd).getD (fun _ => [])) t

def recoverEntry (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (T : Comparisons V k) (width sparseLimit : ℕ) :
    ℕ → Finset V → Finset (Demand V k) → Option (TableWitness V k)
  | 0, _, _ => none
  | fuel + 1, U, D => do
    let trie := stages M level input index T width sparseLimit U.card
    let ds ← chosenEntry M level input index T width sparseLimit trie U D
    if ds.all (fun d => decide (d.2.1 = d.2.2)) then
      return fun d => [d.2.1]
    else
      let children ← chosenSplit M level input index T width sparseLimit trie U ds
      let code ← traceJoin M level input index trie ds children width sparseLimit
      let cs := listedChildren input children
      let records ← cs.mapM fun A =>
        (recoverEntry M level input index T width sparseLimit fuel A
          (childPieces A (allChains code ds)).toFinset).map fun R => (A, R)
      return concatReplayPaths ds cs records code

/-- The replay's local action after the row, split and conditioned code searches. -/
inductive ReplaySelection (V : Type*) (k : ℕ) where
  | leaf (paths : TableWitness V k)
  | join (ds : List (Demand V k)) (children : Finset (Finset V)) (code : List (ArcDemand V k))

def selectReplay (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (T : Comparisons V k) (width sparseLimit : ℕ) (U : Finset V) (D : Finset (Demand V k)) :
    Option (ReplaySelection V k) := do
  let trie := stages M level input index T width sparseLimit U.card
  let ds ← chosenEntry M level input index T width sparseLimit trie U D
  if ds.all (fun d => decide (d.2.1 = d.2.2)) then
    return .leaf fun d => [d.2.1]
  else
    let children ← chosenSplit M level input index T width sparseLimit trie U ds
    let code ← traceJoin M level input index trie ds children width sparseLimit
    return .join ds children code

theorem selectReplay_choice (M : CountingMachine) (level : Option ℕ) (input : TableInput G)
    (index : V ≃ Fin n) (T : Comparisons V k) (width sparseLimit : ℕ) (U : Finset V)
    (D : Finset (Demand V k)) :
    selectReplay M level input index T width sparseLimit U D =
    let trie := stages M level input index T width sparseLimit U.card
    let splits := orderedSplits input T U
    ((demandLists input width U).find? fun ds => decide (ds.toFinset = D) &&
      entryOn M level input index width sparseLimit trie U splits ds).bind fun ds =>
      if ds.all (fun d => decide (d.2.1 = d.2.2)) then some (.leaf fun d => [d.2.1])
      else (splits.find? fun cs => decide (cs.card ≤ 2 * k + 1) &&
        tryJoin M level input index trie ds cs width sparseLimit).bind fun cs =>
        (traceJoin M level input index trie ds cs width sparseLimit).bind fun code =>
          some (.join ds cs code) := rfl

def replayChildKey (ds : List (Demand V k)) (code : List (ArcDemand V k)) (A : Finset V) :
    Finset (Demand V k) := (childPieces A (allChains code ds)).toFinset

def finishReplay (input : TableInput G) (recur : Finset V → Finset (Demand V k) → Option (TableWitness V k)) :
    ReplaySelection V k → Option (TableWitness V k)
  | .leaf paths => some paths
  | .join ds children crossings => do
    let cs := listedChildren input children
    let records ← cs.mapM fun A => (recur A (replayChildKey ds crossings A)).map fun R => (A, R)
    return concatReplayPaths ds cs records crossings

theorem recoverEntry_step (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (T : Comparisons V k) (width sparseLimit fuel : ℕ) (U : Finset V) (D : Finset (Demand V k)) :
    recoverEntry M level input index T width sparseLimit (fuel + 1) U D =
      (selectReplay M level input index T width sparseLimit U D).bind
        (finishReplay input (recoverEntry M level input index T width sparseLimit fuel)) := by
  let trie := stages M level input index T width sparseLimit U.card
  cases hEntry : chosenEntry M level input index T width sparseLimit trie U D with
  | none =>
    dsimp only [trie] at hEntry
    simp [recoverEntry, selectReplay, hEntry]
  | some ds =>
    cases hLeaf : (ds.all fun d => decide (d.2.1 = d.2.2)) with
    | true =>
      dsimp only [trie] at hEntry
      have hAll : ∀ (i : Fin k) (v w : V), (i, v, w) ∈ ds → v = w := by simpa using hLeaf
      simp [recoverEntry, selectReplay, hEntry, if_pos hAll, finishReplay]
    | false =>
      have hAll : ¬ ∀ (i : Fin k) (v w : V), (i, v, w) ∈ ds → v = w := by
        intro h
        have he : (ds.all fun d => decide (d.2.1 = d.2.2)) = true := by simpa using h
        rw [hLeaf] at he
        contradiction
      cases hSplit : chosenSplit M level input index T width sparseLimit trie U ds with
      | none =>
        dsimp only [trie] at hEntry hSplit
        simp [recoverEntry, selectReplay, hEntry, hAll, hSplit]
      | some children =>
        cases hCode : traceJoin M level input index trie ds children width sparseLimit <;>
          dsimp only [trie] at hEntry hSplit hCode <;>
          simp [recoverEntry, selectReplay, hEntry, hAll, hSplit, hCode, finishReplay, replayChildKey]

theorem selectReplay_partition (M : CountingMachine) (level : Option ℕ) (input : TableInput G)
    (index : V ≃ Fin n) (T : Comparisons V k) (width sparseLimit : ℕ) (U : Finset V) (D : Finset (Demand V k))
    {ds : List (Demand V k)} {children : Finset (Finset V)} {code : List (ArcDemand V k)}
    (h : selectReplay M level input index T width sparseLimit U D = some (.join ds children code)) :
    Partition U children := by
  unfold selectReplay at h
  dsimp only at h
  obtain ⟨selected, _, hSelected⟩ := Option.bind_eq_some_iff.mp h
  split at hSelected
  · change some (ReplaySelection.leaf (fun d : Demand V k => [d.2.1])) =
      some (ReplaySelection.join ds children code) at hSelected
    cases hSelected
  · obtain ⟨cs, hSplit, hCode⟩ := Option.bind_eq_some_iff.mp hSelected
    obtain ⟨crossings, _, hAction⟩ := Option.bind_eq_some_iff.mp hCode
    unfold chosenSplit at hSplit
    have hMem := List.mem_of_find?_eq_some hSplit
    have hTest := (Finset.mem_filter.mp ((mem_orderedSplits input T U cs).mp hMem)).2
    rw [Bool.and_eq_true] at hTest
    have hp := (partitionTest_correct U cs).mp hTest.1
    cases hAction
    exact hp

theorem selectReplay_join_bounds (M : CountingMachine) (level : Option ℕ) (input : TableInput G)
    (index : V ≃ Fin n) (T : Comparisons V k) (width sparseLimit : ℕ) (U : Finset V) (D : Finset (Demand V k))
    {ds : List (Demand V k)} {children : Finset (Finset V)} {code : List (ArcDemand V k)}
    (h : selectReplay M level input index T width sparseLimit U D = some (.join ds children code)) :
    ds.length ≤ width ∧ children.card ≤ 2 * k + 1 ∧ code.length ≤ max (2 * width) sparseLimit := by
  unfold selectReplay at h
  dsimp only at h
  obtain ⟨selected, hEntry, hSelected⟩ := Option.bind_eq_some_iff.mp h
  split at hSelected
  · cases hSelected
  · obtain ⟨cs, hSplit, hCode⟩ := Option.bind_eq_some_iff.mp hSelected
    obtain ⟨crossings, hTrace, hAction⟩ := Option.bind_eq_some_iff.mp hCode
    cases hAction
    unfold chosenEntry at hEntry
    unfold chosenSplit at hSplit
    have hds := (demandLists_spec input (List.mem_of_find?_eq_some hEntry)).2.1
    have hSplit' := List.find?_some hSplit
    rw [Bool.and_eq_true, decide_eq_true_eq] at hSplit'
    have hlen := traceJoin_length M level input index _ ds children width sparseLimit hTrace
    have hLimit : joinLimit children.card width sparseLimit ≤ max (2 * width) sparseLimit := by
      unfold joinLimit
      split
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact ⟨hds, hSplit'.1, hlen.trans hLimit⟩

theorem selectReplay_leaf (M : CountingMachine) (level : Option ℕ) (input : TableInput G)
    (index : V ≃ Fin n) (T : Comparisons V k) (width sparseLimit : ℕ) (U : Finset V) (D : Finset (Demand V k))
    {paths : TableWitness V k}
    (h : selectReplay M level input index T width sparseLimit U D = some (.leaf paths)) :
    paths = fun d => [d.2.1] := by
  unfold selectReplay at h
  dsimp only at h
  obtain ⟨selected, _, hSelected⟩ := Option.bind_eq_some_iff.mp h
  split at hSelected
  · cases hSelected
    rfl
  · obtain ⟨_, _, hCode⟩ := Option.bind_eq_some_iff.mp hSelected
    obtain ⟨_, _, hAction⟩ := Option.bind_eq_some_iff.mp hCode
    cases hAction

theorem recoverEntry_eq (M : CountingMachine) (hM : M.Exact) (level : Option ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k) (width sparseLimit fuel : ℕ) :
    recoverEntry M level input index T width sparseLimit fuel =
      Sparse.recoverEntry EndpointCounter.direct input T width sparseLimit fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    funext U D
    let trie := stages M level input index T width sparseLimit U.card
    let rows := endpointStages EndpointCounter.direct input T width sparseLimit U.card
    have hr : Represents index trie rows := stages_represents M hM level input index T width sparseLimit U.card
    have he (ds : List (Demand V k)) := entryOn_eq M hM level input index T width sparseLimit trie U rows hr ds
    have hj (ds : List (Demand V k)) (cs : Finset (Finset V)) :=
      tryJoin_eq M hM level input index trie rows hr ds cs width sparseLimit
    have ht (ds : List (Demand V k)) (cs : Finset (Finset V)) :=
      traceJoin_eq M hM level input index trie rows hr ds cs width sparseLimit
    dsimp only [trie, rows] at he hj ht
    rw [recoverEntry, Sparse.recoverEntry]
    simp only [chosenEntry, chosenSplit, he, hj, ht, ih]
    rfl

def recoverRoot (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (T : Comparisons V k) (width sparseLimit : ℕ) (s t : Fin k → V) : Option (Fin k → List V) :=
  if decideRoot M level input index T width sparseLimit s t then
    (recoverEntry M level input index T width sparseLimit (input.vertices.length + 1) Finset.univ
      (rootDemands s t).toFinset).map fun P i => P (i, s i, t i)
  else none

theorem recoverRoot_eq (M : CountingMachine) (hM : M.Exact) (level : Option ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k) (width sparseLimit : ℕ) :
    recoverRoot M level input index T width sparseLimit G.s G.t =
      Sparse.recoverRoot EndpointCounter.direct input T width sparseLimit := by
  unfold recoverRoot Sparse.recoverRoot
  rw [decideRoot_eq M hM, recoverEntry_eq M hM]
  rfl

theorem recoverRoot_sound (M : CountingMachine) (hM : M.Exact) (level : Option ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k) (width sparseLimit : ℕ)
    {R : Fin k → List V} (h : recoverRoot M level input index T width sparseLimit G.s G.t = some R) :
    G.IsSolution R := by
  let : NeZero k := ⟨by have := G.two_le_k; omega⟩
  rw [recoverRoot_eq M hM] at h
  exact Sparse.recoverRoot_sound _ EndpointCounter.direct_exact input T width sparseLimit h

theorem recoverRoot_correct [NeZero k] (M : CountingMachine) (hM : M.Exact) (level : Option ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k) (hT : T.Correct (capped G))
    (width sparseLimit : ℕ) (hW : widthBound k ≤ width) (hS : sparseCrossingBound k ≤ sparseLimit) :
    (recoverRoot M level input index T width sparseLimit G.s G.t).isSome = true ↔ G.HasSolution := by
  rw [recoverRoot_eq M hM]
  exact Sparse.recoverRoot_correct _ EndpointCounter.direct_exact input T hT width sparseLimit hW hS

end DSPP.Sparse.EncodedTable

namespace DSPP.Sparse.EncodedFactors

private def countedFind? {α : Type*} (p : α → Bool) : List α → Option α × ℕ
  | [] => (none, 0)
  | a :: as =>
    if p a then (some a, 1) else
      let out := countedFind? p as
      (out.1, out.2 + 1)

private theorem countedFind?_spec {α : Type*} (p : α → Bool) (as : List α) :
    (countedFind? p as).1 = as.find? p ∧ (countedFind? p as).2 ≤ as.length := by
  induction as with
  | nil => simp [countedFind?]
  | cons a as ih =>
    cases h : p a <;> simp [countedFind?, List.find?, h, ih.1, ih.2]

variable {n k c x a : ℕ}

/-- Count the actual calls made by recovery's prefix search. The final unconditioned
    case verifies the positivity of the fully conditioned network. -/
def selectValuesCounted (counter : EncodedFactors n k c x a → ℕ) (E : EncodedFactors n k c x a) :
    List (Fin x) → Option (List (Fin a)) × ℕ
  | [] => ((if 0 < counter E then some [] else none), 1)
  | j :: js =>
    let first := countedFind? (fun v => decide (0 < counter (E.fix j v))) (List.finRange a)
    match first.1 with
    | none => (none, first.2)
    | some v =>
      let out := selectValuesCounted counter (E.fix j v) js
      (out.1.map (v :: ·), first.2 + out.2)

theorem selectValuesCounted_spec (counter : EncodedFactors n k c x a → ℕ)
    (E : EncodedFactors n k c x a) (js : List (Fin x)) :
    (selectValuesCounted counter E js).1 = E.selectValues counter js ∧
      (selectValuesCounted counter E js).2 ≤ a * js.length + 1 := by
  induction js generalizing E with
  | nil => simp [selectValuesCounted, selectValues]
  | cons j js ih =>
    let p : Fin a → Bool := fun v => decide (0 < counter (E.fix j v))
    let first := countedFind? p (List.finRange a)
    have hFirst := countedFind?_spec p (List.finRange a)
    have hEq : first.1 = (List.finRange a).find? p := hFirst.1
    have hNum : first.2 ≤ a := by simpa only [List.length_finRange] using hFirst.2
    cases h : first.1 with
    | none =>
      have hNone : (List.finRange a).find? p = none := hEq.symm.trans h
      have hOut : selectValuesCounted counter E (j :: js) = (none, first.2) := by
        unfold selectValuesCounted
        change (match first.1 with | none => (none, first.2) | some v => _) = _
        rw [h]
      have hOld : E.selectValues counter (j :: js) = none := by
        unfold selectValues
        change ((List.finRange a).find? p).bind _ = _
        rw [hNone]
        rfl
      rw [hOut, hOld]
      exact ⟨rfl, hNum.trans (by simp only [List.length_cons, Nat.mul_succ]; omega)⟩
    | some v =>
      have hSome : (List.finRange a).find? p = some v := hEq.symm.trans h
      have hRest := ih (E.fix j v)
      have hB : first.2 + (selectValuesCounted counter (E.fix j v) js).2 ≤ a * (j :: js).length + 1 := by
        simp only [List.length_cons, Nat.mul_succ]
        omega
      have hOut : selectValuesCounted counter E (j :: js) =
          ((selectValuesCounted counter (E.fix j v) js).1.map (v :: ·),
            first.2 + (selectValuesCounted counter (E.fix j v) js).2) := by
        rw [selectValuesCounted]
        change (match first.1 with | none => (none, first.2) | some v => _) = _
        rw [h]
      have hOld : E.selectValues counter (j :: js) = ((E.fix j v).selectValues counter js).map (v :: ·) := by
        rw [selectValues]
        change ((List.finRange a).find? p).bind _ = _
        rw [hSome, Option.bind_some]
        exact Option.map_eq_bind.symm
      rw [hOut, hOld]
      exact ⟨congrArg (Option.map (v :: ·)) hRest.1, hB⟩

def recoverAssignmentCounted (counter : EncodedFactors n k c x a → ℕ) (E : EncodedFactors n k c x a) :
    Option (EndpointQuery.Assignment x a) × ℕ :=
  let selected := selectValuesCounted counter E (List.finRange x)
  (selected.1.bind fun ys => if h : ys.length = x then
    some (fun j => ys[(Fin.cast h.symm j).val]) else none, selected.2)

theorem recoverAssignmentCounted_spec (counter : EncodedFactors n k c x a → ℕ) (E : EncodedFactors n k c x a) :
    (recoverAssignmentCounted counter E).1 = E.recoverAssignment counter ∧
      (recoverAssignmentCounted counter E).2 ≤ a * x + 1 := by
  obtain ⟨hValue, hCount⟩ := selectValuesCounted_spec counter E (List.finRange x)
  refine ⟨?_, by simpa only [recoverAssignmentCounted, List.length_finRange] using hCount⟩
  unfold recoverAssignmentCounted recoverAssignment
  dsimp only
  rw [hValue]
  rfl

end DSPP.Sparse.EncodedFactors
