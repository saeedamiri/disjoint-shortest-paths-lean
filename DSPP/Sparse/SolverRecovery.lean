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
  have hC : C = EndpointCounter.direct := by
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
    have hc : p.check ds cs width = true := (Bool.and_eq_true.mp (List.find?_some he)).1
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

private def joinedPaths (ds : List (Demand V k)) (cs : List (Finset V))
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
      return joinedPaths ds cs records code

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
    rw [recoverEntry, Sparse.recoverEntry]
    simp only [chosenEntry, chosenSplit, he, hj, ht, ih] <;> rfl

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
  rw [recoverRoot_eq M hM] at h
  exact Sparse.recoverRoot_sound _ EndpointCounter.direct_exact input T width sparseLimit h

theorem recoverRoot_correct [NeZero k] (M : CountingMachine) (hM : M.Exact) (level : Option ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k) (hT : T.Correct (capped G))
    (width sparseLimit : ℕ) (hW : widthBound k ≤ width) (hS : sparseCrossingBound k ≤ sparseLimit) :
    (recoverRoot M level input index T width sparseLimit G.s G.t).isSome = true ↔ G.HasSolution := by
  rw [recoverRoot_eq M hM]
  exact Sparse.recoverRoot_correct _ EndpointCounter.direct_exact input T hT width sparseLimit hW hS

end DSPP.Sparse.EncodedTable
