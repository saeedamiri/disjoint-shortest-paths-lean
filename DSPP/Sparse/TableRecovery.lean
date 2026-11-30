import DSPP.Sparse.TableOrder
import DSPP.Sparse.TableTrace

namespace DSPP.Sparse

open Instance Logarithmic CrossingPattern

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k] {G : Instance V k}

private def chosenEntry (counter : EndpointCounter) (input : TableInput G) (T : Comparisons V k)
    (width sparseLimit : ℕ) (rows : EndpointRows V k) (U : Finset V) (D : Finset (Demand V k)) :
    Option (List (Demand V k)) :=
  (demandLists input width U).find? fun ds => decide (ds.toFinset = D) &&
    endpointEntry counter input T width sparseLimit rows U ds

private def chosenSplit (counter : EndpointCounter) (input : TableInput G) (T : Comparisons V k)
    (width sparseLimit : ℕ) (rows : EndpointRows V k) (U : Finset V) (ds : List (Demand V k)) :
    Option (Finset (Finset V)) :=
  (orderedSplits input T U).find? fun children => decide (children.card ≤ 2 * k + 1) &&
    tryEndpointJoin counter input rows ds children width sparseLimit

private def recordPaths (records : List (Finset V × TableWitness V k)) (A : Finset V) : TableWitness V k :=
  ((records.find? fun rec => decide (rec.1 = A)).map Prod.snd).getD (fun _ => [])

private def joinedPaths (ds : List (Demand V k)) (cs : List (Finset V))
    (records : List (Finset V × TableWitness V k)) (code : List (ArcDemand V k)) : TableWitness V k :=
  storePaths ds fun d => (subChain code d).flatMap fun t =>
    match owner cs t.2.1 with
    | none => []
    | some A => recordPaths records A t

/-- Replay one positive row per node of the recovered partition tree. Child paths
are materialized before being used to build the parent paths. -/
def recoverEntry (counter : EndpointCounter) (input : TableInput G) (T : Comparisons V k)
    (width sparseLimit : ℕ) : ℕ → Finset V → Finset (Demand V k) → Option (TableWitness V k)
  | 0, _, _ => none
  | fuel + 1, U, D => do
    let rows := endpointStages counter input T width sparseLimit U.card
    let ds ← chosenEntry counter input T width sparseLimit rows U D
    if ds.all (fun d => decide (d.2.1 = d.2.2)) then
      return fun d => [d.2.1]
    else
      let children ← chosenSplit counter input T width sparseLimit rows U ds
      let code ← traceEndpointJoin counter input rows ds children width sparseLimit
      let cs := listedChildren input children
      let records ← cs.mapM fun A =>
        (recoverEntry counter input T width sparseLimit fuel A
          (childPieces A (allChains code ds)).toFinset).map fun R => (A, R)
      return joinedPaths ds cs records code

private theorem find_present {α : Type*} {xs : List α} {p : α → Bool}
    (h : ∃ a ∈ xs, p a = true) : ∃ a, xs.find? p = some a := by
  cases he : xs.find? p with
  | none =>
    obtain ⟨a, ha, hp⟩ := h
    exact ((List.find?_eq_none.mp he) a ha hp).elim
  | some a => exact ⟨a, rfl⟩

private theorem mapM_with_keys {α β : Type*} (xs : List α) (f : α → Option β) (P : α → β → Prop)
    (h : ∀ a ∈ xs, ∃ b, f a = some b ∧ P a b) :
    ∃ records : List (α × β),
      xs.mapM (fun a => (f a).map fun b => (a, b)) = some records ∧
      records.map Prod.fst = xs ∧ ∀ rec ∈ records, P rec.1 rec.2 := by
  induction xs with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons a xs ih =>
    obtain ⟨b, hb, hp⟩ := h a (by simp)
    obtain ⟨rs, hrs, hKeys, hAll⟩ := ih (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
    refine ⟨(a, b) :: rs, by simp [hb, hrs], by simp [hKeys], ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hp
    · exact hAll r hr

omit [NeZero k] in
theorem recoverEntry_positive (counter : EndpointCounter) (hc : counter.Exact)
    (input : TableInput G) (T : Comparisons V k) (width sparseLimit : ℕ)
    {fuel : ℕ} {U : Finset V} {D : Finset (Demand V k)} (hf : U.card < fuel)
    (hRow : (U, D) ∈ endpointStages counter input T width sparseLimit fuel) :
    ∃ R, recoverEntry counter input T width sparseLimit fuel U D = some R ∧ G.SemBy U D R := by
  induction fuel generalizing U D with
  | zero => omega
  | succ fuel ih =>
    let rows := endpointStages counter input T width sparseLimit U.card
    have hSome : ∃ ds, chosenEntry counter input T width sparseLimit rows U D = some ds := by
      obtain ⟨ds, hd, he, ht⟩ := endpointStages_row counter input T width sparseLimit hRow
      unfold chosenEntry
      exact find_present ⟨ds, hd, by simp [he, rows, ht]⟩
    obtain ⟨ds, hd⟩ := hSome
    have dsTest := List.find?_some hd
    obtain ⟨hKey, hEntry⟩ : ds.toFinset = D ∧ endpointEntry counter input T width sparseLimit rows U ds = true := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using dsTest
    have hValid : validEndpoints U ds = true := by
      rw [endpointEntry, Bool.and_eq_true] at hEntry
      exact hEntry.1
    cases hLeaf : ds.all (fun d => decide (d.2.1 = d.2.2)) with
    | true =>
      refine ⟨fun d => [d.2.1], ?_, hKey ▸ singletonEntry_selected hValid (by simpa [List.all_eq_true] using hLeaf)⟩
      rw [recoverEntry]
      change (chosenEntry counter input T width sparseLimit rows U D).bind _ = _
      rw [hd]
      change (if (ds.all fun d => decide (d.2.1 = d.2.2)) = true then
        some (fun d : Demand V k => [d.2.1]) else _) = _
      rw [ite_eq_left hLeaf]
    | false =>
      have hSplit : ∃ children ∈ T.inputSplits U, children.card ≤ 2 * k + 1 ∧
          tryEndpointJoin counter input rows ds children width sparseLimit = true := by
        simpa [endpointEntry, hValid, hLeaf] using hEntry
      obtain ⟨children, hChosen⟩ : ∃ children,
          chosenSplit counter input T width sparseLimit rows U ds = some children := by
        obtain ⟨children, hM, hArity, hTry⟩ := hSplit
        unfold chosenSplit
        exact find_present ⟨children, (mem_orderedSplits input T U children).mpr hM, by simp [hArity, hTry]⟩
      have hM := (mem_orderedSplits input T U children).mp (List.mem_of_find?_eq_some hChosen)
      have hTest := (Finset.mem_filter.mp hM).2
      simp only [Bool.and_eq_true] at hTest
      have hp := (partitionTest_correct U children).mp hTest.1
      have hTry := List.find?_some hChosen
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hTry
      obtain ⟨code, hCode⟩ := Option.isSome_iff_exists.mp <|
        traceEndpointJoin_complete counter hc input rows ds children width sparseLimit hTry.2
      obtain ⟨hArc, hCover, hChild⟩ :=
        traceEndpointJoin_sound counter hc input rows ds hp width sparseLimit hCode
      let cs := listedChildren input children
      let demandKey (A : Finset V) := (childPieces A (allChains code ds)).toFinset
      have hCs : cs.toFinset = children := listedChildren_keys input hp
      have hRec (A : Finset V) (hA : A ∈ cs) :
          ∃ P, recoverEntry counter input T width sparseLimit fuel A (demandKey A) = some P ∧
            G.SemBy A (demandKey A) P := by
        have hAc : A ∈ children := hCs ▸ List.mem_toFinset.mpr hA
        have hh := Finset.card_lt_card (hp.child_proper A hAc)
        exact ih (by omega) (endpointStages_monotone counter input T width sparseLimit (by omega) (hChild A hAc).2)
      obtain ⟨records, hRecords, hKeys, hPaths⟩ := mapM_with_keys cs
        (fun A => recoverEntry counter input T width sparseLimit fuel A (demandKey A))
        (fun A P => G.SemBy A (demandKey A) P) hRec
      let R := recordPaths records
      let select (t : Demand V k) := match owner cs t.2.1 with | none => [] | some A => R A t
      have hR (A : Finset V) (hA : A ∈ children) : G.SemBy A (demandKey A) (R A) := by
        have hm : A ∈ records.map Prod.fst := hKeys ▸ List.mem_toFinset.mp (hCs ▸ hA)
        obtain ⟨rec, hr, hEq⟩ := List.mem_map.mp hm
        let test := fun r : Finset V × TableWitness V k => decide (r.1 = A)
        obtain ⟨rec', hr'⟩ := find_present (p := test) ⟨rec, hr, decide_eq_true hEq⟩
        have he : rec'.1 = A := of_decide_eq_true (List.find?_some (p := test) hr')
        have hv := hPaths rec' (List.mem_of_find?_eq_some hr')
        change G.SemBy A (demandKey A) (((records.find? test).map Prod.snd).getD (fun _ => []))
        rw [hr']
        simpa [he] using hv
      have hSelected : G.SemBy U ds.toFinset (fun d => (subChain code d).flatMap select) :=
        multiJoin_selected hp (nodup_of_childPieces hCover (fun A hA =>
          nodup_of_endpoints (validEndpoints_spec.mp (hChild A hA).1).1)) hArc R select hR
          (fun t ht => by
            obtain ⟨A, hA, hAt⟩ := hCover t ht
            exact ⟨A, hA, List.mem_toFinset.mpr (mem_childPieces.mpr ⟨ht, hAt⟩),
              by simp [select, owner_eq_of_mem hp hCs hA hAt]⟩)
      let out := joinedPaths ds cs records code
      have he (d : Demand V k) (hd : d ∈ ds.toFinset) : out d = (subChain code d).flatMap select :=
        storePaths_eq (List.mem_toFinset.mp hd)
      refine ⟨out, ?_, ?_⟩
      · rw [recoverEntry]
        change (chosenEntry counter input T width sparseLimit rows U D).bind _ = _
        rw [hd]
        change (if (ds.all fun d => decide (d.2.1 = d.2.2)) = true then _ else _) = _
        rw [hLeaf]
        simp only [Bool.false_eq_true, ite_false]
        change (chosenSplit counter input T width sparseLimit rows U ds).bind _ = _
        rw [hChosen]
        change (traceEndpointJoin counter input rows ds children width sparseLimit).bind _ = _
        rw [hCode]
        change ((cs.mapM (fun A => (recoverEntry counter input T width sparseLimit fuel A (demandKey A)).map
          (fun R => (A, R)))).bind (fun rs => some (joinedPaths ds cs rs code))) = some out
        rw [hRecords]
        rfl
      · rw [← hKey]
        exact ⟨fun d hd => he d hd ▸ hSelected.1 d hd,
          fun d hd e he' hn => by rw [he d hd, he e he']; exact hSelected.2 d hd e he' hn⟩

def recoverRoot (counter : EndpointCounter) (input : TableInput G) (T : Comparisons V k)
    (width sparseLimit : ℕ) : Option (Fin k → List V) :=
  let D := ((List.finRange k).map fun i => (i, G.s i, G.t i)).toFinset
  if endpointRoot counter input T width sparseLimit then
    (recoverEntry counter input T width sparseLimit (input.vertices.length + 1) Finset.univ D).map
      fun P i => P (i, G.s i, G.t i)
  else none

theorem recoverRoot_of_positive (counter : EndpointCounter) (hc : counter.Exact)
    (input : TableInput G) (T : Comparisons V k) (width sparseLimit : ℕ)
    (h : endpointRoot counter input T width sparseLimit = true) :
    ∃ R, recoverRoot counter input T width sparseLimit = some R ∧ G.IsSolution R := by
  have hRoot : ((List.finRange k).map fun i => (i, G.s i, G.t i)).toFinset = G.Pi0 := by
    ext d
    simp [Pi0]
  have hm := (entryPresent_spec _ _ _).mp h
  have hCard : (Finset.univ : Finset V).card < input.vertices.length + 1 := by
    simp [input.length_vertices]
  obtain ⟨P, hP, hSem⟩ := recoverEntry_positive counter hc input T width sparseLimit hCard hm
  exact ⟨_, by simp [recoverRoot, h, hP], G.semBy_root_isSolution (hRoot ▸ hSem)⟩

theorem recoverRoot_sound (counter : EndpointCounter) (hc : counter.Exact)
    (input : TableInput G) (T : Comparisons V k) (width sparseLimit : ℕ) {R : Fin k → List V}
    (h : recoverRoot counter input T width sparseLimit = some R) : G.IsSolution R := by
  have hPos : endpointRoot counter input T width sparseLimit = true := by
    cases hTest : endpointRoot counter input T width sparseLimit
    · simp [recoverRoot, hTest] at h
    · rfl
  obtain ⟨P, hp, hs⟩ := recoverRoot_of_positive counter hc input T width sparseLimit hPos
  rw [h] at hp
  exact (Option.some.inj hp).symm ▸ hs

theorem recoverRoot_correct (counter : EndpointCounter) (hc : counter.Exact)
    (input : TableInput G) (T : Comparisons V k) (hT : T.Correct (capped G))
    (width sparseLimit : ℕ) (hW : widthBound k ≤ width) (hS : sparseCrossingBound k ≤ sparseLimit) :
    (recoverRoot counter input T width sparseLimit).isSome = true ↔ G.HasSolution := by
  constructor
  · intro h
    obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp h
    exact ⟨R, recoverRoot_sound counter hc input T width sparseLimit hR⟩
  · intro h
    have hp := (endpointRoot_correct counter hc input T hT width sparseLimit hW hS).mpr h
    obtain ⟨R, hR, _⟩ := recoverRoot_of_positive counter hc input T width sparseLimit hp
    exact Option.isSome_iff_exists.mpr ⟨R, hR⟩

end DSPP.Sparse
