import DSPP.Sparse.SolverJoin
import DSPP.Sparse.TableOrder

namespace DSPP.Sparse.EncodedTable

open Instance Logarithmic

variable {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} {G : Instance V k}

private def maskKey (input : TableInput G) (A : Finset V) : List Bool :=
  input.vertices.map fun v => decide (v ∈ A)

private theorem maskKey_injective (input : TableInput G) : Function.Injective (maskKey input) := by
  intro A B h
  ext v
  have hv := List.map_inj_left.mp h v (input.vertices_complete v)
  simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp hv

def orderedCells (input : TableInput G) (T : Comparisons V k) : List (Finset V) :=
  let r : Finset V → Finset V → Prop := fun A B => maskKey input A ≤ maskKey input B
  letI : DecidableRel r := fun A B => inferInstanceAs (Decidable (maskKey input A ≤ maskKey input B))
  letI : IsTrans (Finset V) r := ⟨fun _ _ _ a b => le_trans a b⟩
  letI : Std.Antisymm r := ⟨fun _ _ a b => maskKey_injective input (le_antisymm a b)⟩
  letI : Std.Total r := ⟨fun A B => le_total (maskKey input A) (maskKey input B)⟩
  T.cells.sort r

theorem mem_orderedCells (input : TableInput G) (T : Comparisons V k) (U : Finset V) :
    U ∈ orderedCells input T ↔ U ∈ T.cells := by
  simp only [orderedCells, Finset.mem_sort]

theorem orderedCells_length (input : TableInput G) (T : Comparisons V k) :
    (orderedCells input T).length = T.cells.card := by
  simp only [orderedCells, Finset.length_sort]

def entryOn (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (width sparseLimit : ℕ) (trie : EncodedRowTrie) (U : Finset V)
    (splits : List (Finset (Finset V))) (ds : List (Demand V k)) : Bool :=
  validEndpoints U ds &&
    (ds.all (fun d => decide (d.2.1 = d.2.2)) ||
      splits.any fun children => decide (children.card ≤ 2 * k + 1) &&
        tryJoin M level input index trie ds children width sparseLimit)

theorem entryOn_eq (M : CountingMachine) (hM : M.Exact) (level : Option ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k)
    (width sparseLimit : ℕ) (trie : EncodedRowTrie) (U : Finset V)
    (rows : EndpointRows V k) (hr : Represents index trie rows) (ds : List (Demand V k)) :
    entryOn M level input index width sparseLimit trie U (orderedSplits input T U) ds =
      endpointEntry EndpointCounter.direct input T width sparseLimit rows U ds := by
  rw [Bool.eq_iff_iff]
  simp only [entryOn, endpointEntry, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq,
    mem_orderedSplits, tryJoin_eq M hM _ input index trie rows hr]

def insertRows (index : V ≃ Fin n) (trie : EncodedRowTrie) :
    List (Finset V × List (Demand V k)) → EncodedRowTrie
  | [] => trie
  | (A, ds) :: rest => (insertRows index trie rest).insert (key index A ds)

omit [Fintype V] in
theorem represents_insertRows (index : V ≃ Fin n) {trie : EncodedRowTrie}
    {rows : EndpointRows V k} (hr : Represents index trie rows)
    (fresh : List (Finset V × List (Demand V k))) :
    Represents index (insertRows index trie fresh) (rows ∪ (fresh.map fun (A, ds) => (A, ds.toFinset)).toFinset) := by
  induction fresh with
  | nil => simpa [insertRows] using hr
  | cons row rest ih =>
    obtain ⟨A, ds⟩ := row
    simpa [insertRows, Finset.union_insert] using represents_insert ih A ds

def stageRows (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (T : Comparisons V k) (width sparseLimit : ℕ) (cells : List (Finset V))
    (trie : EncodedRowTrie) (m : ℕ) : List (Finset V × List (Demand V k)) :=
  (cells.filter fun U => decide (U.card = m)).flatMap fun U =>
    let splits := orderedSplits input T U
    ((demandLists input width U).filter (entryOn M level input index width sparseLimit trie U splits)).map
      fun ds => (U, ds)

def stagesOn (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (T : Comparisons V k) (width sparseLimit : ℕ) (cells : List (Finset V)) : ℕ → EncodedRowTrie
  | 0 => .empty
  | m + 1 =>
    let trie := stagesOn M level input index T width sparseLimit cells m
    insertRows index trie (stageRows M level input index T width sparseLimit cells trie m)

def stages (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (T : Comparisons V k) (width sparseLimit : ℕ) : ℕ → EncodedRowTrie :=
  stagesOn M level input index T width sparseLimit (orderedCells input T)

theorem stages_represents (M : CountingMachine) (hM : M.Exact) (level : Option ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k) (width sparseLimit m : ℕ) :
    Represents index (stages M level input index T width sparseLimit m)
      (endpointStages EndpointCounter.direct input T width sparseLimit m) := by
  induction m with
  | zero => exact represents_empty index
  | succ m ih =>
    let cells := orderedCells input T
    let trie := stages M level input index T width sparseLimit m
    let rows := endpointStages EndpointCounter.direct input T width sparseLimit m
    let fresh := stageRows M level input index T width sparseLimit cells trie m
    have hKeys : (fresh.map fun (A, ds) => (A, ds.toFinset)).toFinset =
        (T.cells.filter fun U => U.card = m).biUnion
          (endpointCell EndpointCounter.direct input T width sparseLimit rows) := by
      ext ⟨A, D⟩
      simp only [fresh, stageRows, List.mem_toFinset, List.mem_map, List.mem_flatMap,
        List.mem_filter, Finset.mem_biUnion, Finset.mem_filter, endpointCell, decide_eq_true_eq,
        cells, mem_orderedCells, entryOn_eq M hM _ input index T _ _ trie _ rows ih]
      constructor
      · rintro ⟨⟨U, ds⟩, ⟨B, hB, es, he, hb⟩, hk⟩
        cases hb
        exact ⟨U, hB, ds, he, hk⟩
      · rintro ⟨B, hB, es, he, hk⟩
        exact ⟨(B, es), ⟨B, hB, es, he, rfl⟩, hk⟩
    have hs := represents_insertRows index ih fresh
    rw [hKeys] at hs
    exact hs

def rootDemands (s t : Fin k → V) : List (Demand V k) :=
  (List.finRange k).map fun i => (i, s i, t i)

theorem rootDemands_keys : (rootDemands G.s G.t).toFinset = G.Pi0 := by
  ext d
  simp [rootDemands, Pi0]

def decideRoot (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (T : Comparisons V k) (width sparseLimit : ℕ) (s t : Fin k → V) : Bool :=
  let trie := stages M level input index T width sparseLimit (input.vertices.length + 1)
  (trie.lookup (key index Finset.univ (rootDemands s t))).1

theorem decideRoot_eq (M : CountingMachine) (hM : M.Exact) (level : Option ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k) (width sparseLimit : ℕ) :
    decideRoot M level input index T width sparseLimit G.s G.t =
      endpointRoot EndpointCounter.direct input T width sparseLimit := by
  unfold decideRoot endpointRoot
  rw [stages_represents M hM _ input index T width sparseLimit]
  apply Bool.eq_iff_iff.mpr
  simp only [entryPresent_spec, rootDemands]
  exact decide_eq_true_iff

theorem decideRoot_correct [NeZero k] (M : CountingMachine) (hM : M.Exact) (level : Option ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k) (hT : T.Correct (capped G))
    (width sparseLimit : ℕ) (hW : widthBound k ≤ width) (hS : sparseCrossingBound k ≤ sparseLimit) :
    decideRoot M level input index T width sparseLimit G.s G.t = true ↔ G.HasSolution := by
  rw [decideRoot_eq M hM]
  exact endpointRoot_correct _ EndpointCounter.direct_exact input T hT width sparseLimit hW hS

end DSPP.Sparse.EncodedTable
