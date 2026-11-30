import DSPP.Sparse.TableJoin
import DSPP.Logarithmic.TableEvaluator
import DSPP.Sparse.InputHierarchy

namespace DSPP.Sparse

open Instance Logarithmic

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k] {G : Instance V k}

def endpointEntry (counter : EndpointCounter) (input : TableInput G) (T : Comparisons V k)
    (width sparseLimit : ℕ) (rows : EndpointRows V k) (U : Finset V) (ds : List (Demand V k)) : Bool :=
  validEndpoints U ds &&
    (ds.all (fun d => decide (d.2.1 = d.2.2)) ||
      decide (∃ children ∈ T.inputSplits U, children.card ≤ 2 * k + 1 ∧
        tryEndpointJoin counter input rows ds children width sparseLimit = true))

theorem endpointEntry_sound (counter : EndpointCounter) (hc : counter.Exact)
    (input : TableInput G) (T : Comparisons V k) (width sparseLimit : ℕ)
    (rows : EndpointRows V k) (U : Finset V) (ds : List (Demand V k))
    (hr : ∀ A D, (A, D) ∈ rows → G.Sem A D)
    (h : endpointEntry counter input T width sparseLimit rows U ds = true) : G.Sem U ds.toFinset := by
  simp only [endpointEntry, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hv, hs | ⟨children, hm, _, hj⟩⟩
  · exact singletonEntry_sound hv hs
  · have htest := (Finset.mem_filter.mp hm).2
    simp only [Bool.and_eq_true] at htest
    have hp : Partition U children := (partitionTest_correct U children).mp htest.1
    exact tryEndpointJoin_sound counter hc input rows ds hp width sparseLimit hr hj

omit [NeZero k] in
theorem endpointEntry_leaf (counter : EndpointCounter) (input : TableInput G) (T : Comparisons V k)
    (width sparseLimit : ℕ) (rows : EndpointRows V k) {U : Finset V} {ds : List (Demand V k)}
    (hv : validEndpoints U ds = true) (hs : ∀ d ∈ ds, d.2.1 = d.2.2) :
    endpointEntry counter input T width sparseLimit rows U ds = true := by
  have h : (ds.all fun d => decide (d.2.1 = d.2.2)) = true := by simpa [List.all_eq_true] using hs
  simp [endpointEntry, hv, h]

omit [NeZero k] in
theorem endpointEntry_split (counter : EndpointCounter) (input : TableInput G) (T : Comparisons V k)
    (width sparseLimit : ℕ) (rows : EndpointRows V k) {U : Finset V} {ds : List (Demand V k)}
    (hv : validEndpoints U ds = true) {children : Finset (Finset V)}
    (hMem : children ∈ T.inputSplits U) (hArity : children.card ≤ 2 * k + 1)
    (hJoin : tryEndpointJoin counter input rows ds children width sparseLimit = true) :
    endpointEntry counter input T width sparseLimit rows U ds = true := by
  simp only [endpointEntry, hv, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
  exact .inr ⟨children, hMem, hArity, hJoin⟩

def endpointCell (counter : EndpointCounter) (input : TableInput G) (T : Comparisons V k)
    (width sparseLimit : ℕ) (rows : EndpointRows V k) (U : Finset V) : EndpointRows V k :=
  (((demandLists input width U).filter (endpointEntry counter input T width sparseLimit rows U)).map
    fun ds => (U, ds.toFinset)).toFinset

/-- Positive entries for masks of cardinality below the current stage. All the factors
at a stage read the same completed rows of strictly smaller masks. -/
def endpointStages (counter : EndpointCounter) (input : TableInput G) (T : Comparisons V k)
    (width sparseLimit : ℕ) : ℕ → EndpointRows V k
  | 0 => ∅
  | m + 1 =>
    let rows := endpointStages counter input T width sparseLimit m
    rows ∪ ((T.cells.filter fun U => U.card = m).biUnion
      (endpointCell counter input T width sparseLimit rows))

theorem endpointStages_sound (counter : EndpointCounter) (hc : counter.Exact)
    (input : TableInput G) (T : Comparisons V k) (width sparseLimit m : ℕ) :
    ∀ A D, (A, D) ∈ endpointStages counter input T width sparseLimit m → G.Sem A D := by
  induction m with
  | zero => simp [endpointStages]
  | succ m ih =>
    intro A D h
    rw [endpointStages] at h
    rcases Finset.mem_union.mp h with h | h
    · exact ih A D h
    · obtain ⟨U, _, hU⟩ := Finset.mem_biUnion.mp h
      rw [endpointCell, List.mem_toFinset] at hU
      obtain ⟨ds, hDs, he⟩ := List.mem_map.mp hU
      have hEntry := (List.mem_filter.mp hDs).2
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp he
      exact endpointEntry_sound counter hc input T width sparseLimit _ U ds ih hEntry

omit [NeZero k] in
theorem endpointStages_monotone (counter : EndpointCounter) (input : TableInput G) (T : Comparisons V k)
    (width sparseLimit : ℕ) : Monotone (endpointStages counter input T width sparseLimit) := by
  apply monotone_nat_of_le_succ
  intro m row h
  rw [endpointStages]
  exact Finset.mem_union_left _ h

omit [NeZero k] in
theorem endpointStages_row (counter : EndpointCounter) (input : TableInput G) (T : Comparisons V k)
    (width sparseLimit : ℕ) {U : Finset V} {D : Finset (Demand V k)} {m : ℕ}
    (h : (U, D) ∈ endpointStages counter input T width sparseLimit m) :
    ∃ ds ∈ demandLists input width U, ds.toFinset = D ∧
      endpointEntry counter input T width sparseLimit
        (endpointStages counter input T width sparseLimit U.card) U ds = true := by
  induction m with
  | zero => simp [endpointStages] at h
  | succ m ih =>
    rw [endpointStages] at h
    rcases Finset.mem_union.mp h with h | h
    · exact ih h
    · obtain ⟨A, hA, hRow⟩ := Finset.mem_biUnion.mp h
      rw [endpointCell, List.mem_toFinset] at hRow
      obtain ⟨ds, hDs, he⟩ := List.mem_map.mp hRow
      obtain ⟨rfl, hD⟩ := Prod.ext_iff.mp he
      obtain ⟨hMem, hTrue⟩ := List.mem_filter.mp hDs
      have hCard := (Finset.mem_filter.mp hA).2
      exact ⟨ds, hMem, hD, by simpa only [hCard] using hTrue⟩

omit [NeZero k] in
private theorem endpointStages_insert (counter : EndpointCounter) (input : TableInput G) (T : Comparisons V k)
    (width sparseLimit : ℕ) {U : Finset V} {ds : List (Demand V k)}
    (hU : U ∈ T.cells) (hDs : ds ∈ demandLists input width U)
    (hEntry : endpointEntry counter input T width sparseLimit
      (endpointStages counter input T width sparseLimit U.card) U ds = true) :
    (U, ds.toFinset) ∈ endpointStages counter input T width sparseLimit (U.card + 1) := by
  rw [endpointStages]
  apply Finset.mem_union_right
  apply Finset.mem_biUnion.mpr
  exact ⟨U, by simp [hU], List.mem_toFinset.mpr (List.mem_map.mpr ⟨ds, List.mem_filter.mpr ⟨hDs, hEntry⟩, rfl⟩)⟩

theorem endpointStages_complete (counter : EndpointCounter) (hc : counter.Exact)
    (input : TableInput G) (T : Comparisons V k) (width sparseLimit : ℕ)
    (hW : widthBound k ≤ width) (hS : sparseCrossingBound k ≤ sparseLimit)
    {R : Fin k → List V} (hR : G.IsSolution R) {U : Finset V}
    (tree : PartitionTree (InputNode T R) (SingletonRuns R) (InputJoin T R) U) {m : ℕ}
    (hm : U.card < m) : (U, G.PiOf R U) ∈ endpointStages counter input T width sparseLimit m := by
  classical
  induction tree generalizing m with
  | leaf hne hNode hLeaf =>
    rename_i U
    obtain ⟨ds, hDs, hKey⟩ := demandLists_complete input (W := width) (U := U) (D := G.PiOf R U)
      (by rw [card_PiOf hR]; exact hNode.2.trans hW)
      (fun d hd => G.ends_PiM R (by rwa [← PiOf_val hR]))
    have hv := validEndpoints_of_sem (demandLists_spec input hDs).1 (hKey ▸ sem_PiOf hR U)
    have hs (d : Demand V k) (hd : d ∈ ds) : d.2.1 = d.2.2 := by
      obtain ⟨i, r, hr, rfl⟩ := (mem_PiOf hR).mp (hKey ▸ List.mem_toFinset.mpr hd)
      obtain ⟨v, rfl⟩ := hLeaf i r hr
      rfl
    have hEntry := endpointEntry_leaf counter input T width sparseLimit
      (endpointStages counter input T width sparseLimit U.card) hv hs
    have h := endpointStages_insert counter input T width sparseLimit hNode.1 hDs hEntry
    rw [hKey] at h
    exact endpointStages_monotone counter input T width sparseLimit hm h
  | split hNode hp hJoin sub ih =>
    rename_i U children
    obtain ⟨ds, hDs, hKey⟩ := demandLists_complete input (W := width) (U := U) (D := G.PiOf R U)
      (by rw [card_PiOf hR]; exact hNode.2.trans hW)
      (fun d hd => G.ends_PiM R (by rwa [← PiOf_val hR]))
    have hn := (demandLists_spec input hDs).1
    have hv := validEndpoints_of_sem hn (hKey ▸ sem_PiOf hR U)
    have hChild (A : Finset V) (hA : A ∈ children) :
        (A, G.PiOf R A) ∈ endpointStages counter input T width sparseLimit U.card :=
      ih A hA (Finset.card_lt_card (hp.child_proper A hA))
    have hYes := tryEndpointJoin_complete counter hc input _ hR hp hn hKey
      (fun A hA => ((sub A hA).node.2).trans hW) (hJoin.2.2.imp_right fun h => h.trans hS) hChild
    have hEntry := endpointEntry_split counter input T width sparseLimit _ hv hJoin.1 hJoin.2.1 hYes
    have h := endpointStages_insert counter input T width sparseLimit hNode.1 hDs hEntry
    rw [hKey] at h
    exact endpointStages_monotone counter input T width sparseLimit hm h

def endpointRoot (counter : EndpointCounter) (input : TableInput G) (T : Comparisons V k)
    (width sparseLimit : ℕ) : Bool :=
  let D := ((List.finRange k).map fun i => (i, G.s i, G.t i)).toFinset
  entryPresent (endpointStages counter input T width sparseLimit (input.vertices.length + 1))
    Finset.univ D

/-- The sparse hierarchy supplies all positive rows needed for the root. The counter
contract is an explicit hypothesis, so this theorem does not assign a running time to it. -/
theorem endpointRoot_correct (counter : EndpointCounter) (hc : counter.Exact)
    (input : TableInput G) (T : Comparisons V k) (hT : T.Correct (capped G))
    (width sparseLimit : ℕ) (hW : widthBound k ≤ width) (hS : sparseCrossingBound k ≤ sparseLimit) :
    endpointRoot counter input T width sparseLimit = true ↔ G.HasSolution := by
  have hRoot : ((List.finRange k).map fun i => (i, G.s i, G.t i)).toFinset = G.Pi0 := by
    ext d
    simp [Pi0]
  rw [endpointRoot, hRoot, entryPresent_spec, input.length_vertices]
  constructor
  · intro hm
    exact (G.sem_root_iff).mp (endpointStages_sound counter hc input T width sparseLimit _ _ _ hm)
  · rintro ⟨R, hR⟩
    obtain ⟨tree⟩ := input_sparse_hierarchy G T hT R hR
    have h := endpointStages_complete counter hc input T width sparseLimit hW hS hR tree
      (m := Fintype.card V + 1) (by simp)
    simpa only [PiOf_univ hR] using h

end DSPP.Sparse
