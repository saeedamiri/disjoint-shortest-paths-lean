import DSPP.Logarithmic.TableRestriction

namespace DSPP.Logarithmic

open Instance

variable {k : Nat} {V : Type*} [Fintype V] [DecidableEq V] {G : Instance V k}

def demandLists (input : TableInput G) (W : Nat) (U : Finset V) : List (List (Demand V k)) :=
  dedupOn List.toFinset ((boundedTuples input.alphabet W).filter fun ds =>
    decide ds.Nodup && ds.all fun d => decide (d.2.1 ∈ U ∧ d.2.2 ∈ U))

theorem demandLists_spec (input : TableInput G) {W : Nat} {U : Finset V}
    {ds : List (Demand V k)} (h : ds ∈ demandLists input W U) :
    ds.Nodup ∧ ds.length ≤ W ∧ ∀ d ∈ ds, d.2.1 ∈ U ∧ d.2.2 ∈ U := by
  have hm := (dedupOn_sublist List.toFinset _).subset h
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hm
  exact ⟨hm.2.1, (mem_boundedTuples.mp hm.1).1, hm.2.2⟩

theorem demandLists_complete (input : TableInput G) {W : Nat} {U : Finset V}
    {D : Finset (Demand V k)} (hD : D.card ≤ W)
    (hU : ∀ d ∈ D, d.2.1 ∈ U ∧ d.2.2 ∈ U) :
    ∃ ds ∈ demandLists input W U, ds.toFinset = D := by
  classical
  have hgen : D.toList ∈ (boundedTuples input.alphabet W).filter (fun ds =>
      decide ds.Nodup && ds.all fun d => decide (d.2.1 ∈ U ∧ d.2.2 ∈ U)) := by
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Finset.nodup_toList, true_and]
    exact ⟨mem_boundedTuples.mpr ⟨by simpa using hD, fun d _ => input.mem_alphabet d⟩,
      fun d hd => hU d (Finset.mem_toList.mp hd)⟩
  apply List.mem_map.mp
  refine (mem_map_dedupOn List.toFinset _ D).2 (List.mem_map.mpr ⟨D.toList, hgen, ?_⟩)
  ext d
  simp

structure TableRow (V : Type*) (k : Nat) where
  cell : Finset V
  demands : Finset (Demand V k)
  paths : TableWitness V k

def readRows (rows : List (TableRow V k)) : TableLookup V k :=
  fun U D => (rows.find? fun e => decide (e.cell = U ∧ e.demands = D)).map TableRow.paths

omit [Fintype V] in
theorem readRows_some {rows : List (TableRow V k)} {U : Finset V} {D : Finset (Demand V k)}
    {R : TableWitness V k} (h : readRows rows U D = some R) :
    ∃ e ∈ rows, e.cell = U ∧ e.demands = D ∧ e.paths = R := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  have ht : decide (e.cell = U ∧ e.demands = D) = true :=
    List.find?_some (p := fun e : TableRow V k => decide (e.cell = U ∧ e.demands = D)) he
  obtain ⟨hU, hD⟩ := of_decide_eq_true ht
  exact ⟨e, List.mem_of_find?_eq_some he, hU, hD, rfl⟩

omit [Fintype V] in
theorem readRows_present {rows : List (TableRow V k)} {U : Finset V} {D : Finset (Demand V k)}
    (h : ∃ e ∈ rows, e.cell = U ∧ e.demands = D) : (readRows rows U D).isSome = true := by
  obtain ⟨e, hm, he⟩ := h
  unfold readRows
  rw [Option.isSome_map]
  cases hf : rows.find? (fun e => decide (e.cell = U ∧ e.demands = D)) with
  | none => exact False.elim (by simpa [he] using List.find?_eq_none.mp hf e hm)
  | some _ => rfl

/-- Materialize the recovered paths before using a witness in another row. -/
def storePaths (ds : List (Demand V k)) (R : TableWitness V k) : TableWitness V k :=
  let records := ds.map fun d => (d, R d)
  fun d => ((records.find? fun rec => decide (rec.1 = d)).map Prod.snd).getD []

omit [Fintype V] in
theorem storePaths_eq {ds : List (Demand V k)} {R : TableWitness V k}
    {d : Demand V k} (hd : d ∈ ds) : storePaths ds R d = R d := by
  unfold storePaths
  let records := ds.map fun d => (d, R d)
  change ((records.find? fun rec => decide (rec.1 = d)).map Prod.snd).getD [] = _
  cases hf : records.find? (fun rec => decide (rec.1 = d)) with
  | none =>
    have h := List.find?_eq_none.mp hf (d, R d) (List.mem_map.mpr ⟨d, hd, rfl⟩)
    simp at h
  | some rec =>
    have ht : decide (rec.1 = d) = true :=
      List.find?_some (p := fun rec : Demand V k × List V => decide (rec.1 = d)) hf
    have he := of_decide_eq_true ht
    obtain ⟨d', _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
    change d' = d at he
    subst d'
    rfl

def evaluateEntry (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (lookup : TableLookup V k) (U : Finset V) (ds : List (Demand V k)) :
    Option (TableWitness V k) :=
  match input.leaf U ds with
  | some r => some r
  | none =>
    let codes := boundedTuples (taggedAlphabet input ds) (2 * W)
    cells.findSome? fun A => cells.findSome? fun B =>
      if decide (ProperPartition U A B) then
        codes.findSome? (trySplit input lookup U A B ds)
      else none

variable [NeZero k]

theorem evaluateEntry_sound (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (lookup : TableLookup V k) (hlookup : ∀ U D R, lookup U D = some R → G.SemBy U D R)
    {U : Finset V} {ds : List (Demand V k)} {R : TableWitness V k}
    (h : evaluateEntry input W cells lookup U ds = some R) : G.SemBy U ds.toFinset R := by
  unfold evaluateEntry at h
  split at h
  · rename_i r he
    rw [Option.some.inj h] at he
    exact input.leaf_sound he
  · obtain ⟨A, _, hA⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨B, _, hB⟩ := List.exists_of_findSome?_eq_some hA
    split at hB
    · obtain ⟨code, _, hc⟩ := List.exists_of_findSome?_eq_some hB
      exact trySplit_sound input lookup hlookup hc
    · contradiction

theorem evaluateEntry_split (input : TableInput G) {W : Nat} {cells : List (Finset V)}
    {lookup : TableLookup V k} {P : Fin k → List V} (hP : G.IsSolution P)
    {U A B : Finset V} (hpart : ProperPartition U A B) (hA : A ∈ cells) (hB : B ∈ cells)
    {ds : List (Demand V k)} (hds : ds.Nodup) (hParent : ds.toFinset = G.PiOf P U)
    (hWA : numPieces P A ≤ W) (hWB : numPieces P B ≤ W)
    (hRA : (lookup A (G.PiOf P A)).isSome = true)
    (hRB : (lookup B (G.PiOf P B)).isSome = true) :
    (evaluateEntry input W cells lookup U ds).isSome = true := by
  unfold evaluateEntry
  split
  · rfl
  · obtain ⟨code, hc, hvalid, hLeft, hRight⟩ :=
      restriction input hP hpart hds hParent hWA hWB
    apply List.findSome?_isSome_iff.mpr
    refine ⟨A, hA, ?_⟩
    apply List.findSome?_isSome_iff.mpr
    refine ⟨B, hB, ?_⟩
    simp only [hpart, decide_true, ↓reduceIte]
    apply List.findSome?_isSome_iff.mpr
    refine ⟨code, hc, ?_⟩
    apply trySplit_complete input lookup hpart hvalid
    · rwa [hLeft]
    · rwa [hRight]

theorem evaluateEntry_leaf (input : TableInput G) {W : Nat} {cells : List (Finset V)}
    {lookup : TableLookup V k} {P : Fin k → List V} (hP : G.IsSolution P)
    {U : Finset V} (hclass : OneSolutionClass G P U)
    {ds : List (Demand V k)} (hds : ds.Nodup) (hParent : ds.toFinset = G.PiOf P U) :
    (evaluateEntry input W cells lookup U ds).isSome = true := by
  have hends (d : Demand V k) (hd : d ∈ ds) :
      (d.2.1 ∈ U ∧ ∃ i, d.2.1 ∈ P i) ∧ (d.2.2 ∈ U ∧ ∃ i, d.2.2 ∈ P i) := by
    obtain ⟨i, r, hr, rfl⟩ := (mem_PiOf hP).mp (hParent ▸ List.mem_toFinset.mpr hd)
    obtain ⟨hne, hu, _, _, hs⟩ := piece_props hP hr
    exact ⟨⟨hu _ (headD_mem hne _), i, hs _ (headD_mem hne _)⟩,
      ⟨hu _ (getLastD_mem hne _), i, hs _ (getLastD_mem hne _)⟩⟩
  have hleaf : (input.leaf U ds).isSome = true := by
    apply input.leaf_complete hds (hParent.symm ▸ sem_PiOf hP U)
    intro d hd d' hd'
    obtain ⟨h, hh⟩ := (hends d hd).1
    obtain ⟨⟨hs, hhs⟩, ht, hht⟩ := hends d' hd'
    exact ⟨hclass _ h _ hs hh hhs, hclass _ h _ ht hh hht⟩
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp hleaf
  simp [evaluateEntry, hR]

def evaluateCell (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (lookup : TableLookup V k) (U : Finset V) : List (TableRow V k) :=
  (demandLists input W U).filterMap fun ds =>
    (evaluateEntry input W cells lookup U ds).map fun R => ⟨U, ds.toFinset, storePaths ds R⟩

/-- Stage (m) contains the true entries for masks of cardinality strictly less than (m). -/
def earlier (input : TableInput G) (W : Nat) (cells : List (Finset V)) :
    Nat → List (TableRow V k)
  | 0 => []
  | m + 1 =>
    let old := earlier input W cells m
    old ++ (cells.filter fun U => decide (U.card = m)).flatMap
      (evaluateCell input W cells (readRows old))

theorem earlier_sound (input : TableInput G) (W : Nat) (cells : List (Finset V)) (m : Nat) :
    ∀ e ∈ earlier input W cells m, G.SemBy e.cell e.demands e.paths := by
  induction m with
  | zero => simp [earlier]
  | succ m ih =>
    intro e he
    simp only [earlier, List.mem_append, List.mem_flatMap] at he
    rcases he with hm | ⟨U, _, hU⟩
    · exact ih e hm
    · obtain ⟨ds, _, hd⟩ := List.mem_filterMap.mp hU
      obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp hd
      have hSem := evaluateEntry_sound input W cells (readRows (earlier input W cells m))
        (fun U D R hr => by
          obtain ⟨e, he, rfl, rfl, rfl⟩ := readRows_some hr
          exact ih _ he) hR
      refine ⟨?_, ?_⟩
      · intro δ hδ
        change G.IsDemandPath U δ (storePaths ds R δ)
        rw [storePaths_eq (List.mem_toFinset.mp hδ)]
        exact hSem.1 δ hδ
      · intro δ hδ δ' hδ'
        change δ ≠ δ' → ∀ v ∈ storePaths ds R δ, v ∉ storePaths ds R δ'
        rw [storePaths_eq (List.mem_toFinset.mp hδ), storePaths_eq (List.mem_toFinset.mp hδ')]
        exact hSem.2 δ hδ δ' hδ'

omit [NeZero k] in
theorem earlier_monotone (input : TableInput G) (W : Nat) (cells : List (Finset V))
    {m n : Nat} (h : m ≤ n) : earlier input W cells m ⊆ earlier input W cells n := by
  induction h with
  | refl => exact fun _ he => he
  | step h ih =>
    intro e he
    exact List.mem_append_left _ (ih he)

omit [NeZero k] in
theorem BoundedWitnessTree.mem_cells {P : Fin k → List V} {F : List (Finset V)}
    {W : Nat} {U : Finset V} (tree : BoundedWitnessTree G P F W U) : U ∈ F := by
  cases tree <;> assumption

theorem earlier_complete (input : TableInput G) {W : Nat} {cells : List (Finset V)}
    {P : Fin k → List V} (hP : G.IsSolution P) {U : Finset V}
    (tree : BoundedWitnessTree G P cells W U) {m : Nat} (hcard : U.card < m) :
    (readRows (earlier input W cells m) U (G.PiOf P U)).isSome = true := by
  have hStep (U : Finset V) (hU : U ∈ cells) (hWidth : numPieces P U ≤ W)
      (hEval : ∀ ds ∈ demandLists input W U, ds.toFinset = G.PiOf P U →
        (evaluateEntry input W cells (readRows (earlier input W cells U.card)) U ds).isSome = true)
      (n : Nat) (hn : U.card < n) :
      (readRows (earlier input W cells n) U (G.PiOf P U)).isSome = true := by
    obtain ⟨ds, hds, hKey⟩ := demandLists_complete input
      (W := W) (U := U) (D := G.PiOf P U) (by rwa [card_PiOf hP]) (fun δ hd =>
        G.ends_PiM P ((Multiset.mem_toFinset.mp hd) : δ ∈ G.PiM P U))
    obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (hEval ds hds hKey)
    apply readRows_present
    refine ⟨⟨U, ds.toFinset, storePaths ds R⟩, earlier_monotone input W cells hn ?_, rfl, hKey⟩
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨U, by simp [hU], ?_⟩
    refine List.mem_filterMap.mpr ⟨ds, hds, ?_⟩
    simp [hR]
  induction tree generalizing m with
  | @leaf U hU hWidth hc =>
    exact hStep U hU hWidth (fun ds hds hKey =>
      evaluateEntry_leaf input hP hc (demandLists_spec input hds).1 hKey) m hcard
  | @split U A B hU hWidth hpart treeA treeB ihA ihB =>
    apply hStep U hU hWidth _ m hcard
    intro ds hds hKey
    exact evaluateEntry_split input hP hpart treeA.mem_cells treeB.mem_cells
      (demandLists_spec input hds).1 hKey treeA.width treeB.width (ihA hpart.1) (ihB hpart.2.1)

/-- The root is queried against the table produced from the enumerated masks. -/
def solveTableAt (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (s t : Fin k → V) : Option (Fin k → List V) :=
  let rows := earlier input W cells (input.vertices.length + 1)
  let roots := ((List.finRange k).map fun i => (i, s i, t i)).toFinset
  (readRows rows Finset.univ roots).map (fun R i => R (i, s i, t i))

def solveTable (input : TableInput G) (W : Nat) (cells : List (Finset V)) :
    Option (Fin k → List V) :=
  solveTableAt input W cells G.s G.t

theorem solveTable_sound (input : TableInput G) {W : Nat} {cells : List (Finset V)}
    {P : Fin k → List V} (h : solveTable input W cells = some P) : G.IsSolution P := by
  have hRoots : ((List.finRange k).map fun i => (i, G.s i, G.t i)).toFinset = G.Pi0 := by
    ext δ
    simp [Instance.Pi0]
  unfold solveTable solveTableAt at h
  simp only [hRoots, Option.map_eq_some_iff] at h
  obtain ⟨R, hR, rfl⟩ := h
  obtain ⟨e, he, heU, heD, heP⟩ := readRows_some hR
  have hs := earlier_sound input W cells _ e he
  rw [heU, heD, heP] at hs
  exact G.semBy_root_isSolution hs

theorem solveTable_complete (input : TableInput G) {W : Nat} {cells : List (Finset V)}
    {P : Fin k → List V} (hP : G.IsSolution P)
    (tree : BoundedWitnessTree G P cells W Finset.univ) :
    (solveTable input W cells).isSome = true := by
  have hRoots : ((List.finRange k).map fun i => (i, G.s i, G.t i)).toFinset = G.Pi0 := by
    ext δ
    simp [Instance.Pi0]
  have h := earlier_complete input hP tree (m := Fintype.card V + 1) (by simp)
  rw [PiOf_univ hP] at h
  simpa [solveTable, solveTableAt, hRoots, input.length_vertices, Option.isSome_map] using h

/-- Geometry supplies a bounded witness tree for each solution. -/
theorem solveTable_correct (input : TableInput G) {W : Nat} {cells : List (Finset V)}
    (htree : ∀ P, G.IsSolution P → BoundedWitnessTree G P cells W Finset.univ) :
    (solveTable input W cells).isSome = true ↔ G.HasSolution := by
  constructor
  · intro h
    obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp h
    exact ⟨P, solveTable_sound input hP⟩
  · rintro ⟨P, hP⟩
    exact solveTable_complete input hP (htree P hP)

end DSPP.Logarithmic
