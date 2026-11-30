import DSPP.Sparse.TablePattern
import DSPP.Sparse.TableRuns

namespace DSPP.Sparse

open Instance Logarithmic

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {G : Instance V k}

/-- A completed row records a positive entry with its mask and occurrence-checked key. -/
abbrev EndpointRows (V : Type*) (k : ℕ) := Finset (Finset V × Finset (Demand V k))

def entryPresent (rows : EndpointRows V k) (U : Finset V) (D : Finset (Demand V k)) : Bool :=
  decide ((U, D) ∈ rows)

omit [Fintype V] in
theorem entryPresent_spec (rows : EndpointRows V k) (U : Finset V) (D : Finset (Demand V k)) :
    entryPresent rows U D = true ↔ (U, D) ∈ rows := by simp [entryPresent]

/-- Read the child masks in the supplied vertex order. Disjointness guarantees that
the union around a vertex is either its one child or the empty mask. -/
def listedChildren (input : TableInput G) (children : Finset (Finset V)) : List (Finset V) :=
  dedupOn id (input.vertices.filterMap fun v =>
    let A := (children.filter fun B => v ∈ B).biUnion id
    if A.Nonempty then some A else none)

theorem listedChildren_nodup (input : TableInput G) (children : Finset (Finset V)) :
    (listedChildren input children).Nodup := by
  simpa [listedChildren] using nodup_map_dedupOn id
    (input.vertices.filterMap fun v =>
      let A := (children.filter fun B => v ∈ B).biUnion id
      if A.Nonempty then some A else none)

theorem listedChildren_keys (input : TableInput G) {U : Finset V} {children : Finset (Finset V)}
    (hp : Partition U children) : (listedChildren input children).toFinset = children := by
  have hOwner (v : V) {A : Finset V} (hA : A ∈ children) (hv : v ∈ A) :
      (children.filter fun B => v ∈ B).biUnion id = A := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
    exact ⟨fun ⟨B, ⟨hB, hvB⟩, hw⟩ => (hp.same_child hB hA hvB hv) ▸ hw,
      fun hw => ⟨A, ⟨hA, hv⟩, hw⟩⟩
  ext A
  have hDedup (xs : List (Finset V)) : A ∈ dedupOn id xs ↔ A ∈ xs := by
    simpa only [List.map_id] using mem_map_dedupOn id xs A
  rw [List.mem_toFinset]
  simp only [listedChildren, hDedup, List.mem_filterMap]
  constructor
  · rintro ⟨v, _, h⟩
    split at h
    · rename_i hn
      obtain ⟨w, hw⟩ := hn
      obtain ⟨B, hB, _⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨hB', hvB⟩ := Finset.mem_filter.mp hB
      rw [← Option.some.inj h, hOwner v hB' hvB]
      exact hB'
    · contradiction
  · intro hA
    obtain ⟨v, hv⟩ := hp.child_nonempty A hA
    exact ⟨v, input.vertices_complete v, by simp [hOwner v hA hv, hp.child_nonempty A hA]⟩

namespace CrossingPattern

/-- Ordered pairs give unique identifiers for the arcs of any one role. The role is part
of the crossing tag, so different roles sharing an ordered pair still use separate tests. -/
def arcAlphabet (input : TableInput G) : List (V × V) :=
  input.vertices.flatMap fun u => input.vertices.map fun v => (u, v)

theorem length_arcAlphabet (input : TableInput G) :
    (arcAlphabet input).length = Fintype.card V ^ 2 := by
  have h (xs : List V) : (xs.flatMap fun u => input.vertices.map fun v => (u, v)).length =
      xs.length * input.vertices.length := by
    induction xs with
    | nil => simp
    | cons u xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  simp [arcAlphabet, h, input.length_vertices, pow_two]

theorem mem_arcAlphabet (input : TableInput G) (e : V × V) : e ∈ arcAlphabet input := by
  rcases e with ⟨u, v⟩
  simp [arcAlphabet, List.mem_flatMap, List.mem_map, input.vertices_complete]

theorem nodup_arcAlphabet (input : TableInput G) : (arcAlphabet input).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_, ?_⟩
  · intro u _
    exact input.vertices_nodup.map (fun v w h => congrArg Prod.snd h)
  · exact input.vertices_nodup.imp fun {u w} h a ha b hb he => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
      exact h (congrArg Prod.fst he)

abbrev Id (input : TableInput G) := Fin (arcAlphabet input).length

def arc (input : TableInput G) (a : Id input) : V × V := (arcAlphabet input)[a]

def readEnd (input : TableInput G) {n : ℕ} (loc : Fin n → Option (Id input)) :
    End V n → Option V
  | .fixed v => some v
  | .tail j => (loc j).map fun a => (arc input a).1
  | .head j => (loc j).map fun a => (arc input a).2

def setEnd (input : TableInput G) {n : ℕ} (z : Fin n → Id input) : End V n → V
  | .fixed v => v
  | .tail j => (arc input (z j)).1
  | .head j => (arc input (z j)).2

def materialize (input : TableInput G) {n : ℕ} (loc : Fin n → Option (Id input))
    (t : Demand (End V n) k) : Option (Demand V k) := do
  let u ← readEnd input loc t.2.1
  let v ← readEnd input loc t.2.2
  return (t.1, u, v)

def interpret (input : TableInput G) {n : ℕ} (z : Fin n → Id input) (t : Demand (End V n) k) :
    Demand V k := (t.1, setEnd input z t.2.1, setEnd input z t.2.2)

def legalArc (input : TableInput G) (p : CrossingPattern V k) (j : Fin p.length)
    (a : Id input) : Bool :=
  decide ((arc input a).1 ∈ p[j].2.1 ∧ (arc input a).2 ∈ p[j].2.2) &&
    input.edge p[j].1.1 (arc input a).1 (arc input a).2

theorem legalArc_spec (input : TableInput G) (p : CrossingPattern V k) (j : Fin p.length) (a : Id input) :
    legalArc input p j a = true ↔ (arc input a).1 ∈ p[j].2.1 ∧ (arc input a).2 ∈ p[j].2.2 ∧
      G.inD p[j].1.1 (arc input a).1 (arc input a).2 := by
  simp [legalArc, input.edge_spec, and_assoc]

def childAccept (input : TableInput G) (rows : EndpointRows V k) (p : CrossingPattern V k)
    (ds : List (Demand V k)) (children : List (Finset V)) (A : Finset V)
    (loc : Fin p.length → Option (Id input)) : Bool :=
  (ports p A).all (fun j => (loc j).any (legalArc input p j)) &&
    match (childTemplates children p ds A).mapM (materialize input loc) with
    | none => false
    | some D => validEndpoints A D && entryPresent rows A D.toFinset

def query (input : TableInput G) (rows : EndpointRows V k) (p : CrossingPattern V k)
    (ds : List (Demand V k)) (children : List (Finset V)) :
    EndpointQuery children.length p.length (arcAlphabet input).length where
  ports a := ports p children[a]
  localAccept a := childAccept input rows p ds children children[a]

def codeOf (input : TableInput G) (p : CrossingPattern V k) (z : Fin p.length → Id input) :
    List (ArcDemand V k) :=
  (List.finRange p.length).map fun j => (arc input (z j), p[j].1)

private theorem chainL_map {X Y : Type*} (i : Fin k) (f : X → Y) (s t : X) (es : List (X × X)) :
    (chainL i s es t).map (fun d => (d.1, f d.2.1, f d.2.2)) =
      chainL i (f s) (es.map fun e => (f e.1, f e.2)) (f t) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => simp [chainL, ih]

theorem assignedArcs_codeOf (input : TableInput G) (p : CrossingPattern V k)
    (z : Fin p.length → Id input) (d : Demand V k) :
    assignedArcs (codeOf input p z) d = (positions p d).map (fun j => arc input (z j)) := by
  unfold assignedArcs codeOf positions
  generalize List.finRange p.length = js
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons, List.filterMap_cons, List.filter_cons]
    by_cases h : p[j].1 = d
    · simp only [h, ite_true, decide_true, ih, List.map_cons]
    · simp only [h, ite_false, decide_false, ih, Bool.false_eq_true]

theorem templates_map (input : TableInput G) (p : CrossingPattern V k)
    (z : Fin p.length → Id input) (ds : List (Demand V k)) :
    (p.templates ds).map (interpret input z) = allChains (codeOf input p z) ds := by
  simp only [templates, allChains, List.map_flatMap]
  apply List.flatMap_congr
  intro d _
  unfold subChain interpret
  rw [chainL_map, assignedArcs_codeOf, List.map_map]
  rfl

omit [Fintype V] in
theorem owner_some {children : List (Finset V)} {v : V} {A : Finset V}
    (h : owner children v = some A) : A ∈ children ∧ v ∈ A := by
  unfold owner at h
  exact ⟨List.mem_of_find?_eq_some h,
    of_decide_eq_true (List.find?_some (p := fun B => decide (v ∈ B)) h)⟩

omit [Fintype V] in
theorem owner_eq_of_mem {U : Finset V} {children : Finset (Finset V)}
    (hp : Partition U children) {cs : List (Finset V)} (he : cs.toFinset = children)
    {v : V} {A : Finset V} (hA : A ∈ children) (hv : v ∈ A) : owner cs v = some A := by
  have hA' : A ∈ cs := List.mem_toFinset.mp (he ▸ hA)
  cases h : owner cs v with
  | none => exact (List.find?_eq_none.mp h A hA' (decide_eq_true hv)).elim
  | some B =>
    have hB := owner_some h
    have heq : A = B := hp.same_child hA (he ▸ List.mem_toFinset.mpr hB.1) hv hB.2
    rw [heq]

theorem endChild_sound (input : TableInput G) (p : CrossingPattern V k)
    {z : Fin p.length → Id input} (hz : ∀ j, legalArc input p j (z j) = true)
    {cs : List (Finset V)} {A : Finset V} {e : End V p.length}
    (h : endChild cs p e = some A) : setEnd input z e ∈ A := by
  cases e with
  | fixed v => exact (owner_some h).2
  | tail j =>
    have he : p[j].2.1 = A := by simpa [endChild] using h
    exact he ▸ ((legalArc_spec input p j (z j)).mp (hz j)).1
  | head j =>
    have he : p[j].2.2 = A := by simpa [endChild] using h
    exact he ▸ ((legalArc_spec input p j (z j)).mp (hz j)).2.1

theorem childTemplates_map (input : TableInput G) (p : CrossingPattern V k)
    {z : Fin p.length → Id input} (hz : ∀ j, legalArc input p j (z j) = true)
    {U : Finset V} {children : Finset (Finset V)} (hp : Partition U children)
    (ds : List (Demand V k)) (cs : List (Finset V)) (he : cs.toFinset = children)
    {A : Finset V} (hA : A ∈ children)
    (hFit : ∀ t ∈ p.templates ds, ∃ B ∈ cs, endChild cs p t.2.1 = some B) :
    (childTemplates cs p ds A).map (interpret input z) = childPieces A (allChains (codeOf input p z) ds) := by
  rw [← templates_map, childPieces, List.filter_map]
  unfold childTemplates
  congr 1
  apply List.filter_congr
  intro t ht
  have hIff : endChild cs p t.2.1 = some A ↔ setEnd input z t.2.1 ∈ A := by
    refine ⟨endChild_sound input p hz, fun h => ?_⟩
    obtain ⟨B, hB, hEnd⟩ := hFit t ht
    exact (hp.same_child (he ▸ List.mem_toFinset.mpr hB) hA (endChild_sound input p hz hEnd) h) ▸ hEnd
  apply Bool.eq_iff_iff.mpr
  exact (decide_eq_true_eq.trans ((propext hIff).trans decide_eq_true_eq.symm)).to_iff

theorem childAccept_localSetting (input : TableInput G) (rows : EndpointRows V k)
    (p : CrossingPattern V k) (ds : List (Demand V k)) {cs : List (Finset V)}
    (a : Fin cs.length) (z : Fin p.length → Id input)
    (hFit : ∀ t ∈ p.templates ds,
      ∃ B ∈ cs, endChild cs p t.2.1 = some B ∧ endChild cs p t.2.2 = some B) :
    let D := (childTemplates cs p ds cs[a]).map (interpret input z)
    (query input rows p ds cs).localAccept a ((query input rows p ds cs).localSetting a z) = true ↔
      (∀ j ∈ ports p cs[a], legalArc input p j (z j) = true) ∧
        validEndpoints cs[a] D = true ∧ (cs[a], D.toFinset) ∈ rows := by
  let Q := query input rows p ds cs
  let loc := Q.localSetting a z
  have hLoc (j : Fin p.length) (hj : j ∈ ports p cs[a]) : loc j = some (z j) := by
    change (if j ∈ ports p cs[a] then some (z j) else none) = some (z j)
    rw [ite_eq_left hj]
  have hEnd (e : End V p.length) (he : endChild cs p e = some cs[a]) :
      readEnd input loc e = some (setEnd input z e) := by
    cases e with
    | fixed v => rfl
    | tail j =>
      have h : p[j].2.1 = cs[a] := by simpa [endChild] using he
      simp [readEnd, setEnd, hLoc j ((mem_ports p _ j).mpr (.inl h))]
    | head j =>
      have h : p[j].2.2 = cs[a] := by simpa [endChild] using he
      simp [readEnd, setEnd, hLoc j ((mem_ports p _ j).mpr (.inr h))]
  have hAll (t : Demand (End V p.length) k) (ht : t ∈ childTemplates cs p ds cs[a]) :
      materialize input loc t = some (interpret input z t) := by
    have hm : t ∈ p.templates ds ∧ endChild cs p t.2.1 = some cs[a] := by
      simpa [childTemplates] using ht
    obtain ⟨B, _, h1, h2⟩ := hFit t hm.1
    have he : B = cs[a] := Option.some.inj (h1.symm.trans hm.2)
    subst B
    simp [materialize, interpret, hEnd _ h1, hEnd _ h2]
  have hMap : (childTemplates cs p ds cs[a]).mapM (materialize input loc) =
      some ((childTemplates cs p ds cs[a]).map (interpret input z)) := by
    generalize childTemplates cs p ds cs[a] = ts at hAll ⊢
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      have hs := ih (fun t ht => hAll t (List.mem_cons_of_mem _ ht))
      simp [hAll t (by simp), hs]
  change childAccept input rows p ds cs cs[a] loc = true ↔ _
  simp only [childAccept, hMap, Bool.and_eq_true, List.all_eq_true, entryPresent_spec]
  exact and_congr_left fun _ => forall₂_congr fun j hj => by simp [hLoc j hj]

/-- Compatibility describes the ordinary arc assignment after decoding the symbolic
occurrences. Every required child key is looked up in the completed rows. -/
def Compatible (input : TableInput G) (rows : EndpointRows V k) (p : CrossingPattern V k)
    (ds : List (Demand V k)) (children : Finset (Finset V)) (z : Fin p.length → Id input) : Prop :=
  (∀ j, legalArc input p j (z j) = true) ∧
    ∀ A ∈ children, let D := childPieces A (allChains (codeOf input p z) ds)
      validEndpoints A D = true ∧ (A, D.toFinset) ∈ rows

theorem accepts_iff (input : TableInput G) (rows : EndpointRows V k)
    (p : CrossingPattern V k) (ds : List (Demand V k)) {cs : List (Finset V)}
    {U : Finset V} {children : Finset (Finset V)} (hp : Partition U children)
    (he : cs.toFinset = children) (z : Fin p.length → Id input)
    (hPorts : ∀ j : Fin p.length, p[j].2.1 ∈ cs)
    (hFit : ∀ t ∈ p.templates ds,
      ∃ B ∈ cs, endChild cs p t.2.1 = some B ∧ endChild cs p t.2.2 = some B) :
    (query input rows p ds cs).accepts z = true ↔ Compatible input rows p ds children z := by
  rw [EndpointQuery.accepts_spec]
  have hIndex {A : Finset V} (hA : A ∈ cs) : ∃ a : Fin cs.length, cs[a] = A := by
    obtain ⟨a, ha⟩ := List.mem_iff_get.mp hA
    exact ⟨a, ha⟩
  have hMatch (a : Fin cs.length) := childAccept_localSetting input rows p ds a z hFit
  constructor
  · intro h
    have hLegal (j : Fin p.length) : legalArc input p j (z j) = true := by
      obtain ⟨a, ha⟩ := hIndex (hPorts j)
      exact ((hMatch a).mp (h a)).1 j ((mem_ports p _ j).mpr (.inl ha.symm))
    refine ⟨hLegal, fun A hA => ?_⟩
    obtain ⟨a, ha⟩ := hIndex (List.mem_toFinset.mp (he ▸ hA))
    have hA' : cs[a] ∈ children := ha ▸ hA
    have hMap := childTemplates_map input p hLegal hp ds cs he hA'
      (fun t ht => let ⟨B, hB, h1, _⟩ := hFit t ht; ⟨B, hB, h1⟩)
    have hk := ((hMatch a).mp (h a)).2
    rw [hMap] at hk
    simpa only [ha] using hk
  · rintro ⟨hLegal, hD⟩ a
    have hA : cs[a] ∈ children := he ▸ List.mem_toFinset.mpr (List.getElem_mem a.isLt)
    apply (hMatch a).mpr
    refine ⟨fun j _ => hLegal j, ?_⟩
    rw [childTemplates_map input p hLegal hp ds cs he hA
      (fun t ht => let ⟨B, hB, h1, _⟩ := hFit t ht; ⟨B, hB, h1⟩)]
    exact hD _ hA

end CrossingPattern

end DSPP.Sparse
