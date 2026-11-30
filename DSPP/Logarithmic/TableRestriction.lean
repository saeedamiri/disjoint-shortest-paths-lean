import DSPP.Logarithmic.TableSplit

namespace DSPP.Logarithmic

open Instance

variable {k : Nat} {V : Type*} [Fintype V] [DecidableEq V] {G : Instance V k}

private def tagged (arcsFor : Demand V k → List (V × V)) (ds : List (Demand V k)) :
    List (ArcDemand V k) :=
  ds.flatMap fun d => (arcsFor d).map fun e => (e, d)

omit [Fintype V] in
private theorem assignedArcs_tagged (arcsFor : Demand V k → List (V × V))
    {ds : List (Demand V k)} (hd : ds.Nodup) {d : Demand V k} (h : d ∈ ds) :
    assignedArcs (tagged arcsFor ds) d = arcsFor d := by
  have hnil (L : List (Demand V k)) (hn : d ∉ L) :
      assignedArcs (tagged arcsFor L) d = [] := by
    simp only [assignedArcs, tagged, List.filterMap_flatMap, List.filterMap_map, Function.comp_def]
    apply List.flatMap_eq_nil_iff.mpr
    intro d' hd'
    have hne : d' ≠ d := fun h => hn (h ▸ hd')
    simp [hne]
  induction ds with
  | nil => simp at h
  | cons d' ds ih =>
    simp only [tagged, List.flatMap_cons, assignedArcs, List.filterMap_append, List.filterMap_map,
      Function.comp_def]
    change ((arcsFor d').filterMap fun e => if d' = d then some e else none) ++
      assignedArcs (tagged arcsFor ds) d = _
    rcases List.mem_cons.mp h with rfl | ht
    · rw [hnil ds (List.nodup_cons.mp hd).1]
      simp
    · have hne : d' ≠ d := fun he => (List.nodup_cons.mp hd).1 (he ▸ ht)
      simp [hne, ih hd.of_cons ht]

omit [Fintype V] [DecidableEq V] in
private theorem length_chainL (i : Fin k) (a b : V) (es : List (V × V)) :
    (chainL i a es b).length = es.length + 1 := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih => simp [chainL, ih]

omit [Fintype V] in
private theorem length_tagged_add (arcsFor : Demand V k → List (V × V))
    (code : List (ArcDemand V k)) (ds : List (Demand V k))
    (hassign : ∀ d ∈ ds, assignedArcs code d = arcsFor d) :
    (tagged arcsFor ds).length + ds.length = (allChains code ds).length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have htail := ih (fun d' hd' => hassign d' (List.mem_cons_of_mem _ hd'))
    have hd := hassign d (by simp)
    simp only [tagged, allChains, List.flatMap_cons, List.length_cons, List.length_append,
      List.length_map] at htail ⊢
    simp only [subChain, hd, length_chainL]
    omega

variable [NeZero k]

theorem card_PiOf {P : Fin k → List V} (hP : G.IsSolution P) (U : Finset V) :
    (G.PiOf P U).card = numPieces P U := by
  change (G.PiOf P U).val.card = _
  rw [PiOf_val hP, card_PiM]

/-- If a parent has the solution's true demands, tagging its actual crossing arcs gives
a code of length at most the sum of the child piece counts. The chain test then asks for
exactly the two child entries induced by the solution. -/
theorem restriction (input : TableInput G) {P : Fin k → List V} (hP : G.IsSolution P)
    {U A B : Finset V} (hpart : ProperPartition U A B) {ds : List (Demand V k)}
    (hds : ds.Nodup) (hParent : ds.toFinset = G.PiOf P U) {W : Nat}
    (hWA : numPieces P A ≤ W) (hWB : numPieces P B ≤ W) :
    ∃ code ∈ boundedTuples (taggedAlphabet input ds) (2 * W),
      validCode input A B ds code = true ∧
      leftDemands A (allChains code ds) = G.PiOf P A ∧
      rightDemands A (allChains code ds) = G.PiOf P B := by
  classical
  obtain ⟨_, _, hUnion, hDisj⟩ := hpart
  have hA : A ⊆ U := fun v hv => hUnion ▸ Finset.mem_union_left B hv
  have hB : B ⊆ U := fun v hv => hUnion ▸ Finset.mem_union_right A hv
  have hsep : ∀ v ∈ A, v ∉ B := fun _ ha hb => Finset.disjoint_left.mp hDisj ha hb
  let d0 := G.s 0
  let pieceFor : Demand V k → List V := fun d =>
    if h : ∃ r ∈ pieces U (P d.1), dem d.1 d0 r = d then Classical.choose h else []
  have hpiece (d : Demand V k) (hd : d ∈ ds) :
      pieceFor d ∈ pieces U (P d.1) ∧ dem d.1 d0 (pieceFor d) = d := by
    have hmem : d ∈ G.PiOf P U := hParent ▸ List.mem_toFinset.mpr hd
    obtain ⟨i, r, hr, rfl⟩ := (mem_PiOf hP).mp hmem
    have h : ∃ r' ∈ pieces U (P (dem i d0 r).1), dem (dem i d0 r).1 d0 r' = dem i d0 r :=
      ⟨r, hr, rfl⟩
    simp only [d0] at h
    simp only [pieceFor, d0, dite_eq_left h]
    exact Classical.choose_spec h
  let arcsFor : Demand V k → List (V × V) := fun d =>
    (arcs (pieceFor d)).filter (crossesPartition A B)
  let code := tagged arcsFor ds
  have hassign (d : Demand V k) (hd : d ∈ ds) :
      assignedArcs code d = arcsFor d := assignedArcs_tagged arcsFor hds hd
  have hchain (i : Fin k) (r : List V) (hr : r ∈ pieces U (P i)) :
      (subChain code (dem i d0 r) : Multiset (Demand V k)) =
        (((pieces A r).map (dem i d0)) : Multiset _) +
        (((pieces B r).map (dem i d0)) : Multiset _) := by
    have hd : dem i d0 r ∈ ds := List.mem_toFinset.mp <| hParent ▸
      (mem_PiOf hP).mpr ⟨i, r, hr, rfl⟩
    have hp := hpiece _ hd
    have he : pieceFor (dem i d0 r) = r :=
      (piece_eq_of_dem hP hp.1 hr hp.2).2
    obtain ⟨hne, hm, _⟩ := piece_props hP hr
    have hArc : assignedArcs code (dem i d0 r) = (arcs r).filter (crossesPartition A B) := by
      rw [hassign _ hd]
      change (arcs (pieceFor (dem i d0 r))).filter (crossesPartition A B) = _
      rw [he]
    change (chainL i (r.headD d0) (assignedArcs code (dem i d0 r)) (r.getLastD d0) :
      Multiset (Demand V k)) = _
    rw [hArc]
    exact chainL_pieces i d0 (crossesPartition A B) hsep
      (fun _ _ _ _ => by simp [crossesPartition]) hne (fun v hv => Finset.mem_union.mp (hUnion ▸ hm v hv))
  have hCoerce : (ds : Multiset (Demand V k)) = G.PiM P U := by
    have hval := congrArg Finset.val hParent
    change (ds : Multiset (Demand V k)).dedup = (G.PiOf P U).val at hval
    have hnd : (ds : Multiset (Demand V k)).Nodup := hds
    rwa [Multiset.dedup_eq_self.mpr hnd, PiOf_val hP] at hval
  have hAll : (allChains code ds : Multiset (Demand V k)) = G.PiM P A + G.PiM P B := by
    change ((ds.flatMap (subChain code) : List (Demand V k)) : Multiset (Demand V k)) = _
    rw [← Multiset.coe_bind, hCoerce, PiM, sum_bind, PiM, PiM, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← flatMap_pieces hA (P i), ← flatMap_pieces hB (P i)]
    have aux : ∀ rs : List (List V), (∀ r ∈ rs, r ∈ pieces U (P i)) →
        ((rs.map (dem i d0)) : Multiset (Demand V k)).bind
            (fun d => (subChain code d : Multiset (Demand V k))) =
          (((rs.flatMap (pieces A)).map (dem i d0)) : Multiset (Demand V k)) +
          (((rs.flatMap (pieces B)).map (dem i d0)) : Multiset (Demand V k)) := by
      intro rs hrs
      induction rs with
      | nil => simp
      | cons r rs ih =>
        rw [List.map_cons, ← Multiset.cons_coe, Multiset.cons_bind,
          hchain i r (hrs r (by simp)), ih (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')),
          List.flatMap_cons, List.flatMap_cons, List.map_append, List.map_append,
          ← Multiset.coe_add, ← Multiset.coe_add]
        exact add_add_add_comm _ _ _ _
    exact aux _ fun _ hr => hr
  have hNodup : (allChains code ds).Nodup := by
    change (allChains code ds : Multiset (Demand V k)).Nodup
    rw [hAll]
    exact nodup_of_nodup_bind_demandEnds (nodup_ends hP hsep)
  have hLen : code.length ≤ 2 * W := by
    have hn := length_tagged_add arcsFor code ds hassign
    have hc := congrArg Multiset.card hAll
    rw [Multiset.card_add, card_PiM, card_PiM] at hc
    change (allChains code ds).length = _ at hc
    change code.length + ds.length = _ at hn
    omega
  have hTag (e : ArcDemand V k) (he : e ∈ code) :
      e.2 ∈ ds ∧ e.1 ∈ arcsFor e.2 := by
    obtain ⟨d, hd, h⟩ := List.mem_flatMap.mp he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
    exact ⟨hd, hf⟩
  refine ⟨code, mem_boundedTuples.mpr ⟨hLen, fun e he =>
    (mem_taggedAlphabet input ds e).mpr (hTag e he).1⟩, ?_, ?_, ?_⟩
  · apply (validCode_spec input A B ds code).mpr
    refine ⟨?_, hNodup⟩
    intro e he
    obtain ⟨hd, harc⟩ := hTag e he
    obtain ⟨hm, hc⟩ := List.mem_filter.mp harc
    exact ⟨⟨hd, hc⟩,
      rel_of_mem_arcs_chain (piece_props hP (hpiece _ hd).1).2.2.2.1 hm⟩
  · ext σ
    have hmem : σ ∈ allChains code ds ↔ σ ∈ G.PiM P A ∨ σ ∈ G.PiM P B := by
      rw [← Multiset.mem_coe, hAll, Multiset.mem_add]
    simp only [leftDemands, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, PiOf,
      Multiset.mem_toFinset, hmem]
    exact ⟨fun ⟨h, ha⟩ => h.elim id (fun hb => (hsep _ ha (G.ends_PiM P hb).1).elim),
      fun h => ⟨.inl h, (G.ends_PiM P h).1⟩⟩
  · ext σ
    have hmem : σ ∈ allChains code ds ↔ σ ∈ G.PiM P A ∨ σ ∈ G.PiM P B := by
      rw [← Multiset.mem_coe, hAll, Multiset.mem_add]
    simp only [rightDemands, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, PiOf,
      Multiset.mem_toFinset, hmem]
    exact ⟨fun ⟨h, ha⟩ => h.elim (fun hb => (ha (G.ends_PiM P hb).1).elim) id,
      fun h => ⟨.inr h, fun ha => hsep _ ha (G.ends_PiM P h).1⟩⟩

end DSPP.Logarithmic
