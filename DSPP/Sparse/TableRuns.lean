import DSPP.Sparse.TableWitness
import DSPP.Sparse.Cells

namespace DSPP.Sparse

open Instance Logarithmic

universe u

variable {V : Type u} [DecidableEq V] {k : ℕ}

/-- Restrict the chain induced by changing children to one child. A crossing may
change between two other children, which contributes nothing to this filter. -/
private theorem chainL_filter_aux (l : Fin k) (fallback : V) (c : V × V → Bool)
    (A : Finset V) (xs : List V) (x a : V) (ha : a ∈ A ↔ x ∈ A)
    (hc : ∀ u ∈ x :: xs, ∀ v ∈ x :: xs,
      (c (u, v) = false → (u ∈ A ↔ v ∈ A)) ∧ (c (u, v) = true → ¬(u ∈ A ∧ v ∈ A))) :
    childPieces A (chainL l a ((arcs (x :: xs)).filter c) ((x :: xs).getLastD fallback)) =
      if x ∈ A then ((pieces A (x :: xs)).map (dem l fallback)).modifyHead (setFst a)
      else (pieces A (x :: xs)).map (dem l fallback) := by
  induction xs generalizing x a with
  | nil =>
    by_cases hx : x ∈ A
    · simp [childPieces, chainL, arcs_singleton, hx, ha.mpr hx, pieces_singleton hx, dem, setFst]
    · rw [pieces_cons_of_not_mem _ hx, pieces_nil]
      simp [childPieces, chainL, arcs_singleton, hx, mt ha.mp hx]
  | cons y ys ih =>
    have hc' : ∀ u ∈ y :: ys, ∀ v ∈ y :: ys,
        (c (u, v) = false → (u ∈ A ↔ v ∈ A)) ∧ (c (u, v) = true → ¬(u ∈ A ∧ v ∈ A)) :=
      fun u hu v hv => hc u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)
    have hxy := hc x (by simp) y (by simp)
    have hlast : (x :: y :: ys).getLastD fallback = (y :: ys).getLastD fallback := by simp
    rw [arcs_cons_cons_l, List.filter_cons, hlast]
    cases h : c (x, y) with
    | false =>
      have hside := hxy.1 h
      simp only [Bool.false_eq_true, ite_false]
      rw [ih y a (ha.trans hside) hc']
      by_cases hx : x ∈ A
      · have hy := hside.mp hx
        obtain ⟨r, rest, hr, hr'⟩ := pieces_cons_cons_of_mem ys hx hy
        simp [hx, hy, hr, hr', dem, setFst]
      · have hy := mt hside.mpr hx
        simp [hx, hy, pieces_cons_of_not_mem _ hx]
    | true =>
      have hside := hxy.2 h
      simp only [ite_true, chainL, childPieces, List.filter_cons, decide_eq_true_eq]
      let ds := chainL l y ((arcs (y :: ys)).filter c) ((y :: ys).getLastD fallback)
      change (if a ∈ A then (l, a, x) :: childPieces A ds else childPieces A ds) = _
      by_cases hx : x ∈ A
      · have hy : y ∉ A := fun hy => hside ⟨hx, hy⟩
        simp only [ds, ha.mpr hx, ite_true, ih y y Iff.rfl hc', hy, ite_false,
          pieces_cons_cons_of_not_mem ys hx hy, hx, List.map_cons, List.modifyHead_cons]
        rfl
      · rw [pieces_cons_of_not_mem _ hx]
        simp only [ds, mt ha.mp hx, hx, ite_false, ih y y Iff.rfl hc']
        by_cases hy : y ∈ A
        · obtain ⟨r, rest, hr, -⟩ := pieces_cons_of_mem (U := A) ys hy
          simp [hy, hr, dem, setFst]
        · simp [hy]

theorem chainL_filter_pieces (l : Fin k) (fallback : V) (c : V × V → Bool)
    (A : Finset V) {p : List V} (hp : p ≠ [])
    (hc : ∀ u ∈ p, ∀ v ∈ p,
      (c (u, v) = false → (u ∈ A ↔ v ∈ A)) ∧ (c (u, v) = true → ¬(u ∈ A ∧ v ∈ A))) :
    childPieces A (chainL l (p.headD fallback) ((arcs p).filter c) (p.getLastD fallback)) =
      (pieces A p).map (dem l fallback) := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hp
  rw [List.headD_cons, chainL_filter_aux l fallback c A xs x x Iff.rfl hc]
  by_cases hx : x ∈ A
  · obtain ⟨r, rest, hr, -⟩ := pieces_cons_of_mem (U := A) xs hx
    simp [hx, hr, dem, setFst]
  · simp [hx]

theorem Partition.exists_child {U : Finset V} {children : Finset (Finset V)}
    (hp : Partition U children) {v : V} (hv : v ∈ U) : ∃ A ∈ children, v ∈ A := by
  simpa only [← hp.cover, Finset.mem_biUnion, id_eq] using hv

theorem Partition.same_child {U A B : Finset V} {children : Finset (Finset V)}
    (hp : Partition U children) (hA : A ∈ children) (hB : B ∈ children)
    {v : V} (ha : v ∈ A) (hb : v ∈ B) : A = B := by
  by_contra hn
  exact Finset.disjoint_left.mp (hp.disjoint hA hB hn) ha hb

theorem Partition.crossing_filter {U A : Finset V} {children : Finset (Finset V)}
    (hp : Partition U children) (hA : A ∈ children) {u v : V} (hu : u ∈ U) (hv : v ∈ U) :
    (¬crossChildren U children u v → (u ∈ A ↔ v ∈ A)) ∧
      (crossChildren U children u v → ¬(u ∈ A ∧ v ∈ A)) := by
  refine ⟨fun hn => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · obtain ⟨B, hB, hBv⟩ := hp.exists_child hv
    have hAB : A = B := Classical.byContradiction fun hne => hn ⟨hu, hv, A, hA, B, hB, hne, h, hBv⟩
    exact hAB ▸ hBv
  · obtain ⟨B, hB, hBu⟩ := hp.exists_child hu
    have hBA : B = A := Classical.byContradiction fun hne => hn ⟨hu, hv, B, hB, A, hA, hne, hBu, h⟩
    exact hBA ▸ hBu
  · rintro ⟨_, _, B, hB, C, hC, hBC, huB, hvC⟩ ⟨huA, hvA⟩
    exact hBC ((hp.same_child hB hA huB huA).trans (hp.same_child hA hC hvA hvC))

section Restriction

variable [Fintype V] [NeZero k] {G : Instance V k}

omit [Fintype V] [NeZero k] in
private theorem assignedArcs_flatMap (xs : Demand V k → List (V × V))
    {ds : List (Demand V k)} (hn : ds.Nodup) {d : Demand V k} (hd : d ∈ ds) :
    assignedArcs (ds.flatMap fun e => (xs e).map fun a => (a, e)) d = xs d := by
  have hl (e : Demand V k) (es : List (V × V)) :
      assignedArcs (es.map fun a => (a, e)) d = if e = d then es else [] := by
    by_cases h : e = d
    · subst e
      induction es with
      | nil => simp [assignedArcs]
      | cons a es ih => simp [assignedArcs] at ih ⊢
    · induction es with
      | nil => simp [assignedArcs, h]
      | cons a es ih => simp [assignedArcs, h] at ih ⊢
  induction ds with
  | nil => simp at hd
  | cons e ds ih =>
    rw [List.nodup_cons] at hn
    rw [List.flatMap_cons, assignedArcs, List.filterMap_append]
    change assignedArcs ((xs e).map fun a => (a, e)) d ++
      assignedArcs (ds.flatMap fun e => (xs e).map fun a => (a, e)) d = xs d
    rw [hl]
    rcases List.mem_cons.mp hd with rfl | hd
    · have hEmpty : assignedArcs (ds.flatMap fun e => (xs e).map fun a => (a, e)) d = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro a ha
        obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp (mem_assignedArcs.mp ha)
        obtain ⟨_, _, heq⟩ := List.mem_map.mp hm
        have he' : e = d := congrArg Prod.snd heq
        exact hn.1 (he' ▸ he)
      simp [hEmpty]
    · have hne : e ≠ d := fun he => hn.1 (he.symm ▸ hd)
      simp [hne, ih hn.2 hd]

omit [Fintype V] [NeZero k] in
private theorem allChains_endpoints {ds : List (Demand V k)} {code : List (ArcDemand V k)}
    {U : Finset V} (hd : ∀ d ∈ ds, d.2.1 ∈ U ∧ d.2.2 ∈ U)
    (he : ∀ e ∈ code, e.1.1 ∈ U ∧ e.1.2 ∈ U) :
    ∀ d ∈ allChains code ds, d.2.1 ∈ U ∧ d.2.2 ∈ U := by
  intro d hd'
  obtain ⟨e, he', hm⟩ := List.mem_flatMap.mp hd'
  have harc : ∀ a ∈ assignedArcs code e, a.1 ∈ U ∧ a.2 ∈ U :=
    fun a ha => he (a, e) (mem_assignedArcs.mp ha)
  have h (s t : V) (hs : s ∈ U) (ht : t ∈ U) (es : List (V × V))
      (ha : ∀ a ∈ es, a.1 ∈ U ∧ a.2 ∈ U) :
      ∀ δ ∈ chainL e.1 s es t, δ.2.1 ∈ U ∧ δ.2.2 ∈ U := by
    induction es generalizing s with
    | nil => simpa [chainL] using ⟨hs, ht⟩
    | cons a es ih =>
      intro δ hδ
      obtain ⟨h1, h2⟩ := ha a (by simp)
      rcases List.mem_cons.mp hδ with rfl | hm
      · exact ⟨hs, h1⟩
      · exact ih a.2 h2 (fun a ha' => ha a (List.mem_cons_of_mem _ ha')) δ hm
  exact h e.2.1 e.2.2 (hd e he').1 (hd e he').2 _ harc d hm

/-- Restriction of a solution uses its real crossing occurrences. The child lists retain
every demand of the restricted solution, with the original occurrence multiplicity. -/
theorem multiRestriction {R : Fin k → List V} (hR : G.IsSolution R)
    {U : Finset V} {children : Finset (Finset V)} (hp : Partition U children)
    {ds : List (Demand V k)} (hn : ds.Nodup) (hParent : ds.toFinset = G.PiOf R U) :
    ∃ code : List (ArcDemand V k),
      (∀ e ∈ code, e.2 ∈ ds ∧ crossChildren U children e.1.1 e.1.2 ∧
        G.inD e.2.1 e.1.1 e.1.2) ∧
      code.length = count (crossChildren U children) R ∧
      code.length + ds.length = (allChains code ds).length ∧
      (∀ d ∈ allChains code ds, d.2.1 ∈ U ∧ d.2.2 ∈ U) ∧
      ∀ A ∈ children, (childPieces A (allChains code ds) : Multiset (Demand V k)) = G.PiM R A := by
  classical
  let d0 := G.s 0
  let c : V × V → Bool := fun e => decide (crossChildren U children e.1 e.2)
  let piece (d : Demand V k) : List V :=
    if h : ∃ r ∈ pieces U (R d.1), dem d.1 d0 r = d then Classical.choose h else []
  have hPiece (d : Demand V k) (hd : d ∈ ds) :
      piece d ∈ pieces U (R d.1) ∧ dem d.1 d0 (piece d) = d := by
    have hmem : d ∈ G.PiOf R U := hParent ▸ List.mem_toFinset.mpr hd
    obtain ⟨i, r, hr, rfl⟩ := (mem_PiOf hR).mp hmem
    have h : ∃ r' ∈ pieces U (R (dem i d0 r).1), dem (dem i d0 r).1 d0 r' = dem i d0 r :=
      ⟨r, hr, rfl⟩
    simp only [piece, d0, dite_eq_left h]
    exact Classical.choose_spec h
  have hOfPiece (i : Fin k) (r : List V) (hr : r ∈ pieces U (R i)) :
      dem i d0 r ∈ ds ∧ piece (dem i d0 r) = r := by
    have hd := List.mem_toFinset.mp <| hParent ▸ (mem_PiOf hR).mpr ⟨i, r, hr, rfl⟩
    exact ⟨hd, (piece_eq_of_dem hR (hPiece _ hd).1 hr (hPiece _ hd).2).2⟩
  let arcList (d : Demand V k) := (arcs (piece d)).filter c
  let code := ds.flatMap fun d => (arcList d).map fun e => (e, d)
  have hAssign (d : Demand V k) (hd : d ∈ ds) : assignedArcs code d = arcList d :=
    assignedArcs_flatMap arcList hn hd
  have hLegal : ∀ e ∈ code, e.2 ∈ ds ∧ crossChildren U children e.1.1 e.1.2 ∧
      G.inD e.2.1 e.1.1 e.1.2 := by
    intro e he
    obtain ⟨d, hd, he'⟩ := List.mem_flatMap.mp he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he'
    obtain ⟨ha', hcut⟩ := List.mem_filter.mp ha
    exact ⟨hd, of_decide_eq_true hcut,
      rel_of_mem_arcs_chain (piece_props hR (hPiece _ hd).1).2.2.2.1 ha'⟩
  have hCoerce : (ds : Multiset (Demand V k)) = G.PiM R U := by
    have h := congrArg Finset.val hParent
    change (ds : Multiset (Demand V k)).dedup = (G.PiOf R U).val at h
    have hnd : (ds : Multiset (Demand V k)).Nodup := hn
    rwa [Multiset.dedup_eq_self.mpr hnd, PiOf_val hR] at h
  have hSumPieces (α : Type u) (f : Demand V k → List α) (g : Fin k → List V → List α)
      (hf : ∀ i r, r ∈ pieces U (R i) → f (dem i d0 r) = g i r) :
      ((ds.flatMap f : List α) : Multiset α) =
        ∑ i : Fin k, (((pieces U (R i)).flatMap (g i) : List α) : Multiset α) := by
    rw [← Multiset.coe_bind, hCoerce, PiM, sum_bind]
    apply Finset.sum_congr rfl
    intro i _
    change (Multiset.map (dem i d0) (pieces U (R i))).bind
      (fun a : Demand V k => (f a : Multiset α)) = _
    rw [Multiset.bind_map, Multiset.coe_bind]
    congr 1
    apply List.flatMap_congr
    exact hf i
  refine ⟨code, hLegal, ?_, ?_, ?_, ?_⟩
  · have h := congrArg Multiset.card (hSumPieces _ (fun d => (arcList d).map fun e => (e, d))
        (fun i r => ((arcs r).filter c).map fun e => (e, dem i d0 r))
        (fun i r hr => by simp [arcList, (hOfPiece i r hr).2]))
    change code.length = _ at h
    have hflat (i : Fin k) (ps : List (List V)) :
        (ps.flatMap (fun r => ((arcs r).filter c).map fun e => (e, dem i d0 r))).length =
          (ps.flatMap fun r => (arcs r).filter c).length := by
      induction ps with
      | nil => rfl
      | cons p ps ih => simp [ih]
    have hc (e : V × V) (he : c e = true) : e.1 ∈ U ∧ e.2 ∈ U :=
      ⟨(of_decide_eq_true he : crossChildren U children e.1 e.2).1,
        (of_decide_eq_true he : crossChildren U children e.1 e.2).2.1⟩
    simpa [Multiset.card_sum, hflat, ← filter_arcs_pieces c hc, count, countArcs,
      List.countP_eq_length_filter, c] using h
  · have hChain (i : Fin k) (s t : V) (es : List (V × V)) :
        (chainL i s es t).length = es.length + 1 := by
      induction es generalizing s with
      | nil => rfl
      | cons a es ih => simp [chainL, ih]
    have hLength (xs : List (Demand V k)) (hx : ∀ d ∈ xs, d ∈ ds) :
        (xs.flatMap fun d => (arcList d).map fun e => (e, d)).length + xs.length =
          (allChains code xs).length := by
      induction xs with
      | nil => rfl
      | cons d xs ih =>
        have h := ih (fun d hd => hx d (List.mem_cons_of_mem _ hd))
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
          allChains, subChain, hAssign d (hx d (by simp)), hChain] at h ⊢
        omega
    exact hLength ds (fun _ h => h)
  · exact allChains_endpoints (fun d hd => G.ends_PiM R (hCoerce ▸ Multiset.mem_coe.mpr hd))
      (fun e he => ⟨(hLegal e he).2.1.1, (hLegal e he).2.1.2.1⟩)
  · intro A hA
    have hchain (i : Fin k) (r : List V) (hr : r ∈ pieces U (R i)) :
        childPieces A (subChain code (dem i d0 r)) = (pieces A r).map (dem i d0) := by
      obtain ⟨hd, hEq⟩ := hOfPiece i r hr
      rw [subChain, hAssign _ hd]
      change childPieces A (chainL i (r.headD d0) ((arcs (piece (dem i d0 r))).filter c)
        (r.getLastD d0)) = _
      rw [hEq]
      obtain ⟨hNotNil, hMem, _⟩ := piece_props hR hr
      exact chainL_filter_pieces i d0 c A hNotNil (fun u hu v hv => by
        simpa [c] using hp.crossing_filter hA (hMem u hu) (hMem v hv))
    have hFilter : childPieces A (allChains code ds) =
        ds.flatMap (fun d => childPieces A (subChain code d)) := by
      rw [childPieces, allChains, List.filter_flatMap]
      rfl
    rw [hFilter, hSumPieces _ _ (fun i r => (pieces A r).map (dem i d0)) hchain, PiM]
    apply Finset.sum_congr rfl
    intro i _
    rw [← List.map_flatMap, flatMap_pieces (hp.child_proper A hA).subset]

end Restriction

end DSPP.Sparse
