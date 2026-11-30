import DSPP.Sparse.TableFactors

namespace DSPP.Sparse

open Instance Logarithmic CrossingPattern

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k] {G : Instance V k}

/-- Test the abstract topology and make one exact counting query for each valid pattern.
Only the binary branch enumerates the product of its arc domains. -/
def tryEndpointJoin (counter : EndpointCounter) (input : TableInput G) (rows : EndpointRows V k)
    (ds : List (Demand V k)) (children : Finset (Finset V)) (width sparseLimit : ℕ) : Bool :=
  let cs := listedChildren input children
  let binary := children.card ≤ 2
  let limit := if binary then 2 * width else sparseLimit
  (CrossingPattern.enumerate ds cs limit).any fun p => p.check ds cs width &&
    let Q := p.query input rows ds cs
    decide (0 < if binary then EndpointCounter.direct Q else counter Q)

private theorem selectedCounter_pos (counter : EndpointCounter) (h : counter.Exact)
    (binary : Prop) [Decidable binary] {a b c : ℕ} (Q : EndpointQuery a b c) :
    (0 < if binary then EndpointCounter.direct Q else counter Q) ↔ ∃ z, Q.accepts z = true := by
  split_ifs with hb
  · exact EndpointCounter.pos_iff EndpointCounter.direct EndpointCounter.direct_exact Q
  · exact EndpointCounter.pos_iff counter h Q

theorem tryEndpointJoin_sound (counter : EndpointCounter) (hc : counter.Exact)
    (input : TableInput G) (rows : EndpointRows V k) (ds : List (Demand V k))
    {U : Finset V} {children : Finset (Finset V)} (hp : Partition U children) (width sparseLimit : ℕ)
    (hr : ∀ A D, (A, D) ∈ rows → G.Sem A D)
    (h : tryEndpointJoin counter input rows ds children width sparseLimit = true) : G.Sem U ds.toFinset := by
  let cs := listedChildren input children
  have hCs : cs.toFinset = children := listedChildren_keys input hp
  simp only [tryEndpointJoin, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨p, hpMem, hpCheck, hpCount⟩ := h
  obtain ⟨z, hz⟩ := (selectedCounter_pos counter hc (children.card ≤ 2) (p.query input rows ds cs)).mp hpCount
  have hFit := ((check_spec p ds cs width).mp hpCheck).2.1
  have hTags := (mem_enumerate.mp hpMem).2
  have hPorts (j : Fin p.length) : p[j].2.1 ∈ cs := (hTags _ (List.getElem_mem j.isLt)).2.1
  obtain ⟨hLegal, hKeys⟩ := (accepts_iff input rows p ds hp hCs z hPorts hFit).mp hz
  have hCover (d : Demand V k) (hd : d ∈ allChains (p.codeOf input z) ds) :
      ∃ A ∈ children, d.2.1 ∈ A := by
    rw [← templates_map] at hd
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hd
    obtain ⟨A, hA, he, _⟩ := hFit t ht
    exact ⟨A, hCs ▸ List.mem_toFinset.mpr hA, endChild_sound input p hLegal he⟩
  refine multiJoin_sound hp (nodup_of_childPieces hCover (fun A hA =>
    nodup_of_endpoints (validEndpoints_spec.mp (hKeys A hA).1).1)) ?_ ?_ ?_
  · intro e he
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
    exact ((legalArc_spec input p j (z j)).mp (hLegal j)).2.2
  · intro d hd
    obtain ⟨A, hA, hAd⟩ := hCover d hd
    exact (hp.child_proper A hA).subset hAd
  · intro A hA
    exact hr _ _ (hKeys A hA).2

omit [Fintype V] [NeZero k] in
private theorem childCover_length {children : Finset (Finset V)} {subs : List (Demand V k)}
    (hCover : ∀ d ∈ subs, ∃ A ∈ children, d.2.1 ∈ A) (width : ℕ)
    (hWidth : ∀ A ∈ children, (childPieces A subs).length ≤ width) :
    subs.length ≤ children.card * width := by
  let cs := children.toList
  have hSum := sum_filter_length_swap subs cs (fun d A => decide (d.2.1 ∈ A))
  have hLo : subs.length ≤ (subs.map (fun d => (cs.filter fun A => decide (d.2.1 ∈ A)).length)).sum := by
    clear hSum hWidth
    induction subs with
    | nil => simp
    | cons d subs ih =>
      obtain ⟨A, hA, hAd⟩ := hCover d (by simp)
      have h := ih (fun e he => hCover e (List.mem_cons_of_mem _ he))
      have h1 : A ∈ cs.filter (fun B => decide (d.2.1 ∈ B)) := by simp [cs, hA, hAd]
      have hpos := List.length_pos_of_mem h1
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have hHi : (cs.map (fun A => (childPieces A subs).length)).sum ≤ cs.length * width := by
    have hList (xs : List (Finset V)) (hx : ∀ A ∈ xs, A ∈ children) :
        (xs.map (fun A => (childPieces A subs).length)).sum ≤ xs.length * width := by
      induction xs with
      | nil => simp
      | cons A xs ih =>
        have h1 := hWidth A (hx A (by simp))
        have h2 := ih (fun B hB => hx B (List.mem_cons_of_mem _ hB))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        omega
    exact hList cs (fun A hA => Finset.mem_toList.mp hA)
  change (cs.map (fun A => (childPieces A subs).length)).sum = _ at hSum
  simpa [cs] using (hLo.trans (hSum.symm.le.trans hHi))

/-- Every crossing of the restricted solution occurs in a checked abstract pattern.
The binary limit comes from counting child pieces, while multiway uses the geometry bound. -/
theorem tryEndpointJoin_complete (counter : EndpointCounter) (hc : counter.Exact)
    (input : TableInput G) (rows : EndpointRows V k) {R : Fin k → List V} (hR : G.IsSolution R)
    {U : Finset V} {children : Finset (Finset V)} (hp : Partition U children)
    {ds : List (Demand V k)} (hn : ds.Nodup) (hDs : ds.toFinset = G.PiOf R U)
    {width sparseLimit : ℕ} (hWidth : ∀ A ∈ children, numPieces R A ≤ width)
    (hCross : children.card ≤ 2 ∨ count (crossChildren U children) R ≤ sparseLimit)
    (hRows : ∀ A ∈ children, (A, G.PiOf R A) ∈ rows) :
    tryEndpointJoin counter input rows ds children width sparseLimit = true := by
  classical
  obtain ⟨code, hCode, hLen, hChainLen, hEnds, hKeys⟩ := multiRestriction hR hp hn hDs
  let cs := listedChildren input children
  have hCs : cs.toFinset = children := listedChildren_keys input hp
  have hKeyLen (A : Finset V) (hA : A ∈ children) :
      (childPieces A (allChains code ds)).length = numPieces R A := by
    simpa [card_PiM] using congrArg Multiset.card (hKeys A hA)
  have hLimit : code.length ≤ if children.card ≤ 2 then 2 * width else sparseLimit := by
    split_ifs with h
    · have hSum := childCover_length (fun d hd => hp.exists_child (hEnds d hd).1) width
        (fun A hA => (hKeyLen A hA).le.trans (hWidth A hA))
      exact (Nat.le.intro hChainLen).trans (hSum.trans (Nat.mul_le_mul_right width h))
    · exact hLen ▸ hCross.resolve_left h
  let decorate (e : ArcDemand V k) : CrossingTag V k :=
    (e.2, (owner cs e.1.1).getD ∅, (owner cs e.1.2).getD ∅)
  let p : CrossingPattern V k := code.map decorate
  have hLength : p.length = code.length := by simp [p]
  have hDecorate (e : ArcDemand V k) (he : e ∈ code) :
      ∃ A ∈ children, ∃ B ∈ children, A ≠ B ∧ e.1.1 ∈ A ∧ e.1.2 ∈ B ∧ decorate e = (e.2, A, B) := by
    obtain ⟨_, _, A, hA, B, hB, hne, hAu, hBv⟩ := (hCode e he).2.1
    refine ⟨A, hA, B, hB, hne, hAu, hBv, ?_⟩
    simp [decorate, owner_eq_of_mem hp hCs hA hAu, owner_eq_of_mem hp hCs hB hBv]
  let e (j : Fin p.length) := code[Fin.cast hLength j]
  have hGet (j : Fin p.length) : p[j] = decorate (e j) := by
    change (code.map decorate)[j.val] = decorate code[(Fin.cast hLength j).val]
    simp only [List.getElem_map, Fin.val_cast]
  have hIn (j : Fin p.length) : e j ∈ code := List.getElem_mem (Fin.cast hLength j).isLt
  have hArc (j : Fin p.length) : ∃ a : Id input, arc input a = (e j).1 := by
    obtain ⟨a, ha⟩ := List.mem_iff_get.mp (mem_arcAlphabet input (e j).1)
    exact ⟨a, ha⟩
  let z (j : Fin p.length) : Id input := Classical.choose (hArc j)
  have hz (j : Fin p.length) : arc input (z j) = (e j).1 := Classical.choose_spec (hArc j)
  have hEq : p.codeOf input z = code := by
    have hElem (j : Fin p.length) : (arc input (z j), p[j].1) = e j := by
      rw [hz, hGet]
    simp only [codeOf, hElem, e, ← List.ofFn_eq_map]
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hLength
    · intro j h1 _
      rw [List.getElem_ofFn]
      rfl
  have hTag (t : CrossingTag V k) (ht : t ∈ p) :
      t.1 ∈ ds ∧ t.2.1 ∈ children ∧ t.2.2 ∈ children ∧ t.2.1 ≠ t.2.2 := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    obtain ⟨A, hA, B, hB, hAB, _, _, hE⟩ := hDecorate a ha
    rw [hE]
    exact ⟨(hCode a ha).1, hA, hB, hAB⟩
  have hLegal (j : Fin p.length) : legalArc input p j (z j) = true := by
    obtain ⟨A, _, B, _, _, hA, hB, he⟩ := hDecorate (e j) (hIn j)
    apply (legalArc_spec input p j (z j)).mpr
    rw [hGet, he, hz]
    exact ⟨hA, hB, (hCode (e j) (hIn j)).2.2⟩
  have hSide (v : End V p.length) (A : Finset V) (hA : A ∈ children)
      (hv : setEnd input z v ∈ A) : endChild cs p v = some A := by
    cases v with
    | fixed v => exact owner_eq_of_mem hp hCs hA hv
    | tail j =>
      have hB := (hTag p[j] (List.getElem_mem j.isLt)).2.1
      have hvB := ((legalArc_spec input p j (z j)).mp (hLegal j)).1
      exact congrArg some (hp.same_child hB hA hvB hv)
    | head j =>
      have hB := (hTag p[j] (List.getElem_mem j.isLt)).2.2.1
      have hvB := ((legalArc_spec input p j (z j)).mp (hLegal j)).2.1
      exact congrArg some (hp.same_child hB hA hvB hv)
  have hFit (t : Demand (End V p.length) k) (ht : t ∈ p.templates ds) :
      ∃ A ∈ cs, endChild cs p t.2.1 = some A ∧ endChild cs p t.2.2 = some A := by
    have hAll : interpret input z t ∈ allChains code ds := by
      rw [← hEq, ← templates_map]
      exact List.mem_map.mpr ⟨t, ht, rfl⟩
    obtain ⟨A, hA, hu⟩ := hp.exists_child (hEnds _ hAll).1
    have hm : interpret input z t ∈ G.PiM R A := hKeys A hA ▸
      Multiset.mem_coe.mpr (mem_childPieces.mpr ⟨hAll, hu⟩)
    exact ⟨A, List.mem_toFinset.mp (hCs ▸ hA), hSide _ A hA hu, hSide _ A hA ((G.ends_PiM R hm).2)⟩
  have hChild (A : Finset V) (hA : A ∈ children) :
      (childTemplates cs p ds A).map (interpret input z) = childPieces A (allChains code ds) := by
    rw [← hEq]
    exact childTemplates_map input p hLegal hp ds cs hCs hA
      (fun t ht => let ⟨B, hB, h1, _⟩ := hFit t ht; ⟨B, hB, h1⟩)
  have hCheck : p.check ds cs width = true := (check_spec p ds cs width).mpr
    ⟨fun t ht => (hTag t ht).2.2.2, hFit, fun A hA => by
      have hA' : A ∈ children := hCs ▸ List.mem_toFinset.mpr hA
      rw [← List.length_map (f := interpret input z), hChild A hA', hKeyLen A hA']
      exact hWidth A hA'⟩
  have hMem : p ∈ CrossingPattern.enumerate ds cs (if children.card ≤ 2 then 2 * width else sparseLimit) :=
    mem_enumerate.mpr ⟨hLength ▸ hLimit, fun t ht => by
      obtain ⟨hd, ha, hb, _⟩ := hTag t ht
      exact ⟨hd, List.mem_toFinset.mp (hCs ▸ ha), List.mem_toFinset.mp (hCs ▸ hb)⟩⟩
  have hCompatible : Compatible input rows p ds children z := by
    refine ⟨hLegal, fun A hA => ?_⟩
    simp only [hEq]
    have hN : (childPieces A (allChains code ds)).Nodup := by
      change (↑(childPieces A (allChains code ds)) : Multiset (Demand V k)).Nodup
      rw [hKeys A hA]
      exact nodup_PiM hR A
    have hKey : (childPieces A (allChains code ds)).toFinset = G.PiOf R A := by
      change (↑(childPieces A (allChains code ds)) : Multiset (Demand V k)).toFinset = _
      rw [hKeys A hA, PiOf]
    exact ⟨validEndpoints_of_sem hN (hKey ▸ sem_PiOf hR A), hKey ▸ hRows A hA⟩
  have hAccept := (accepts_iff input rows p ds hp hCs z
    (fun j => List.mem_toFinset.mp (hCs ▸ (hTag p[j] (List.getElem_mem j.isLt)).2.1)) hFit).mpr hCompatible
  simp only [tryEndpointJoin, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨p, hMem, hCheck, (selectedCounter_pos counter hc (children.card ≤ 2) _).mpr ⟨z, hAccept⟩⟩

end DSPP.Sparse
