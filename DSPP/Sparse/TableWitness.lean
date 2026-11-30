import DSPP.Sparse.Tree
import DSPP.Logarithmic.TableRestriction

namespace DSPP.Sparse

open Instance Logarithmic

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {G : Instance V k}

/-- A singleton demand uses its endpoint once. Separate occurrences may not share vertices. -/
def endpointList (d : Demand V k) : List V :=
  if d.2.1 = d.2.2 then [d.2.1] else [d.2.1, d.2.2]

omit [Fintype V] in
theorem mem_endpointList (d : Demand V k) (v : V) :
    v ∈ endpointList d ↔ v = d.2.1 ∨ v = d.2.2 := by
  by_cases h : d.2.1 = d.2.2 <;> simp [endpointList, h]

omit [Fintype V] in
theorem coe_endpointList (d : Demand V k) : (endpointList d : Multiset V) = demandEnds d := by
  by_cases h : d.2.1 = d.2.2 <;> simp only [endpointList, demandEnds, h, ite_true, ite_false] <;> rfl

/-- This test checks occurrence-level validity before a list is used as a table key. -/
def validEndpoints (U : Finset V) (ds : List (Demand V k)) : Bool :=
  decide (ds.flatMap endpointList).Nodup &&
    ds.all fun d => decide (d.2.1 ∈ U ∧ d.2.2 ∈ U)

omit [Fintype V] in
theorem validEndpoints_spec {U : Finset V} {ds : List (Demand V k)} :
    validEndpoints U ds = true ↔
      (ds.flatMap endpointList).Nodup ∧ ∀ d ∈ ds, d.2.1 ∈ U ∧ d.2.2 ∈ U := by
  simp [validEndpoints, List.all_eq_true]

omit [Fintype V] in
theorem nodup_of_endpoints {ds : List (Demand V k)} (h : (ds.flatMap endpointList).Nodup) :
    ds.Nodup := by
  apply (List.pairwise_flatMap.mp h).2.imp
  intro d e hd he
  subst e
  exact hd _ ((mem_endpointList d _).mpr (Or.inl rfl))
    _ ((mem_endpointList d _).mpr (Or.inl rfl)) rfl

theorem singletonEntry_selected {U : Finset V} {ds : List (Demand V k)}
    (hv : validEndpoints U ds = true) (hs : ∀ d ∈ ds, d.2.1 = d.2.2) :
    G.SemBy U ds.toFinset (fun d => [d.2.1]) := by
  obtain ⟨hn, hu⟩ := validEndpoints_spec.mp hv
  refine ⟨?_, ?_⟩
  · intro d hd
    rw [List.mem_toFinset] at hd
    simp [IsDemandPath, hs d hd, (hu d hd).2]
  · intro d hd e he hne v hv he'
    rw [List.mem_toFinset] at hd he
    let : Std.Symm (fun d e : Demand V k => ∀ x ∈ endpointList d, ∀ y ∈ endpointList e, x ≠ y) :=
      ⟨fun _ _ h a ha b hb heq => h b hb a ha heq.symm⟩
    exact (List.pairwise_flatMap.mp hn).2.forall hd he hne v
      ((mem_endpointList d v).mpr (Or.inl (List.mem_singleton.mp hv)))
      v ((mem_endpointList e v).mpr (Or.inl (List.mem_singleton.mp he'))) rfl

theorem singletonEntry_sound {U : Finset V} {ds : List (Demand V k)}
    (hv : validEndpoints U ds = true) (hs : ∀ d ∈ ds, d.2.1 = d.2.2) :
    G.Sem U ds.toFinset :=
  ⟨_, singletonEntry_selected hv hs⟩

theorem validEndpoints_of_sem [NeZero k] {U : Finset V} {ds : List (Demand V k)}
    (hn : ds.Nodup) (hs : G.Sem U ds.toFinset) : validEndpoints U ds = true := by
  obtain ⟨R, hR, hDisj⟩ := (G.sem_iff_semBy U _).mp hs
  have hEnds (d : Demand V k) (hd : d ∈ ds) (v : V) (hv : v ∈ endpointList d) : v ∈ R d := by
    have h := hR d (List.mem_toFinset.mpr hd)
    rcases (mem_endpointList d v).mp hv with rfl | rfl
    · exact List.mem_of_head? h.1
    · exact List.mem_of_getLast? h.2.1
  apply validEndpoints_spec.mpr
  refine ⟨List.pairwise_flatMap.mpr ⟨?_, ?_⟩, fun d hd => ?_⟩
  · intro d _
    by_cases h : d.2.1 = d.2.2 <;> simp [endpointList, h]
  · exact hn.imp_of_mem fun {d e} hd he hne x hx y hy heq =>
      hDisj d (List.mem_toFinset.mpr hd) e (List.mem_toFinset.mpr he) hne x
        (hEnds d hd x hx) (heq ▸ hEnds e he y hy)
  · have h := (hR d (List.mem_toFinset.mpr hd)).2.2.2.1
    exact ⟨h _ (hEnds d hd _ ((mem_endpointList d _).mpr (.inl rfl))),
      h _ (hEnds d hd _ ((mem_endpointList d _).mpr (.inr rfl)))⟩

/-- The first endpoint places a piece in one child. Its second endpoint is checked by the
child entry; retaining the list makes duplicated occurrences detectable. -/
def childPieces (A : Finset V) (subs : List (Demand V k)) : List (Demand V k) :=
  subs.filter fun d => decide (d.2.1 ∈ A)

omit [Fintype V] in
theorem mem_childPieces {A : Finset V} {subs : List (Demand V k)} {d : Demand V k} :
    d ∈ childPieces A subs ↔ d ∈ subs ∧ d.2.1 ∈ A := by
  simp [childPieces]

omit [Fintype V] in
theorem nodup_of_childPieces {children : Finset (Finset V)} {subs : List (Demand V k)}
    (hc : ∀ d ∈ subs, ∃ A ∈ children, d.2.1 ∈ A)
    (hn : ∀ A ∈ children, (childPieces A subs).Nodup) : subs.Nodup := by
  induction subs with
  | nil => simp
  | cons d subs ih =>
    obtain ⟨A, hA, hAd⟩ := hc d (by simp)
    have h := hn A hA
    rw [List.nodup_cons]
    refine ⟨fun hd => ?_, ih (fun e he => hc e (List.mem_cons_of_mem _ he)) (fun B hB => ?_)⟩
    · have h' : (d :: childPieces A subs).Nodup := by simpa [childPieces, hAd] using h
      exact (List.nodup_cons.mp h').1 (mem_childPieces.mpr ⟨hd, hAd⟩)
    · exact (hn B hB).sublist (List.Sublist.filter _ (List.sublist_cons_self _ _))

/-- Glue the ordered subchains using a selected witness from each child. -/
theorem multiJoin_selected {U : Finset V} {children : Finset (Finset V)}
    {ds : List (Demand V k)} {code : List (ArcDemand V k)}
    (hp : Partition U children) (hn : (allChains code ds).Nodup)
    (hArc : ∀ e ∈ code, G.inD e.2.1 e.1.1 e.1.2)
    (R : Finset V → TableWitness V k) (Rs : TableWitness V k)
    (hR : ∀ A ∈ children, G.SemBy A (childPieces A (allChains code ds)).toFinset (R A))
    (hWhere : ∀ d ∈ allChains code ds,
      ∃ A ∈ children, d ∈ (childPieces A (allChains code ds)).toFinset ∧ Rs d = R A d) :
    G.SemBy U ds.toFinset (fun d => (subChain code d).flatMap Rs) := by
  have hPath (d : Demand V k) (hd : d ∈ allChains code ds) : G.IsDemandPath U d (Rs d) := by
    obtain ⟨A, hAc, hAd, he⟩ := hWhere d hd
    rw [he]
    obtain ⟨hx, hy, hn', hm, hc⟩ := (hR A hAc).1 d hAd
    exact ⟨hx, hy, hn', fun v hv => (hp.child_proper A hAc).subset (hm v hv), hc⟩
  have hDis (d e : Demand V k) (hd : d ∈ allChains code ds) (he : e ∈ allChains code ds)
      (hne : d ≠ e) : ∀ v ∈ Rs d, v ∉ Rs e := by
    obtain ⟨A, hAc, hAd, hdR⟩ := hWhere d hd
    obtain ⟨B, hBc, hBe, heR⟩ := hWhere e he
    rw [hdR, heR]
    by_cases h : A = B
    · subst B
      exact (hR A hAc).2 d hAd e hBe hne
    · intro v hv hv'
      exact Finset.disjoint_left.mp (hp.disjoint hAc hBc h)
        ((hR A hAc).1 d hAd |>.2.2.2.1 v hv) ((hR B hBc).1 e hBe |>.2.2.2.1 v hv')
  have hsub {d σ : Demand V k} (hd : d ∈ ds) (hσ : σ ∈ subChain code d) :
      σ ∈ allChains code ds := List.mem_flatMap.mpr ⟨d, hd, hσ⟩
  obtain ⟨hOne, hDistinct⟩ := List.pairwise_flatMap.mp hn
  refine ⟨?_, ?_⟩
  · intro d hd
    rw [List.mem_toFinset] at hd
    obtain ⟨ha, hb, hc⟩ := flatten_chainL (G.inD d.1) d.1 Rs d.2.1 (assignedArcs code d) d.2.2
      (fun σ hσ => by
        obtain ⟨hx, hy, _, _, h⟩ := hPath σ (hsub hd hσ)
        exact ⟨hx, hy, label_of_mem_chainL hσ ▸ h⟩)
      (fun e he => hArc (e, d) (mem_assignedArcs.mp he))
    refine ⟨ha, hb, ?_, ?_, hc⟩
    · change ((subChain code d).flatMap Rs).Nodup
      rw [List.flatMap_def, List.nodup_flatten]
      refine ⟨?_, ?_⟩
      · intro P hP
        obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hP
        exact (hPath σ (hsub hd hσ)).2.2.1
      · rw [List.pairwise_map]
        exact (hOne d hd).imp_of_mem fun {σ σ'} hσ hσ' => hDis σ σ' (hsub hd hσ) (hsub hd hσ')
    · intro v hv
      obtain ⟨σ, hσ, hv'⟩ := List.mem_flatMap.mp hv
      exact (hPath σ (hsub hd hσ)).2.2.2.1 v hv'
  · intro d hd e he hne v hv hv'
    rw [List.mem_toFinset] at hd he
    obtain ⟨σ, hσ, hvσ⟩ := List.mem_flatMap.mp hv
    obtain ⟨τ, hτ, hvτ⟩ := List.mem_flatMap.mp hv'
    let : Std.Symm (fun d e : Demand V k =>
        ∀ σ ∈ subChain code d, ∀ τ ∈ subChain code e, σ ≠ τ) :=
      ⟨fun _ _ h a ha b hb => (h b hb a ha).symm⟩
    exact hDis σ τ (hsub hd hσ) (hsub he hτ) (hDistinct.forall hd he hne σ hσ τ hτ) v hvσ hvτ

theorem multiJoin_sound [NeZero k] {U : Finset V} {children : Finset (Finset V)}
    {ds : List (Demand V k)} {code : List (ArcDemand V k)}
    (hp : Partition U children) (hn : (allChains code ds).Nodup)
    (hArc : ∀ e ∈ code, G.inD e.2.1 e.1.1 e.1.2)
    (hCover : ∀ d ∈ allChains code ds, d.2.1 ∈ U)
    (hChild : ∀ A ∈ children, G.Sem A (childPieces A (allChains code ds)).toFinset) :
    G.Sem U ds.toFinset := by
  classical
  have hA (d : Demand V k) (hd : d ∈ allChains code ds) :
      ∃ A ∈ children, d.2.1 ∈ A := by
    simpa only [← hp.cover, Finset.mem_biUnion, id_eq] using hCover d hd
  let R (A : Finset V) : TableWitness V k :=
    if h : A ∈ children then Classical.choose ((G.sem_iff_semBy A _).mp (hChild A h))
    else fun _ => []
  have hR (A : Finset V) (h : A ∈ children) :
      G.SemBy A (childPieces A (allChains code ds)).toFinset (R A) := by
    simpa only [R, dite_eq_left h] using Classical.choose_spec ((G.sem_iff_semBy A _).mp (hChild A h))
  let Rs (d : Demand V k) : List V :=
    if hd : d ∈ allChains code ds then R (Classical.choose (hA d hd)) d else []
  refine ⟨_, multiJoin_selected hp hn hArc R Rs hR (fun d hd => ?_)⟩
  have h := Classical.choose_spec (hA d hd)
  exact ⟨_, h.1, List.mem_toFinset.mpr (mem_childPieces.mpr ⟨hd, h.2⟩), by simp [Rs, hd]⟩

end DSPP.Sparse
