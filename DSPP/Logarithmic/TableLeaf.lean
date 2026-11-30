import DSPP.Logarithmic.TableSweep

open scoped List

namespace DSPP.Logarithmic

variable {k : Nat} [NeZero k] {V : Type*} [Fintype V] [DecidableEq V]
variable {G : Instance V k}

namespace TableInput

/-- The common ordered scan in the intersection of a cell and a point class. -/
def classScan (input : TableInput G) (U : Finset V) (c : V) : List V :=
  input.vertices.filter fun v => decide (v ∈ U) && input.same c v

omit [NeZero k] in
theorem mem_classScan (input : TableInput G) (U : Finset V) (c v : V) :
    v ∈ input.classScan U c ↔ v ∈ U ∧ G.SameClass c v := by
  simp [classScan, input.vertices_complete, input.same_spec]

def pathsByDemand (ds : List (Demand V k)) (P : Sweep.History ds.length V) :
    Demand V k → List V :=
  fun d => if h : ds.idxOf d < ds.length then P ⟨ds.idxOf d, h⟩ else []

omit [NeZero k] [Fintype V] in
theorem pathsByDemand_of_mem {ds : List (Demand V k)} {P : Sweep.History ds.length V}
    {d : Demand V k} (hd : d ∈ ds) :
    pathsByDemand ds P d = P ⟨ds.idxOf d, List.idxOf_lt_length_iff.mpr hd⟩ := by
  simp [pathsByDemand, List.idxOf_lt_length_iff.mpr hd]

/-- Select the source of the first demand to identify the common point class. -/
def leaf (input : TableInput G) (U : Finset V) :
    List (Demand V k) → Option (Demand V k → List V)
  | [] => some (fun _ => [])
  | d :: ds =>
    let demands := d :: ds
    let atIndex : Fin demands.length → Demand V k := fun i => demands[i]
    if demands.all (fun r => input.same d.2.1 r.2.1 && input.same d.2.1 r.2.2) then
      (Sweep.solve (fun j => input.edge (atIndex j).1)
        (fun j => (atIndex j).2.1) (fun j => (atIndex j).2.2)
        (input.classScan U d.2.1)).map (pathsByDemand demands)
    else none

omit [NeZero k] in
theorem leaf_sound (input : TableInput G) {U : Finset V} {ds : List (Demand V k)}
    {R : Demand V k → List V} (h : input.leaf U ds = some R) :
    G.SemBy U ds.toFinset R := by
  cases ds with
  | nil => simp [Instance.SemBy]
  | cons d ds =>
    let dl := d :: ds
    let atIndex : Fin dl.length → Demand V k := fun i => dl[i]
    change (if dl.all (fun r => input.same d.2.1 r.2.1 && input.same d.2.1 r.2.2) then
      (Sweep.solve (fun j => input.edge (atIndex j).1)
        (fun j => (atIndex j).2.1) (fun j => (atIndex j).2.2)
        (input.classScan U d.2.1)).map (pathsByDemand dl) else none) = some R at h
    split at h
    swap
    · contradiction
    obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hs, hm⟩ := Sweep.solve_sound
      (fun j : Fin dl.length => input.edge (atIndex j).1) (fun j => (atIndex j).2.1)
      (fun j => (atIndex j).2.2)
      (allowed := (· ∈ U)) (List.Nodup.filter _ input.vertices_nodup)
      (fun w hw => ((input.mem_classScan U d.2.1 w).mp hw).1) hP
    have hidx {δ : Demand V k} (hδ : δ ∈ dl) :
        atIndex ⟨dl.idxOf δ, List.idxOf_lt_length_iff.mpr hδ⟩ = δ :=
      List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hδ)
    refine ⟨?_, ?_⟩
    · intro δ hδ
      have hδ' : δ ∈ dl := List.mem_toFinset.mp hδ
      rw [pathsByDemand_of_mem hδ']
      let j : Fin dl.length := ⟨dl.idxOf δ, List.idxOf_lt_length_iff.mpr hδ'⟩
      obtain ⟨ha, hb, hd, he⟩ := hs.1 j
      change G.IsDemandPath U δ (P j)
      rw [← hidx hδ']
      exact ⟨ha, hb, hd, hm j, he.imp fun u v h => (input.edge_spec _ u v).mp h⟩
    · intro δ hδ δ' hδ' hn w hw hw'
      have he := List.mem_toFinset.mp hδ
      have he' := List.mem_toFinset.mp hδ'
      rw [pathsByDemand_of_mem he] at hw
      rw [pathsByDemand_of_mem he'] at hw'
      exact hs.2 _ _ (fun hh => hn ((hidx he).symm.trans ((congrArg atIndex hh).trans (hidx he'))))
        w hw hw'

omit [NeZero k] in
private theorem path_class {U : Finset V} {δ : Demand V k} {R : List V}
    (hR : G.IsDemandPath U δ R) {c : V}
    (hc : G.SameClass c δ.2.1) (hc' : G.SameClass c δ.2.2) :
    ∀ v ∈ R, G.SameClass c v := by
  obtain ⟨ha, hb, hn, _, he⟩ := hR
  have hne : R ≠ [] := by rintro rfl; simp at ha
  have hlen : 0 < R.length := (List.length_pos_iff).mpr hne
  have h0 : R[0] = δ.2.1 := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen] at ha
    exact Option.some.inj ha
  have hlast : R[R.length - 1]'(by omega) = δ.2.2 := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hb
    exact Option.some.inj hb
  intro v hv
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hv
  change R[i.val] = v at hi
  have hmain := G.lem_classpiece ⟨hne, he, hn⟩ (a := 0) (b := i.val) (c := R.length - 1)
    (Nat.zero_le _) (by have := i.isLt; omega) (by omega)
    (show G.SameClass (R[0]) (R[R.length - 1]'(by omega)) from by
      rw [h0, hlast]
      exact fun p q => (hc p q).symm.trans (hc' p q))
  exact fun p q => (hc p q).trans (by simpa [h0, hi] using hmain p q)

theorem leaf_complete (input : TableInput G) {U : Finset V} {ds : List (Demand V k)}
    (hd : ds.Nodup) (hS : G.Sem U ds.toFinset)
    (hclass : ∀ d ∈ ds, ∀ d' ∈ ds, G.SameClass d.2.1 d'.2.1 ∧ G.SameClass d.2.1 d'.2.2) :
    (input.leaf U ds).isSome = true := by
  cases ds with
  | nil => rfl
  | cons d ds =>
    obtain ⟨R, hR, hdR⟩ := hS
    let dl := d :: ds
    let atIndex : Fin dl.length → Demand V k := fun i => dl[i]
    let P : Sweep.History dl.length V := fun j => R (atIndex j)
    have hmem (i : Fin dl.length) : atIndex i ∈ dl := List.getElem_mem _
    have hcorrect (i : Fin dl.length) : G.IsDemandPath U (atIndex i) (P i) :=
      hR _ (List.mem_toFinset.mpr (hmem i))
    have hall : dl.all (fun r => input.same d.2.1 r.2.1 && input.same d.2.1 r.2.2) = true := by
      rw [List.all_eq_true]
      intro r hr
      obtain ⟨h1, h2⟩ := hclass d (by simp) r hr
      simp [(input.same_spec ..).2 h1, (input.same_spec ..).2 h2]
    have hP : Sweep.Complete
        (fun j => input.edge (atIndex j).1) (fun j => (atIndex j).2.1)
        (fun j => (atIndex j).2.2) P := by
      refine ⟨?_, ?_⟩
      · intro i
        obtain ⟨ha, hb, hn, _, he⟩ := hcorrect i
        exact ⟨ha, hb, hn, he.imp fun u v h => (input.edge_spec ..).2 h⟩
      · intro i j hij
        have hne : atIndex i ≠ atIndex j :=
          fun he => hij (Fin.ext ((List.Nodup.getElem_inj_iff hd).mp he))
        exact hdR _ (List.mem_toFinset.mpr (hmem i)) _ (List.mem_toFinset.mpr (hmem j)) hne
    have hscan := List.Nodup.filter (fun v => decide (v ∈ U) && input.same d.2.1 v)
      input.vertices_nodup
    have hsub (i : Fin dl.length) : P i <+ input.classScan U d.2.1 := by
      obtain ⟨_, _, hn, hm, he⟩ := hcorrect i
      obtain ⟨hc, hc'⟩ := hclass d (by simp) (atIndex i) (hmem i)
      have hs := path_class (hcorrect i) hc hc'
      have hsubset : P i ⊆ input.classScan U d.2.1 := fun v hv =>
        (input.mem_classScan U d.2.1 v).2 ⟨hm v hv, hs v hv⟩
      let r := fun u v => input.rank u < input.rank v
      have : Std.Antisymm r := ⟨fun _ _ h1 h2 => (lt_asymm h1 h2).elim⟩
      have : Trans r r r := ⟨fun h1 h2 => lt_trans h1 h2⟩
      have hchain := chain_strengthen (G.SameClass d.2.1) (G.inD (atIndex i).1) _ he hs
      apply List.sublist_of_subperm_of_pairwise (List.subperm_of_subset hn hsubset)
        (List.isChain_iff_pairwise.mp (hchain.imp fun u v h =>
          input.edge_order _ u v ((input.same_spec ..).2 fun a b =>
            (h.1 a b).symm.trans (h.2.1 a b)) ((input.edge_spec ..).2 h.2.2)))
      exact input.order.filter _
    have hw := Sweep.solve_complete _ _ _ hP hscan hsub
    simp only [dl] at hall
    simpa [leaf, hall, dl, atIndex, classScan] using hw

end TableInput

end DSPP.Logarithmic
