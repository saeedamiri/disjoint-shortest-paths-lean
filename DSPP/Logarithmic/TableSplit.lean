import DSPP.Logarithmic.TableLeaf

namespace DSPP.Logarithmic

open Instance

variable {k : Nat} {V : Type*} [Fintype V] [DecidableEq V]
variable {G : Instance V k}

abbrev TableWitness (V : Type*) (k : Nat) := Demand V k → List V
abbrev TableLookup (V : Type*) (k : Nat) :=
  Finset V → Finset (Demand V k) → Option (TableWitness V k)

def crossesPartition (A B : Finset V) (e : V × V) : Bool :=
  decide (e.1 ∈ A ∧ e.2 ∈ B ∨ e.1 ∈ B ∧ e.2 ∈ A)

/-- A crossing tuple tags each arc with its parent demand. The subsequence for a
tag is in chain order. This encodes the orders and the allocation to chains together. -/
def taggedAlphabet (input : TableInput G) (ds : List (Demand V k)) : List (ArcDemand V k) :=
  ds.flatMap fun d => input.vertices.flatMap fun u => input.vertices.map fun v => ((u, v), d)

theorem mem_taggedAlphabet (input : TableInput G) (ds : List (Demand V k))
    (e : ArcDemand V k) : e ∈ taggedAlphabet input ds ↔ e.2 ∈ ds := by
  rcases e with ⟨⟨u, v⟩, d⟩
  simp [taggedAlphabet, input.vertices_complete]

theorem length_taggedAlphabet (input : TableInput G) (ds : List (Demand V k)) :
    (taggedAlphabet input ds).length = ds.length * Fintype.card V ^ 2 := by
  have h (xs : List V) (d : Demand V k) :
      (xs.flatMap fun u => input.vertices.map fun v => ((u, v), d)).length =
        xs.length * input.vertices.length := by
    induction xs with
    | nil => simp
    | cons u xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  induction ds with
  | nil => simp [taggedAlphabet]
  | cons d ds ih =>
    simp only [taggedAlphabet, List.flatMap_cons, List.length_append, h, input.length_vertices,
      List.length_cons, Nat.succ_mul]
    rw [← taggedAlphabet, ih, pow_two, Nat.add_comm]

def assignedArcs (code : List (ArcDemand V k)) (d : Demand V k) : List (V × V) :=
  code.filterMap fun e => if e.2 = d then some e.1 else none

omit [Fintype V] in
theorem mem_assignedArcs {code : List (ArcDemand V k)} {d : Demand V k} {e : V × V} :
    e ∈ assignedArcs code d ↔ (e, d) ∈ code := by
  simp only [assignedArcs, List.mem_filterMap]
  constructor
  · rintro ⟨⟨e', d'⟩, hmem, he⟩
    by_cases hd : d' = d
    · simp [hd] at he
      simpa [hd, he] using hmem
    · simp [hd] at he
  · intro hm
    exact ⟨(e, d), hm, by simp⟩

def subChain (code : List (ArcDemand V k)) (d : Demand V k) : List (Demand V k) :=
  chainL d.1 d.2.1 (assignedArcs code d) d.2.2

def allChains (code : List (ArcDemand V k)) (ds : List (Demand V k)) : List (Demand V k) :=
  ds.flatMap (subChain code)

def leftDemands (A : Finset V) (subs : List (Demand V k)) : Finset (Demand V k) :=
  (subs.filter fun d => decide (d.2.1 ∈ A)).toFinset

def rightDemands (A : Finset V) (subs : List (Demand V k)) : Finset (Demand V k) :=
  (subs.filter fun d => decide (d.2.1 ∉ A)).toFinset

def validCode (input : TableInput G) (A B : Finset V) (ds : List (Demand V k))
    (code : List (ArcDemand V k)) : Bool :=
  code.all (fun e => decide (e.2 ∈ ds) && crossesPartition A B e.1 && input.edge e.2.1 e.1.1 e.1.2) &&
    decide (allChains code ds).Nodup

theorem validCode_spec (input : TableInput G) (A B : Finset V) (ds : List (Demand V k))
    (code : List (ArcDemand V k)) :
    validCode input A B ds code = true ↔
      (∀ e ∈ code, (e.2 ∈ ds ∧ crossesPartition A B e.1 = true) ∧ G.inD e.2.1 e.1.1 e.1.2) ∧
      (allChains code ds).Nodup := by
  simp [validCode, List.all_eq_true, input.edge_spec, and_assoc]

def joinPaths (A : Finset V) (code : List (ArcDemand V k)) (RA RB : TableWitness V k) :
    TableWitness V k :=
  fun d => (subChain code d).flatMap (fun σ => if σ.2.1 ∈ A then RA σ else RB σ)

theorem joinPaths_sound [NeZero k] (input : TableInput G) {U A B : Finset V}
    {ds : List (Demand V k)} {code : List (ArcDemand V k)} {RA RB : TableWitness V k}
    (hpart : ProperPartition U A B) (hvalid : validCode input A B ds code = true)
    (hA : G.SemBy A (leftDemands A (allChains code ds)) RA)
    (hB : G.SemBy B (rightDemands A (allChains code ds)) RB) :
    G.SemBy U ds.toFinset (joinPaths A code RA RB) := by
  obtain ⟨_, _, hUnion, hDisj⟩ := hpart
  obtain ⟨hCode, hNodup⟩ := (validCode_spec input A B ds code).mp hvalid
  let Rs : TableWitness V k := fun d => if d.2.1 ∈ A then RA d else RB d
  have hmemA {σ : Demand V k} (hσ : σ ∈ allChains code ds) (h : σ.2.1 ∈ A) :
      σ ∈ leftDemands A (allChains code ds) := by simp [leftDemands, hσ, h]
  have hmemB {σ : Demand V k} (hσ : σ ∈ allChains code ds) (h : σ.2.1 ∉ A) :
      σ ∈ rightDemands A (allChains code ds) := by simp [rightDemands, hσ, h]
  have hPath (σ : Demand V k) (hσ : σ ∈ allChains code ds) : G.IsDemandPath U σ (Rs σ) := by
    by_cases h : σ.2.1 ∈ A
    · obtain ⟨ha, hb, hn, hm, hc⟩ := hA.1 σ (hmemA hσ h)
      simp only [Rs, h, ↓reduceIte]
      exact ⟨ha, hb, hn, fun v hv => hUnion ▸ Finset.mem_union_left _ (hm v hv), hc⟩
    · obtain ⟨ha, hb, hn, hm, hc⟩ := hB.1 σ (hmemB hσ h)
      simp only [Rs, h, ↓reduceIte]
      exact ⟨ha, hb, hn, fun v hv => hUnion ▸ Finset.mem_union_right _ (hm v hv), hc⟩
  have hDis (σ σ' : Demand V k) (hσ : σ ∈ allChains code ds) (hσ' : σ' ∈ allChains code ds)
      (hne : σ ≠ σ') : ∀ v ∈ Rs σ, v ∉ Rs σ' := by
    intro v hv hv'
    by_cases h : σ.2.1 ∈ A <;> by_cases h' : σ'.2.1 ∈ A <;>
      simp only [Rs, h, h', ↓reduceIte] at hv hv'
    · exact hA.2 _ (hmemA hσ h) _ (hmemA hσ' h') hne v hv hv'
    · exact Finset.disjoint_left.mp hDisj ((hA.1 _ (hmemA hσ h)).2.2.2.1 v hv)
        ((hB.1 _ (hmemB hσ' h')).2.2.2.1 v hv')
    · exact Finset.disjoint_left.mp hDisj ((hA.1 _ (hmemA hσ' h')).2.2.2.1 v hv')
        ((hB.1 _ (hmemB hσ h)).2.2.2.1 v hv)
    · exact hB.2 _ (hmemB hσ h) _ (hmemB hσ' h') hne v hv hv'
  have hsub {d σ : Demand V k} (hd : d ∈ ds.toFinset) (hσ : σ ∈ subChain code d) :
      σ ∈ allChains code ds := List.mem_flatMap.mpr ⟨d, List.mem_toFinset.mp hd, hσ⟩
  have hPair := List.pairwise_flatMap.mp hNodup |>.2
  refine ⟨?_, ?_⟩
  · intro d hd
    have hglue := flatten_chainL (G.inD d.1) d.1 Rs d.2.1 (assignedArcs code d) d.2.2
      (fun σ hσ => by
        obtain ⟨ha, hb, _, _, hc⟩ := hPath σ (hsub hd hσ)
        exact ⟨ha, hb, label_of_mem_chainL hσ ▸ hc⟩)
      (fun e he => (hCode (e, d) (mem_assignedArcs.mp he)).2)
    obtain ⟨ha, hb, hc⟩ := hglue
    change G.IsDemandPath U d ((subChain code d).flatMap Rs)
    rw [List.flatMap_def]
    refine ⟨ha, hb, ?_, ?_, hc⟩
    · have hnd := List.pairwise_flatMap.mp hNodup |>.1 d (List.mem_toFinset.mp hd)
      rw [List.nodup_flatten]
      refine ⟨?_, ?_⟩
      · intro path hp
        obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hp
        exact (hPath σ (hsub hd hσ)).2.2.1
      · rw [List.pairwise_map]
        exact hnd.imp_of_mem fun {σ σ'} hσ hσ' hne v hv hv' =>
          hDis σ σ' (hsub hd hσ) (hsub hd hσ') hne v hv hv'
    · intro v hv
      rw [← List.flatMap_def] at hv
      obtain ⟨σ, hσ, hvσ⟩ := List.mem_flatMap.mp hv
      exact (hPath σ (hsub hd hσ)).2.2.2.1 v hvσ
  · intro d hd d' hd' hne v hv hv'
    obtain ⟨σ, hσ, hvσ⟩ := List.mem_flatMap.mp hv
    obtain ⟨σ', hσ', hvσ'⟩ := List.mem_flatMap.mp hv'
    have hne' : σ ≠ σ' := by
      let : Std.Symm (fun d d' : Demand V k =>
          ∀ σ ∈ subChain code d, ∀ σ' ∈ subChain code d', σ ≠ σ') :=
        ⟨fun _ _ h a ha b hb => (h b hb a ha).symm⟩
      exact hPair.forall
        (List.mem_toFinset.mp hd) (List.mem_toFinset.mp hd') hne σ hσ σ' hσ'
    exact hDis σ σ' (hsub hd hσ) (hsub hd' hσ') hne' v hvσ hvσ'

/-- The child keys are determined by the chains. A successful lookup returns the
one stored witness for each required key. -/
def trySplit (input : TableInput G) (lookup : TableLookup V k) (U A B : Finset V)
    (ds : List (Demand V k)) (code : List (ArcDemand V k)) : Option (TableWitness V k) := do
  if decide (ProperPartition U A B) && validCode input A B ds code then
    let subs := allChains code ds
    let RA ← lookup A (leftDemands A subs)
    let RB ← lookup B (rightDemands A subs)
    return joinPaths A code RA RB
  else none

theorem trySplit_sound [NeZero k] (input : TableInput G) (lookup : TableLookup V k)
    (hlookup : ∀ U D R, lookup U D = some R → G.SemBy U D R)
    {U A B : Finset V} {ds : List (Demand V k)} {code : List (ArcDemand V k)}
    {R : TableWitness V k} (h : trySplit input lookup U A B ds code = some R) :
    G.SemBy U ds.toFinset R := by
  unfold trySplit at h
  split at h
  swap
  · contradiction
  rename_i hg
  rw [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨RA, hRA, RB, hRB, rfl⟩ :
      ∃ RA, lookup A (leftDemands A (allChains code ds)) = some RA ∧
        ∃ RB, lookup B (rightDemands A (allChains code ds)) = some RB ∧
          joinPaths A code RA RB = R := by
    simpa [Option.bind_eq_some_iff] using h
  exact joinPaths_sound input hg.1 hg.2 (hlookup _ _ _ hRA) (hlookup _ _ _ hRB)

theorem trySplit_complete (input : TableInput G) (lookup : TableLookup V k)
    {U A B : Finset V} {ds : List (Demand V k)} {code : List (ArcDemand V k)}
    (hpart : ProperPartition U A B) (hvalid : validCode input A B ds code = true)
    (hA : (lookup A (leftDemands A (allChains code ds))).isSome = true)
    (hB : (lookup B (rightDemands A (allChains code ds))).isSome = true) :
    (trySplit input lookup U A B ds code).isSome = true := by
  obtain ⟨RA, hRA⟩ := Option.isSome_iff_exists.mp hA
  obtain ⟨RB, hRB⟩ := Option.isSome_iff_exists.mp hB
  simp [trySplit, hpart, hvalid, hRA, hRB]

end DSPP.Logarithmic
