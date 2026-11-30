import DSPP.Logarithmic.Input

namespace DSPP.Logarithmic.ArcScan

variable {E W : Type*} [LinearOrder W] {n : ℕ}

/-- Indexed endpoint pairs occupy one cell each in a dense array. -/
def key (src tgt : E → Fin n) (e : E) : Fin (n * n) := finProdFinEquiv (src e, tgt e)

abbrev Table (E : Type*) (n : ℕ) := {a : Array (Option E) // a.size = n * n}

def empty : Table E n := ⟨Array.replicate (n * n) none, by simp⟩

def get (a : Table E n) (q : Fin (n * n)) : Option E :=
  a.val[q.val]'(a.property.symm ▸ q.isLt)

def set (a : Table E n) (q : Fin (n * n)) (e : E) : Table E n :=
  ⟨a.val.set q.val (some e) (a.property.symm ▸ q.isLt), by simp [a.property]⟩

@[simp] theorem get_empty (q : Fin (n * n)) : get (empty : Table E n) q = none := by
  simp [get, empty]

@[simp] theorem get_set_self (a : Table E n) (q : Fin (n * n)) (e : E) :
    get (set a q e) q = some e := by
  simp [get, set]

theorem get_set_other (a : Table E n) (q r : Fin (n * n)) (e : E) (h : q ≠ r) :
    get (set a r e) q = get a q := by
  exact Array.getElem_set_ne (a.property.symm ▸ r.isLt) (a.property.symm ▸ q.isLt)
    (fun hqr => h (Fin.ext hqr).symm)

variable (slot : E → Fin (n * n)) (weight : E → W)

/-- One lookup, at most one weight comparison and at most one write. A tie
keeps the representative that appeared first in the input list. -/
def insert (a : Table E n) (e : E) : Table E n :=
  match get a (slot e) with
  | none => set a (slot e) e
  | some d => if weight e < weight d then set a (slot e) e else a

def scan (L : List E) : Table E n := L.foldl (insert slot weight) empty

def lookup {V : Type*} (index : V ≃ Fin n) (a : Table E n) (u v : V) : Option E :=
  get a (finProdFinEquiv (index u, index v))

/-- A cell is either empty exactly when the key is absent, or stores a
minimum-weight input label attaining that key. -/
def IsMinimum (L : List E) (q : Fin (n * n)) : Option E → Prop
  | none => ∀ e ∈ L, slot e ≠ q
  | some d => d ∈ L ∧ slot d = q ∧ ∀ e ∈ L, slot e = q → weight d ≤ weight e

private theorem insert_correct {L : List E} {a : Table E n}
    (h : ∀ q, IsMinimum slot weight L q (get a q)) (e : E) (q : Fin (n * n)) :
    IsMinimum slot weight (e :: L) q (get (insert slot weight a e) q) := by
  by_cases hq : slot e = q
  · subst q
    have ha := h (slot e)
    unfold insert
    split
    · rename_i hd
      rw [get_set_self]
      rw [hd] at ha
      refine ⟨by simp, rfl, fun f hf hfe => ?_⟩
      rcases List.mem_cons.mp hf with rfl | hf
      · exact le_rfl
      · exact (ha f hf hfe).elim
    · rename_i d hd
      rw [hd] at ha
      obtain ⟨hdL, hds, hmin⟩ := ha
      split_ifs with he
      · rw [get_set_self]
        refine ⟨by simp, rfl, fun f hf hfs => ?_⟩
        rcases List.mem_cons.mp hf with rfl | hf
        · exact le_rfl
        · exact he.le.trans (hmin f hf hfs)
      · rw [hd]
        exact ⟨List.mem_cons_of_mem _ hdL, hds, fun f hf hfs =>
          (List.mem_cons.mp hf).elim (fun hh => hh.symm ▸ le_of_not_gt he) (fun hf => hmin f hf hfs)⟩
  · have hget : get (insert slot weight a e) q = get a q := by
      unfold insert
      split
      · exact get_set_other a q (slot e) e (Ne.symm hq)
      · split_ifs
        · exact get_set_other a q (slot e) e (Ne.symm hq)
        · rfl
    rw [hget]
    have ha := h q
    cases hcell : get a q with
    | none =>
      rw [hcell] at ha
      exact fun f hf => (List.mem_cons.mp hf).elim (fun he => he.symm ▸ hq) (fun hf => ha f hf)
    | some d =>
      rw [hcell] at ha
      obtain ⟨hd, hds, hmin⟩ := ha
      refine ⟨List.mem_cons_of_mem _ hd, hds, fun f hf hfs => ?_⟩
      rcases List.mem_cons.mp hf with rfl | hf
      · exact (hq hfs).elim
      · exact hmin f hf hfs

private theorem foldl_correct (todo done : List E) (a : Table E n)
    (h : ∀ q, IsMinimum slot weight done q (get a q)) (q : Fin (n * n)) :
    IsMinimum slot weight (todo.reverse ++ done) q (get (todo.foldl (insert slot weight) a) q) := by
  induction todo generalizing done a with
  | nil => simpa using h q
  | cons e todo ih =>
    simpa [List.reverse_cons, List.append_assoc] using
      ih (e :: done) (insert slot weight a e) (insert_correct slot weight h e)

theorem scan_correct (L : List E) (q : Fin (n * n)) :
    IsMinimum slot weight L q (get (scan slot weight L) q) := by
  have hc := foldl_correct slot weight L [] empty (fun q => by simp [IsMinimum]) q
  change IsMinimum slot weight (L.reverse ++ []) q (get (scan slot weight L) q) at hc
  cases h : get (scan slot weight L) q <;> simpa [h, IsMinimum] using hc

/-- The dense scan computes the arc-existence and minimum-length data in
`simpleInst`. The witness label is available in the same cell. -/
theorem lookup_minLen {V : Type*} [Fintype V] [DecidableEq V] [Fintype E] (index : V ≃ Fin n)
    (src tgt : E → V) (len : E → ℝ) (L : List E) (hall : ∀ e, e ∈ L) (u v : V) :
    let q := finProdFinEquiv (index u, index v)
    let slot := key (index ∘ src) (index ∘ tgt)
    match get (scan slot len L) q with
    | none => ¬ ∃ e, src e = u ∧ tgt e = v
    | some d => src d = u ∧ tgt d = v ∧ len d = minLen src tgt len u v := by
  classical
  let q : Fin (n * n) := finProdFinEquiv (index u, index v)
  let slot : E → Fin (n * n) := key (index ∘ src) (index ∘ tgt)
  change match get (scan slot len L) q with
    | none => ¬ ∃ e, src e = u ∧ tgt e = v
    | some d => src d = u ∧ tgt d = v ∧ len d = minLen src tgt len u v
  have hkey (e : E) : slot e = q ↔ src e = u ∧ tgt e = v := by
    simp [slot, key, q, Prod.mk.injEq]
  have hm := scan_correct slot len L q
  cases h : get (scan slot len L) q with
  | none =>
    rw [h] at hm
    rintro ⟨e, he⟩
    exact hm e (hall e) ((hkey e).mpr he)
  | some d =>
    rw [h] at hm
    obtain ⟨-, hslot, hleast⟩ := hm
    obtain ⟨hs, ht⟩ := (hkey d).mp hslot
    obtain ⟨e, he₁, he₂, he₃⟩ := exists_minLen src tgt len ⟨d, hs, ht⟩
    refine ⟨hs, ht, le_antisymm ?_ ?_⟩
    · rw [← he₃]
      exact hleast e (hall e) ((hkey e).mpr ⟨he₁, he₂⟩)
    · rw [← hs, ← ht]
      exact minLen_le src tgt len

theorem lookup_retainedLabel {V : Type*} [Fintype V] [DecidableEq V] [Fintype E] (index : V ≃ Fin n)
    (src tgt : E → V) (len : E → ℝ) (L : List E) (hall : ∀ e, e ∈ L) (u v : V)
    (harc : ∃ e, src e = u ∧ tgt e = v) :
    let a := scan (key (index ∘ src) (index ∘ tgt)) len L
    ∃ e, lookup index a u v = some e ∧ src e = u ∧ tgt e = v ∧ len e = minLen src tgt len u v := by
  dsimp only
  have h := lookup_minLen index src tgt len L hall u v
  change match lookup index (scan (key (index ∘ src) (index ∘ tgt)) len L) u v with
    | none => ¬ ∃ e, src e = u ∧ tgt e = v
    | some d => src d = u ∧ tgt d = v ∧ len d = minLen src tgt len u v at h
  split at h
  · exact (h harc).elim
  · rename_i e he
    exact ⟨e, he, h⟩

/-- The number of loop visits in the dense table initialization and input
arc scan. At unit-cost indexing each visit has constant work. -/
def scanVisits (n : ℕ) (L : List E) : ℕ := n * n + L.length

theorem augmented_scan_visits {V : Type*} {k : ℕ} [Fintype V]
    (L : List (DirectedInput.Arc E k)) [Fintype E]
    (h : L.Nodup) (hall : ∀ e, e ∈ L) :
    scanVisits (Fintype.card (DirectedInput.Vertex V k)) L =
      (Fintype.card V + 2 * DirectedInput.pairCount k)^2 +
        (Fintype.card E + 2 * k + (2 - k)) := by
  have hcard : L.length = Fintype.card (DirectedInput.Arc E k) := by
    classical
    have hu : L.toFinset = Finset.univ := Finset.eq_univ_of_forall (by simpa using hall)
    rw [← Finset.card_univ, ← hu, List.toFinset_card_of_nodup h]
  rw [scanVisits, hcard, DirectedInput.card_vertex, DirectedInput.card_arc, pow_two]

section Recovery

variable {V : Type*} {k : ℕ} [Fintype V] [DecidableEq V] [Fintype E]
variable (src tgt : E → V) (len : E → ℝ) (hpos : ∀ e, 0 < len e)
variable (s t : Fin k → V) (hinj : Function.Injective (Sum.elim s t)) (hk : 2 ≤ k)

/-- Read one retained label for each consecutive pair on a vertex path. -/
def readSteps (pick : V → V → Option E) : V → List V → List (E × V)
  | _, [] => []
  | a, b :: R => match pick a b with
    | none => []
    | some e => (e, b) :: readSteps pick b R

theorem readSteps_path (pick : V → V → Option E)
    (hpick : ∀ a b, a ≠ b → (∃ e, src e = a ∧ tgt e = b) →
      ∃ e, pick a b = some e ∧ src e = a ∧ tgt e = b ∧ len e = minLen src tgt len a b)
    {R : List V} {a b : V} (hR : (simpleInst src tgt len hpos s t hinj hk).IsPath R a b) :
    (MGraph.ofArcs src tgt len hpos).IsPath a (readSteps pick a R.tail) b ∧
      MGraph.verts a (readSteps pick a R.tail) = R ∧
      (MGraph.ofArcs src tgt len hpos).mlen (readSteps pick a R.tail) =
        (simpleInst src tgt len hpos s t hinj hk).wlen R := by
  let G := simpleInst src tgt len hpos s t hinj hk
  let M := MGraph.ofArcs src tgt len hpos
  change G.IsPath R a b at hR
  change M.IsPath a _ b ∧ _ ∧ M.mlen _ = G.wlen R
  induction R generalizing a with
  | nil => simp [Instance.IsPath, Instance.IsWalk] at hR
  | cons c R ih =>
    obtain ⟨⟨hh, hl, hc⟩, hnd⟩ := hR
    have hca : c = a := by simpa using hh
    subst c
    cases R with
    | nil =>
      have : a = b := by simpa using hl
      subst b
      exact ⟨⟨rfl, by simp [readSteps]⟩, rfl, by simp [readSteps, G.wlen_singleton]⟩
    | cons d R =>
      obtain ⟨harc, hc⟩ := List.isChain_cons_cons.mp hc
      obtain ⟨e, he, hes, het, hel⟩ := hpick a d harc.1 harc.2
      have hpath : G.IsPath (d :: R) d b :=
        ⟨⟨by simp, by simpa using hl, hc⟩, (List.nodup_cons.mp hnd).2⟩
      obtain ⟨hWalk, hVerts, hLen⟩ := ih hpath
      simp only [List.tail_cons] at hWalk hVerts hLen
      simp only [List.tail_cons, readSteps, he]
      refine ⟨⟨⟨⟨hes, het⟩, hWalk.1⟩, ?_⟩, ?_, ?_⟩
      · rw [MGraph.verts_cons, hVerts]
        exact hnd
      · rw [MGraph.verts_cons, hVerts]
      · rw [MGraph.mlen_cons, G.wlen_cons_cons, hLen]
        exact congrArg (· + G.wlen (d :: R)) hel

theorem readSteps_solution (pick : V → V → Option E)
    (hpick : ∀ a b, a ≠ b → (∃ e, src e = a ∧ tgt e = b) →
      ∃ e, pick a b = some e ∧ src e = a ∧ tgt e = b ∧ len e = minLen src tgt len a b)
    {Q : Fin k → List V} (hQ : (simpleInst src tgt len hpos s t hinj hk).IsSolution Q) :
    (MGraph.ofArcs src tgt len hpos).IsVertexSolution s t (fun i => readSteps pick (s i) (Q i).tail) := by
  let G := simpleInst src tgt len hpos s t hinj hk
  let M := MGraph.ofArcs src tgt len hpos
  have hs (i : Fin k) : M.IsPath (s i) (readSteps pick (s i) (Q i).tail) (t i) ∧
      MGraph.verts (s i) (readSteps pick (s i) (Q i).tail) = Q i ∧
      M.mlen (readSteps pick (s i) (Q i).tail) = G.wlen (Q i) :=
    readSteps_path src tgt len hpos s t hinj hk pick hpick (hQ.1 i).1
  refine ⟨fun i => ⟨(hs i).1, fun R hR => ?_⟩, fun i j hij v hi hj => ?_⟩
  · change M.mlen (readSteps pick (s i) (Q i).tail) ≤ M.mlen R
    rw [(hs i).2.2]
    obtain ⟨hp, hw⟩ := verts_isPath src tgt len hpos s t hinj hk hR
    exact ((hQ.1 i).2 _ hp).trans hw
  · change _ ∈ MGraph.verts (s i) (readSteps pick (s i) (Q i).tail) at hi
    change _ ∈ MGraph.verts (s j) (readSteps pick (s j) (Q j).tail) at hj
    rw [(hs i).2.1] at hi
    rw [(hs j).2.1] at hj
    exact hQ.2 i j hij v hi hj

end Recovery

section NormalizedRecovery

open DirectedInput

variable {V : Type*} {k : ℕ}

/-- Recovery from the arc scan is executable given vertex indices and the
retained labels, and takes one array lookup per augmented path edge. -/
def recoverWithTable (index : Vertex V k ≃ Fin n) (a : Table (Arc E k) n)
    (Q : Fin (pairCount k) → List (Vertex V k)) : StepFamily V E k :=
  projectSolution fun i => readSteps (lookup index a) (source i) (Q i).tail

theorem recoverWithTable_correct [Fintype V] [DecidableEq V] [Fintype E]
    (I : DirectedInput V E k) (index : Vertex V k ≃ Fin n) (L : List (Arc E k))
    (hall : ∀ e, e ∈ L) {Q : Fin (pairCount k) → List (Vertex V k)}
    (hQ : I.normalize.IsSolution Q) :
    I.graph.IsVertexSolution I.s I.t (recoverWithTable index
      (scan (key (index ∘ I.augmentedSrc) (index ∘ I.augmentedTgt)) I.augmentedWeight L) Q) := by
  apply I.projectSolution_correct
  apply readSteps_solution I.augmentedSrc I.augmentedTgt I.augmentedWeight I.augmentedWeight_pos
    source sink terminals_injective (two_le_pairCount k) _ _ hQ
  intro u v _ huv
  exact lookup_retainedLabel index I.augmentedSrc I.augmentedTgt I.augmentedWeight L hall u v huv

end NormalizedRecovery

section ExplicitComparison

variable {A W : Type*} [LinearOrder W] {m : ℕ}

/-- Scan using an explicit exact test for strict improvement. -/
def insertBy (slot : A → Fin (m * m)) (less : A → A → Bool) (a : Table A m) (e : A) :
    Table A m :=
  match get a (slot e) with
  | none => set a (slot e) e
  | some d => if less e d then set a (slot e) e else a

def scanBy (slot : A → Fin (m * m)) (less : A → A → Bool) (L : List A) : Table A m :=
  L.foldl (insertBy slot less) empty

theorem scanBy_eq_scan (slot : A → Fin (m * m)) (less : A → A → Bool) (weight : A → W)
    (hs : ∀ e d, less e d = true ↔ weight e < weight d) (L : List A) :
    scanBy slot less L = scan slot weight L := by
  have h : insertBy slot less = insert slot weight := by
    funext a e
    unfold insertBy insert
    cases get a (slot e) <;> simp [hs]
  simp [scanBy, scan, h]

end ExplicitComparison


end DSPP.Logarithmic.ArcScan
