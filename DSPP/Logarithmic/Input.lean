import DSPP.ParallelArcs

namespace DSPP.Logarithmic

/-- Directed input, with arc labels identifying parallel arcs. Each pair may have
equal endpoints, and its endpoints may also coincide with endpoints of other pairs. -/
structure DirectedInput (V E : Type*) (k : ℕ) where
  src : E → V
  tgt : E → V
  weight : E → ℝ
  weight_pos : ∀ e, 0 < weight e
  s : Fin k → V
  t : Fin k → V

namespace DirectedInput

variable {V E : Type*} {k : ℕ}

def graph (I : DirectedInput V E k) : MGraph V E :=
  MGraph.ofArcs I.src I.tgt I.weight I.weight_pos

abbrev HasSolution (I : DirectedInput V E k) : Prop :=
  I.graph.HasVertexSolution I.s I.t

/-- Add dummy pairs only if needed by the existing instance interface. -/
def pairCount (k : ℕ) : ℕ := k + (2 - k)

theorem pairCount_eq_max (k : ℕ) : pairCount k = max 2 k := by
  unfold pairCount
  omega

theorem two_le_pairCount (k : ℕ) : 2 ≤ pairCount k := by
  rw [pairCount_eq_max]
  exact le_max_left _ _

theorem pairCount_le (k : ℕ) : pairCount k ≤ k + 2 := by
  unfold pairCount
  omega

def originalPair (i : Fin k) : Fin (pairCount k) := Fin.castAdd (2 - k) i

def dummyPair (i : Fin (2 - k)) : Fin (pairCount k) := Fin.natAdd k i

theorem originalPair_injective : Function.Injective (originalPair (k := k)) :=
  fun _ _ h => Fin.ext (congrArg (fun i : Fin (pairCount k) => i.val) h)

theorem originalPair_ne_dummyPair (i : Fin k) (j : Fin (2 - k)) :
    originalPair i ≠ dummyPair j := by
  intro h
  have hv : i.val = k + j.val := congrArg Fin.val h
  omega

abbrev Vertex (V : Type*) (k : ℕ) := V ⊕ (Fin (pairCount k) ⊕ Fin (pairCount k))

def core (v : V) : Vertex V k := .inl v

def source (i : Fin (pairCount k)) : Vertex V k := .inr (.inl i)

def sink (i : Fin (pairCount k)) : Vertex V k := .inr (.inr i)

theorem card_vertex [Fintype V] : Fintype.card (Vertex V k) =
    Fintype.card V + 2 * pairCount k := by
  simp [two_mul]

theorem card_vertex_le [Fintype V] : Fintype.card (Vertex V k) ≤
    Fintype.card V + 2 * k + 4 := by
  rw [card_vertex]
  have := pairCount_le k
  omega

abbrev Arc (E : Type*) (k : ℕ) := E ⊕ (Fin k ⊕ (Fin k ⊕ Fin (2 - k)))

def baseArc (e : E) : Arc E k := .inl e

def enterArc (i : Fin k) : Arc E k := .inr (.inl i)

def exitArc (i : Fin k) : Arc E k := .inr (.inr (.inl i))

def dummyArc (i : Fin (2 - k)) : Arc E k := .inr (.inr (.inr i))

theorem card_arc [Fintype E] : Fintype.card (Arc E k) =
    Fintype.card E + 2 * k + (2 - k) := by
  simp only [Arc, Fintype.card_sum, Fintype.card_fin]
  omega

variable (I : DirectedInput V E k)

def augmentedSrc : Arc E k → Vertex V k
  | .inl e => core (I.src e)
  | .inr (.inl i) => source (originalPair i)
  | .inr (.inr (.inl i)) => core (I.t i)
  | .inr (.inr (.inr i)) => source (dummyPair i)

def augmentedTgt : Arc E k → Vertex V k
  | .inl e => core (I.tgt e)
  | .inr (.inl i) => core (I.s i)
  | .inr (.inr (.inl i)) => sink (originalPair i)
  | .inr (.inr (.inr i)) => sink (dummyPair i)

def augmentedWeight : Arc E k → ℝ
  | .inl e => I.weight e
  | .inr _ => 1

theorem augmentedWeight_pos (e : Arc E k) : 0 < I.augmentedWeight e := by
  cases e with
  | inl e => exact I.weight_pos e
  | inr e => exact zero_lt_one

def augmentedGraph : MGraph (Vertex V k) (Arc E k) :=
  MGraph.ofArcs I.augmentedSrc I.augmentedTgt I.augmentedWeight I.augmentedWeight_pos

private theorem source_step {i : Fin k} {e : Arc E k} {v : Vertex V k}
    (h : I.augmentedGraph.step (source (originalPair i)) e v) :
    (e, v) = (enterArc i, core (I.s i)) := by
  change I.augmentedSrc e = _ ∧ I.augmentedTgt e = _ at h
  rcases e with e | (j | j | j)
  · simp [augmentedSrc, source, core] at h
  · have hji : j = i := originalPair_injective (by simpa [augmentedSrc, source] using h.1)
    subst j
    exact Prod.ext rfl h.2.symm
  · simp [augmentedSrc, source, core] at h
  · exact (originalPair_ne_dummyPair i j (by simpa [augmentedSrc, source, eq_comm] using h.1)).elim

private theorem dummy_step {i : Fin (2 - k)} {e : Arc E k} {v : Vertex V k}
    (h : I.augmentedGraph.step (source (dummyPair i)) e v) :
    (e, v) = (dummyArc i, sink (dummyPair i)) := by
  change I.augmentedSrc e = _ ∧ I.augmentedTgt e = _ at h
  rcases e with e | (j | j | j)
  · simp [augmentedSrc, source, core] at h
  · exact (originalPair_ne_dummyPair j i (by simpa [augmentedSrc, source] using h.1)).elim
  · simp [augmentedSrc, source, core] at h
  · have hd : dummyPair j = dummyPair i := by simpa [augmentedSrc, source] using h.1
    have hji : j = i := Fin.ext (by
      have hv : k + j.val = k + i.val := congrArg Fin.val hd
      omega)
    subst j
    exact Prod.ext rfl h.2.symm

private theorem sink_no_step {i : Fin (pairCount k)} {e : Arc E k} {v : Vertex V k} :
    ¬ I.augmentedGraph.step (sink i) e v := by
  intro h
  change I.augmentedSrc e = _ ∧ I.augmentedTgt e = _ at h
  rcases e with e | (j | j | j) <;> simp [augmentedSrc, sink, core, source] at h

private theorem walk_from_sink {i : Fin (pairCount k)} {v : Vertex V k}
    {W : List (Arc E k × Vertex V k)} (h : I.augmentedGraph.IsWalk (sink i) W v) :
    W = [] ∧ sink i = v := by
  cases W with
  | nil => exact ⟨rfl, h⟩
  | cons x W => exact (I.sink_no_step h.1).elim

/-- Keep the arc labels in the embedded core, so parallel-arc witnesses lift as paths. -/
def embedSteps (W : List (E × V)) : List (Arc E k × Vertex V k) :=
  W.map fun (e, v) => (baseArc e, core v)

def liftSteps (i : Fin k) (W : List (E × V)) : List (Arc E k × Vertex V k) :=
  (enterArc i, core (I.s i)) :: (embedSteps W ++ [(exitArc i, sink (originalPair i))])

/-- Drop private arcs and recover original arc labels and vertices. -/
def projectSteps (W : List (Arc E k × Vertex V k)) : List (E × V) :=
  W.filterMap fun x => match x with
    | (.inl e, .inl v) => some (e, v)
    | _ => none

@[simp] theorem projectSteps_liftSteps (i : Fin k) (W : List (E × V)) :
    projectSteps (I.liftSteps i W) = W := by
  have h : projectSteps (embedSteps (k := k) W) = W := by
    induction W with
    | nil => rfl
    | cons x W _ =>
      obtain ⟨e, v⟩ := x
      simp [projectSteps, embedSteps, baseArc, core]
  simpa [liftSteps, projectSteps, enterArc, exitArc, core] using h

private theorem lift_core_walk (i : Fin k) {a : V} {W : List (E × V)}
    (h : I.graph.IsWalk a W (I.t i)) :
    I.augmentedGraph.IsWalk (core a) (embedSteps W ++ [(exitArc i, sink (originalPair i))])
      (sink (originalPair i)) := by
  induction W generalizing a with
  | nil =>
    change a = I.t i at h
    subst a
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  | cons x W ih =>
    obtain ⟨e, v⟩ := x
    have he : I.src e = a ∧ I.tgt e = v := h.1
    exact ⟨⟨congrArg core he.1, congrArg core he.2⟩, ih h.2⟩

private theorem core_walk_shape (i : Fin k) {a : V}
    {W : List (Arc E k × Vertex V k)}
    (h : I.augmentedGraph.IsWalk (core a) W (sink (originalPair i))) :
    ∃ R : List (E × V), I.graph.IsWalk a R (I.t i) ∧
      W = embedSteps R ++ [(exitArc i, sink (originalPair i))] := by
  induction W generalizing a with
  | nil => simp [MGraph.isWalk_nil, core, sink] at h
  | cons x W ih =>
    obtain ⟨e, v⟩ := x
    obtain ⟨hstep, htail⟩ := h
    change I.augmentedSrc e = _ ∧ I.augmentedTgt e = _ at hstep
    rcases e with e | (j | j | j)
    · obtain rfl : core (I.tgt e) = v := hstep.2
      obtain ⟨R, hR, rfl⟩ := ih htail
      have he : I.src e = a := by simpa [augmentedSrc, core] using hstep.1
      exact ⟨(e, I.tgt e) :: R, ⟨⟨he, rfl⟩, hR⟩, rfl⟩
    · simp [augmentedSrc, source, core] at hstep
    · obtain rfl : sink (originalPair j) = v := hstep.2
      obtain ⟨rfl, hj⟩ := I.walk_from_sink htail
      have hji : j = i := originalPair_injective (by simpa [sink] using hj)
      subst j
      have ha : a = I.t i := by simpa [augmentedSrc, core, eq_comm] using hstep.1
      exact ⟨[], ha, rfl⟩
    · simp [augmentedSrc, source, core] at hstep

theorem walk_liftSteps (i : Fin k) {W : List (E × V)}
    (h : I.graph.IsWalk (I.s i) W (I.t i)) :
    I.augmentedGraph.IsWalk (source (originalPair i)) (I.liftSteps i W)
      (sink (originalPair i)) :=
  ⟨⟨rfl, rfl⟩, I.lift_core_walk i h⟩

theorem walk_shape (i : Fin k) {W : List (Arc E k × Vertex V k)}
    (h : I.augmentedGraph.IsWalk (source (originalPair i)) W (sink (originalPair i))) :
    ∃ R, I.graph.IsWalk (I.s i) R (I.t i) ∧ W = I.liftSteps i R := by
  cases W with
  | nil => simp [MGraph.isWalk_nil, source, sink] at h
  | cons x W =>
    obtain ⟨e, v⟩ := x
    obtain ⟨hstep, htail⟩ := h
    have hx := I.source_step hstep
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
    obtain ⟨R, hR, rfl⟩ := I.core_walk_shape i htail
    exact ⟨R, hR, rfl⟩

theorem dummy_walk_iff (i : Fin (2 - k)) {W : List (Arc E k × Vertex V k)} :
    I.augmentedGraph.IsWalk (source (dummyPair i)) W (sink (dummyPair i)) ↔
    W = [(dummyArc i, sink (dummyPair i))] := by
  constructor
  · intro h
    cases W with
    | nil => simp [MGraph.isWalk_nil, source, sink] at h
    | cons x W =>
      obtain ⟨e, v⟩ := x
      obtain ⟨hstep, htail⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (I.dummy_step hstep)
      rw [(I.walk_from_sink htail).1]
  · rintro rfl
    exact ⟨⟨rfl, rfl⟩, rfl⟩

theorem verts_liftSteps (i : Fin k) (W : List (E × V)) :
    MGraph.verts (source (originalPair i)) (I.liftSteps i W) =
    source (originalPair i) :: ((MGraph.verts (I.s i) W).map core ++ [sink (originalPair i)]) := by
  simp [MGraph.verts, liftSteps, embedSteps, List.map_map, Function.comp_def]

theorem mlen_liftSteps (i : Fin k) (W : List (E × V)) :
    I.augmentedGraph.mlen (I.liftSteps i W) = 1 + I.graph.mlen W + 1 := by
  simp [liftSteps, MGraph.mlen, embedSteps, augmentedGraph, graph, MGraph.ofArcs,
    baseArc, enterArc, exitArc, augmentedWeight, List.map_map, Function.comp_def, add_assoc]

theorem path_liftSteps_iff (i : Fin k) (W : List (E × V)) :
    I.augmentedGraph.IsPath (source (originalPair i)) (I.liftSteps i W) (sink (originalPair i)) ↔
    I.graph.IsPath (I.s i) W (I.t i) := by
  have hn : (MGraph.verts (source (originalPair i)) (I.liftSteps i W)).Nodup ↔
      (MGraph.verts (I.s i) W).Nodup := by
    rw [I.verts_liftSteps, List.nodup_cons, List.nodup_append]
    simp [source, sink, core]
    exact List.nodup_map_iff (fun _ _ h => Sum.inl.inj h)
  constructor
  · intro h
    obtain ⟨R, hR, hEq⟩ := I.walk_shape i h.1
    have hWR : W = R := by simpa using congrArg projectSteps hEq
    subst R
    exact ⟨hR, hn.mp h.2⟩
  · intro h
    exact ⟨I.walk_liftSteps i h.1, hn.mpr h.2⟩

theorem shortest_liftSteps_iff (i : Fin k) (W : List (E × V)) :
    I.augmentedGraph.IsShortestPath (source (originalPair i)) (I.liftSteps i W)
      (sink (originalPair i)) ↔ I.graph.IsShortestPath (I.s i) W (I.t i) := by
  constructor
  · rintro ⟨hW, hmin⟩
    refine ⟨(I.path_liftSteps_iff i W).mp hW, fun R hR => ?_⟩
    have hh := hmin (I.liftSteps i R) ((I.path_liftSteps_iff i R).mpr hR)
    rwa [I.mlen_liftSteps, I.mlen_liftSteps, add_le_add_iff_right, add_le_add_iff_left] at hh
  · rintro ⟨hW, hmin⟩
    refine ⟨(I.path_liftSteps_iff i W).mpr hW, fun R hR => ?_⟩
    obtain ⟨R', -, rfl⟩ := I.walk_shape i hR.1
    rw [I.mlen_liftSteps, I.mlen_liftSteps, add_le_add_iff_right, add_le_add_iff_left]
    exact hmin R' ((I.path_liftSteps_iff i R').mp hR)

abbrev StepFamily (V E : Type*) (k : ℕ) := Fin k → List (E × V)

def liftSolution (P : StepFamily V E k) : StepFamily (Vertex V k) (Arc E k) (pairCount k) :=
  Fin.addCases (fun i => I.liftSteps i (P i)) (fun j => [(dummyArc j, sink (dummyPair j))])

def projectSolution (P : StepFamily (Vertex V k) (Arc E k) (pairCount k)) : StepFamily V E k :=
  fun i => projectSteps (P (originalPair i))

@[simp] theorem liftSolution_originalPair (P : StepFamily V E k) (i : Fin k) :
    I.liftSolution P (originalPair i) = I.liftSteps i (P i) := by
  simp [liftSolution, originalPair]

@[simp] theorem liftSolution_dummyPair (P : StepFamily V E k) (i : Fin (2 - k)) :
    I.liftSolution P (dummyPair i) = [(dummyArc i, sink (dummyPair i))] := by
  simp [liftSolution, dummyPair]

private theorem mem_verts_liftSolution (P : StepFamily V E k) (i : Fin (pairCount k))
    (v : Vertex V k) : v ∈ MGraph.verts (source i) (I.liftSolution P i) ↔
    v = source i ∨ v = sink i ∨
      ∃ j : Fin k, i = originalPair j ∧ ∃ a ∈ MGraph.verts (I.s j) (P j), v = core a := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change _ ∈ MGraph.verts (source (originalPair _)) (I.liftSolution P (originalPair _)) ↔ _
    simp only [I.liftSolution_originalPair, I.verts_liftSteps, List.mem_cons, List.mem_append,
      List.mem_map, List.not_mem_nil, or_false]
    constructor
    · rintro (hv | ⟨a, ha, rfl⟩ | hv)
      · exact Or.inl hv
      · exact Or.inr (Or.inr ⟨j, rfl, a, ha, rfl⟩)
      · exact Or.inr (Or.inl hv)
    · rintro (hv | hv | ⟨l, hjl, a, ha, rfl⟩)
      · exact Or.inl hv
      · exact Or.inr (Or.inr hv)
      · have : j = l := originalPair_injective hjl
        subst l
        exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
  · change _ ∈ MGraph.verts (source (dummyPair _)) (I.liftSolution P (dummyPair _)) ↔ _
    simp only [I.liftSolution_dummyPair, MGraph.verts_cons, MGraph.verts_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    exact ⟨fun h => h.imp_right Or.inl, fun h => h.imp_right fun h => h.elim id
      (fun ⟨l, hl, _⟩ => (originalPair_ne_dummyPair l j hl.symm).elim)⟩

theorem liftSolution_correct {P : StepFamily V E k} (h : I.graph.IsVertexSolution I.s I.t P) :
    I.augmentedGraph.IsVertexSolution source sink (I.liftSolution P) := by
  refine ⟨fun i => ?_, fun i j hij v hi hj => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · change I.augmentedGraph.IsShortestPath (source (originalPair _))
        (I.liftSolution P (originalPair _)) (sink (originalPair _))
      rw [I.liftSolution_originalPair]
      exact (I.shortest_liftSteps_iff i (P i)).mpr (h.1 i)
    · change I.augmentedGraph.IsShortestPath (source (dummyPair _))
        (I.liftSolution P (dummyPair _)) (sink (dummyPair _))
      rw [I.liftSolution_dummyPair]
      refine ⟨⟨(I.dummy_walk_iff j).mpr rfl, by simp [source, sink, MGraph.verts]⟩,
        fun R hR => ?_⟩
      rw [(I.dummy_walk_iff j).mp hR.1]
  · rcases (I.mem_verts_liftSolution P i v).mp hi with rfl | rfl | ⟨l, rfl, a, ha, rfl⟩
    · rcases (I.mem_verts_liftSolution P j _).mp hj with hh | hh | ⟨_, _, _, _, hh⟩
      · exact hij (by simpa [source] using hh)
      · simp [source, sink] at hh
      · simp [source, core] at hh
    · rcases (I.mem_verts_liftSolution P j _).mp hj with hh | hh | ⟨_, _, _, _, hh⟩
      · simp [sink, source] at hh
      · exact hij (by simpa [sink] using hh)
      · simp [sink, core] at hh
    · rcases (I.mem_verts_liftSolution P j _).mp hj with hh | hh | ⟨r, rfl, b, hb, hab⟩
      · simp [core, source] at hh
      · simp [core, sink] at hh
      · have hlr : l ≠ r := fun h => hij (congrArg originalPair h)
        have heq : a = b := by simpa [core] using hab
        exact h.2 l r hlr a ha (heq ▸ hb)

theorem projectSolution_correct {Q : StepFamily (Vertex V k) (Arc E k) (pairCount k)}
    (h : I.augmentedGraph.IsVertexSolution source sink Q) :
    I.graph.IsVertexSolution I.s I.t (projectSolution Q) := by
  have hQ i : Q (originalPair i) = I.liftSteps i (projectSolution Q i) := by
    obtain ⟨R, -, hR⟩ := I.walk_shape i (h.1 (originalPair i)).1.1
    simp [projectSolution, hR]
  refine ⟨fun i => (I.shortest_liftSteps_iff i _).mp (hQ i ▸ h.1 (originalPair i)), ?_⟩
  intro i j hij v hi hj
  apply h.2 (originalPair i) (originalPair j) (fun hh => hij (originalPair_injective hh)) (core v)
  · rw [hQ i, I.verts_liftSteps]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hi))
  · rw [hQ j, I.verts_liftSteps]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hj))

theorem augmented_hasSolution_iff : I.augmentedGraph.HasVertexSolution source sink ↔ I.HasSolution :=
  ⟨fun ⟨_, h⟩ => ⟨_, I.projectSolution_correct h⟩, fun ⟨_, h⟩ => ⟨_, I.liftSolution_correct h⟩⟩

theorem terminals_injective : Function.Injective (Sum.elim (source (V := V) (k := k)) sink) := by
  intro i j h
  rcases i with i | i <;> rcases j with j | j <;> simp [source, sink] at h ⊢ <;> exact h

theorem hasSolution_zero (I : DirectedInput V E 0) : I.HasSolution :=
  ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- A pair with coincident endpoints occupies one vertex and uses no arc. -/
theorem singleton_pair {P : StepFamily V E k} (h : I.graph.IsVertexSolution I.s I.t P)
    {i : Fin k} (hi : I.s i = I.t i) : P i = [] :=
  I.graph.eq_nil_of_isPath_self (hi ▸ (h.1 i).1)

def SharedTerminal : Prop := ∃ i j : Fin k, i ≠ j ∧
  (I.s i = I.s j ∨ I.s i = I.t j ∨ I.t i = I.s j ∨ I.t i = I.t j)

theorem no_sharedTerminal (h : I.HasSolution) : ¬ I.SharedTerminal := by
  rintro ⟨i, j, hij, hEq⟩
  obtain ⟨P, hP, hdis⟩ := h
  have hsource (a : Fin k) : I.s a ∈ MGraph.verts (I.s a) (P a) := by simp [MGraph.verts]
  have hsink (a : Fin k) : I.t a ∈ MGraph.verts (I.s a) (P a) := by
    have hwalk := (hP a).1.1
    by_cases hp : P a = []
    · rw [hp, MGraph.isWalk_nil] at hwalk
      rw [hp, MGraph.verts_nil, List.mem_singleton]
      exact hwalk.symm
    · exact List.mem_cons_of_mem _ (I.graph.end_mem_snd hwalk hp)
  rcases hEq with hEq | hEq | hEq | hEq
  · exact hdis i j hij (I.s i) (hsource i) (hEq ▸ hsource j)
  · exact hdis i j hij (I.s i) (hsource i) (hEq ▸ hsink j)
  · exact hdis i j hij (I.t i) (hsink i) (hEq ▸ hsource j)
  · exact hdis i j hij (I.t i) (hsink i) (hEq ▸ hsink j)

def AllReachable : Prop := ∀ i : Fin k, ∃ R, I.graph.IsWalk (I.s i) R (I.t i)

theorem allReachable_of_hasSolution (h : I.HasSolution) : I.AllReachable := by
  obtain ⟨P, hP, -⟩ := h
  exact fun i => ⟨P i, (hP i).1.1⟩

section CollisionScan

variable [DecidableEq V]

/-- Tests all pairs of distinct indices. The four endpoint checks for an index pair
allow early exit at the first collision. -/
def terminalConflict : Bool :=
  (List.finRange k).any fun i => (List.finRange k).any fun j =>
    decide (i ≠ j) && (decide (I.s i = I.s j) || decide (I.s i = I.t j) ||
      decide (I.t i = I.s j) || decide (I.t i = I.t j))

theorem terminalConflict_correct : I.terminalConflict = true ↔ I.SharedTerminal := by
  simp [terminalConflict, SharedTerminal, Bool.and_eq_true, Bool.or_eq_true, or_assoc]

/-- Counts the endpoint comparison slots in the two loops of `terminalConflict`.
There is also at most one index comparison per ordered pair. -/
theorem terminalConflict_comparisonSlots :
    4 * (List.finRange k).length * (List.finRange k).length = 4 * k ^ 2 := by
  simp [pow_two, Nat.mul_assoc]

end CollisionScan

section Finite

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- The instance passed to the solver. Take a minimum per ordered pair, and remove loops,
which cannot occur in a simple path. The retained arc labels recover multigraph witnesses. -/
noncomputable def normalize : Instance (Vertex V k) (pairCount k) :=
  simpleInst I.augmentedSrc I.augmentedTgt I.augmentedWeight I.augmentedWeight_pos
    source sink terminals_injective (two_le_pairCount k)

theorem normalize_hasSolution_iff : I.normalize.HasSolution ↔ I.HasSolution :=
  (parallel_arcs I.augmentedSrc I.augmentedTgt I.augmentedWeight I.augmentedWeight_pos
    source sink terminals_injective (two_le_pairCount k)).symm.trans I.augmented_hasSolution_iff

/-- No witness is lost by rejecting shared terminals or unreachable pairs before
running the normalized solver. The reachability check can use the solver's distances. -/
theorem filtered_normalize_hasSolution_iff :
    (I.terminalConflict = false ∧ I.AllReachable ∧ I.normalize.HasSolution) ↔ I.HasSolution := by
  constructor
  · exact fun h => I.normalize_hasSolution_iff.mp h.2.2
  · intro h
    refine ⟨?_, I.allReachable_of_hasSolution h, I.normalize_hasSolution_iff.mpr h⟩
    cases htest : I.terminalConflict
    · rfl
    · exact (I.no_sharedTerminal h (I.terminalConflict_correct.mp htest)).elim

/-- Use the retained arc label for each solver step and erase the private steps. -/
noncomputable def recover (Q : Fin (pairCount k) → List (Vertex V k)) : StepFamily V E k :=
  projectSolution (liftSol I.augmentedSrc I.augmentedTgt I.augmentedWeight source Q)

theorem recover_correct {Q : Fin (pairCount k) → List (Vertex V k)}
    (h : I.normalize.IsSolution Q) : I.graph.IsVertexSolution I.s I.t (I.recover Q) :=
  I.projectSolution_correct (isVertexSolution_liftSol I.augmentedSrc I.augmentedTgt
    I.augmentedWeight I.augmentedWeight_pos source sink terminals_injective (two_le_pairCount k) h)

theorem normalize_reach_iff (i : Fin k) :
    I.normalize.Reach (source (originalPair i)) (sink (originalPair i)) ↔
      ∃ R, I.graph.IsWalk (I.s i) R (I.t i) := by
  constructor
  · rintro ⟨R, hR⟩
    obtain ⟨R', hp, -, -⟩ := I.normalize.exists_path_of_walk hR
    obtain ⟨W, hW, -, -⟩ := lift_isPath I.augmentedSrc I.augmentedTgt I.augmentedWeight
      I.augmentedWeight_pos source sink terminals_injective (two_le_pairCount k) R' _ _ hp
    obtain ⟨W', hW', -⟩ := I.walk_shape i hW.1
    exact ⟨W', hW'⟩
  · rintro ⟨W, hW⟩
    obtain ⟨W', hW', -⟩ := I.graph.exists_path_sublist hW
    have hp := (I.path_liftSteps_iff i W').mpr hW'
    exact ⟨_, (verts_isPath I.augmentedSrc I.augmentedTgt I.augmentedWeight
      I.augmentedWeight_pos source sink terminals_injective (two_le_pairCount k) hp).1.1⟩

theorem allReachable_normalize_iff :
    (∀ i, I.normalize.Reach (I.normalize.s i) (I.normalize.t i)) ↔ I.AllReachable := by
  constructor
  · intro h i
    exact (I.normalize_reach_iff i).mp (h (originalPair i))
  · intro h i
    refine Fin.addCases (fun j => (I.normalize_reach_iff j).mpr (h j)) (fun j => ?_) i
    have hp : I.augmentedGraph.IsPath (source (dummyPair j))
        [(dummyArc j, sink (dummyPair j))] (sink (dummyPair j)) :=
      ⟨(I.dummy_walk_iff j).mpr rfl, by simp [MGraph.verts, source, sink]⟩
    exact ⟨_, (verts_isPath I.augmentedSrc I.augmentedTgt I.augmentedWeight
      I.augmentedWeight_pos source sink terminals_injective (two_le_pairCount k) hp).1.1⟩

end Finite

theorem card_pos_of_pos [Fintype V] (input : DirectedInput V E k) (hk : 0 < k) :
    0 < Fintype.card V :=
  Fintype.card_pos_iff.mpr ⟨input.s ⟨0, hk⟩⟩

theorem pairCount_log_bound (hk : 0 < k) :
    pairCount k * Nat.log2 (pairCount k + 1) ≤ 2 * (k * Nat.log2 (k + 1)) := by
  by_cases h : 2 ≤ k
  · rw [pairCount_eq_max, max_eq_right h]
    omega
  · have he : k = 1 := by omega
    subst k
    decide

/-- A solver cost in the normalized vertex count transfers to the original
vertex count with an explicit parameter-only multiplicative factor. -/
theorem normalize_power_bound [Fintype V] {nExponent : ℕ} (hn : 0 < Fintype.card V) :
    Fintype.card (Vertex V k) ^ nExponent ≤
    (2 * pairCount k + 1) ^ nExponent * Fintype.card V ^ nExponent := by
  rw [card_vertex, ← mul_pow]
  apply Nat.pow_le_pow_left
  have hm : 2 * pairCount k ≤ 2 * pairCount k * Fintype.card V := by
    simpa using Nat.mul_le_mul_left (2 * pairCount k) hn
  rw [Nat.add_mul, Nat.one_mul]
  omega

end DirectedInput

end DSPP.Logarithmic
