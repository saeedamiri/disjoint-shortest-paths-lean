import DSPP.Logarithmic.ExactRealData
import DSPP.Logarithmic.SolverWork

namespace DSPP.Logarithmic.ExactReal

open DirectedInput

noncomputable section

variable [DecidableLE ℝ]
variable {V E : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
variable {G : Instance V k} {index : V ≃ Fin n} {weight : Weights n}

private def classTest (p : Prepared n k) (index : V ≃ Fin n) (u v : V) : Bool :=
  (List.finRange k).all fun i =>
    decide (p.coordinate (index u) i ≤ p.coordinate (index v) i) &&
      decide (p.coordinate (index v) i ≤ p.coordinate (index u) i)

private theorem classTest_spec (h : Represents G index weight) (u v : V) :
    classTest (prepare weight (index ∘ G.s) (index ∘ G.t)) index u v = true ↔ G.SameClass u v := by
  rw [← centered_eq_iff, funext_iff]
  simp only [classTest, List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true,
    decide_eq_true_eq, prepared_coordinate h]
  apply forall_congr'
  intro i
  exact le_antisymm_iff.symm.trans (mul_right_inj' (by exact_mod_cast (Nat.ne_of_gt i.pos) : (k : ℝ) ≠ 0))

/-- Sort precomputed vertex indices by the common potential. Their positions in
the resulting list provide natural-number ranks for the table. -/
def tableInput (p : Prepared n k) (index : V ≃ Fin n) (s t : Fin n)
    (hEdge : ∀ i u v, p.inD i (index u) (index v) = true ↔ G.inD i u v)
    (hClass : ∀ u v, classTest p index u v = true ↔ G.SameClass u v)
    (hOrder : ∀ i u v, G.inD i u v → G.SameClass u v →
      potential p.dist s t (index u) < potential p.dist s t (index v)) : TableInput G := by
  let score (v : V) := potential p.dist s t (index v)
  let vs := (Preprocess.verticesAt index).mergeSort fun u v => decide (score u ≤ score v)
  have hn : vs.Nodup := (Preprocess.verticesAt_nodup index).mergeSort
  have hc (v : V) : v ∈ vs := List.mem_mergeSort.mpr (Preprocess.mem_verticesAt index v)
  have hs : vs.Pairwise fun u v => score u ≤ score v := by
    simpa only [vs, decide_eq_true_eq] using List.pairwise_mergeSort
      (le := fun u v => decide (score u ≤ score v))
      (fun a b c hab hbc => decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
      (fun a b => by simp [le_total (score a) (score b)]) (Preprocess.verticesAt index)
  refine ⟨vs, hn, hc, fun i u v => p.inD i (index u) (index v), hEdge,
    classTest p index, hClass, fun v => vs.idxOf v, ?_, ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hlt
    simpa only [hn.idxOf_getElem] using hlt
  · intro i u v hc' he
    have hp := hOrder i u v ((hEdge _ _ _).mp he) ((hClass _ _).mp hc')
    have hu := List.idxOf_lt_length_of_mem (hc u)
    have hv := List.idxOf_lt_length_of_mem (hc v)
    rcases lt_trichotomy (vs.idxOf u) (vs.idxOf v) with hh | hh | hh
    · exact hh
    · have huv := List.idxOf_inj (hc u) |>.mp hh
      exact (ne_of_lt hp (congrArg score huv)).elim
    · have hle := hs.rel_getElem_of_lt hv hu hh
      rw [List.getElem_idxOf, List.getElem_idxOf] at hle
      exact (not_le_of_gt hp hle).elim

def preparedInput (s t : Fin k → V) (p : Prepared n k)
    (h : Represents G index weight) (hs : s = G.s) (ht : t = G.t)
    (hp : p = prepare weight (index ∘ s) (index ∘ t)) : TableInput G :=
  letI : NeZero k := ⟨by have := G.two_le_k; omega⟩
  tableInput p index (index (s 0)) (index (t 0))
    (by subst p; subst s; subst t; exact prepared_inD h)
    (by subst p; subst s; subst t; exact classTest_spec h)
    (by
      subst p
      subst s
      subst t
      intro i u v hedge hsame
      simp only [prepare]
      exact (potential_correct h 0 u).trans_lt ((common_order G hedge
        ((centered_eq_iff G u v).mpr hsame)).trans_eq (potential_correct h 0 v).symm))

/-- The normalized exact-real arithmetic program, taking an indexed length table. -/
def solveNormalizedReal (index : V ≃ Fin n) (weight : Weights n) (s t : Fin k → V)
    (h : Represents G index weight) (hs : s = G.s) (ht : t = G.t) :
    Option (Fin k → List V) :=
  let p := prepare weight (index ∘ s) (index ∘ t)
  if p.reachable then
    solveNormalizedAt (preparedInput s t p h hs ht rfl) (cellTests p index) s t
  else none

theorem solveNormalizedReal_sound (h : Represents G index weight) {P : Fin k → List V}
    (hP : solveNormalizedReal index weight G.s G.t h rfl rfl = some P) : G.IsSolution P := by
  unfold solveNormalizedReal at hP
  dsimp only at hP
  split at hP
  · exact solveNormalized_sound _ _ hP
  · contradiction

theorem solveNormalizedReal_correct (h : Represents G index weight) :
    (solveNormalizedReal index weight G.s G.t h rfl rfl).isSome = true ↔ G.HasSolution := by
  constructor
  · intro hP
    obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp hP
    exact ⟨P, solveNormalizedReal_sound h hP⟩
  · rintro ⟨P, hP⟩
    have hr := (prepared_reachable h).mpr (fun i => ⟨P i, (hP.1 i).1.1⟩)
    unfold solveNormalizedReal
    simp only [hr, ↓reduceIte]
    apply (solveNormalized_correct _ _ (cellTests_correct h)).mpr
    exact ⟨P, hP⟩

section Original

variable [Fintype E] (I : DirectedInput V E k) (index : Vertex V k ≃ Fin n)
variable (arcs : List E)

def realLabels : ArcScan.Table (Arc E k) n :=
  let slot := ArcScan.key (index ∘ I.augmentedSrc) (index ∘ I.augmentedTgt)
  ArcScan.scanBy slot (fun e d => !(decide (I.augmentedWeight d ≤ I.augmentedWeight e)))
    (Preprocess.augmentedArcList arcs)

private theorem realLabels_eq :
    realLabels I index arcs = ArcScan.scan
      (ArcScan.key (index ∘ I.augmentedSrc) (index ∘ I.augmentedTgt))
      I.augmentedWeight (Preprocess.augmentedArcList arcs) := by
  apply ArcScan.scanBy_eq_scan
  simp [not_le]

def realWeights (labels : ArcScan.Table (Arc E k) n) : Weights n :=
  fun u v => if u = v then none else (ArcScan.get labels (finProdFinEquiv (u, v))).map I.augmentedWeight

/-- The same normalized graph, reconstructed from the already selected labels. -/
def realModel (labels : ArcScan.Table (Arc E k) n) : Instance (Vertex V k) (pairCount k) where
  arc u v := u ≠ v ∧ ∃ e, I.augmentedSrc e = u ∧ I.augmentedTgt e = v
  len u v := ((ArcScan.lookup index labels u v).map I.augmentedWeight).getD 1
  len_pos u v _ := by
    cases h : ArcScan.lookup index labels u v with
    | none => simp [h]
    | some e => simpa [h] using I.augmentedWeight_pos e
  s := source
  t := sink
  terminals_injective := terminals_injective
  two_le_k := two_le_pairCount k

theorem realModel_eq (h : ∀ e, e ∈ arcs) :
    realModel I index (realLabels I index arcs) = I.normalize := by
  unfold realModel DirectedInput.normalize simpleInst
  congr 1
  funext u v
  have hl := ArcScan.lookup_minLen index I.augmentedSrc I.augmentedTgt I.augmentedWeight
    (Preprocess.augmentedArcList arcs) (Preprocess.mem_augmentedArcList h) u v
  dsimp only at hl
  rw [← realLabels_eq] at hl
  cases he : ArcScan.lookup index (realLabels I index arcs) u v with
  | none =>
    have hg := he
    simp only [ArcScan.lookup] at hg
    rw [hg] at hl
    simp only [he, Option.map_none, Option.getD_none]
    rw [minLen, dif_neg]
    rintro ⟨e, h⟩
    exact hl ⟨e, (Finset.mem_filter.mp h).2⟩
  | some e =>
    simp only [ArcScan.lookup] at he
    rw [he] at hl
    simpa only [he, Option.map_some, Option.getD_some] using hl.2.2

private theorem realWeights_normalized_spec (h : ∀ e, e ∈ arcs) :
    Represents I.normalize index (realWeights I (realLabels I index arcs)) := by
  intro u v
  by_cases huv : u = v
  · subst v
    simp [realWeights, DirectedInput.normalize, simpleInst]
  · have hne : index u ≠ index v := fun he => huv (index.injective he)
    have hl := ArcScan.lookup_minLen index I.augmentedSrc I.augmentedTgt I.augmentedWeight
      (Preprocess.augmentedArcList arcs) (Preprocess.mem_augmentedArcList h) u v
    dsimp only at hl
    rw [← realLabels_eq] at hl
    change (match realWeights I (realLabels I index arcs) (index u) (index v) with
      | none => ¬ I.normalize.arc u v
      | some w => I.normalize.arc u v ∧ w = I.normalize.len u v)
    simp only [realWeights, if_neg hne]
    cases he : ArcScan.get (realLabels I index arcs) (finProdFinEquiv (index u, index v)) with
    | none =>
      rw [he] at hl
      exact fun ha => hl ha.2
    | some e =>
      rw [he] at hl
      exact ⟨⟨huv, e, hl.1, hl.2.1⟩, hl.2.2⟩

theorem realWeights_spec (h : ∀ e, e ∈ arcs) :
    Represents (realModel I index (realLabels I index arcs))
      index (realWeights I (realLabels I index arcs)) := by
  rw [realModel_eq I index arcs h]
  exact realWeights_normalized_spec I index arcs h

variable (complete : ∀ e, e ∈ arcs)

/-- Directed multigraph solution in the exact real arithmetic model. Real
comparison is the model primitive and the graph decisions are bounded loops. -/
def solveReal : Option (StepFamily V E k) :=
  if hz : k = 0 then some (fun i => Fin.elim0 (Fin.cast hz i))
  else if I.terminalConflict then none
  else
    let labels := realLabels I index arcs
    let weights := realWeights I labels
    (solveNormalizedReal index weights source sink (realWeights_spec I index arcs complete) rfl rfl).map
      (ArcScan.recoverWithTable index labels)

theorem solveReal_sound {P : StepFamily V E k} (h : solveReal I index arcs complete = some P) :
    I.graph.IsVertexSolution I.s I.t P := by
  by_cases hk : k = 0
  · subst k
    exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  · unfold solveReal at h
    simp only [hk, ↓reduceDIte] at h
    split at h
    · contradiction
    · obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [realLabels_eq]
      exact ArcScan.recoverWithTable_correct I index (Preprocess.augmentedArcList arcs)
        (Preprocess.mem_augmentedArcList complete) (by
          rw [← realModel_eq I index arcs complete]
          exact solveNormalizedReal_sound _ hQ)

theorem solveReal_correct :
    (solveReal I index arcs complete).isSome = true ↔ I.HasSolution := by
  constructor
  · intro h
    obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp h
    exact ⟨P, solveReal_sound I index arcs complete hP⟩
  · intro h
    unfold solveReal
    split
    · rfl
    · have hc : I.terminalConflict = false := by
        cases he : I.terminalConflict
        · rfl
        · exact (I.no_sharedTerminal h (I.terminalConflict_correct.mp he)).elim
      simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.isSome_map]
      exact (solveNormalizedReal_correct (realWeights_spec I index arcs complete)).mpr
        (by
          rw [realModel_eq I index arcs complete]
          exact I.normalize_hasSolution_iff.mpr h)

end Original

end

end DSPP.Logarithmic.ExactReal
