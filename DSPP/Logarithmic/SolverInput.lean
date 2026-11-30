import DSPP.Logarithmic.SolverPrepared
import DSPP.Logarithmic.PreprocessBinary

namespace DSPP.Logarithmic.Preprocess

open DirectedInput

variable {V E : Type*} {n k : ℕ} [Fintype V] [DecidableEq V]

section Binary

variable [Fintype E] (B : BinaryWeights E) (src tgt : E → V) (s t : Fin k → V)
variable (index : Vertex V k ≃ Fin n) (arcs : List E) (complete : ∀ e, e ∈ arcs)

/-- Check the endpoints without constructing a real-valued graph at runtime. -/
def conflictingTerminals (s t : Fin k → V) : Bool :=
  let pairs := List.finRange k
  pairs.any fun i => pairs.any fun j =>
    decide (i ≠ j) && (decide (s i = s j) || decide (s i = t j) ||
      decide (t i = s j) || decide (t i = t j))

omit [Fintype V] [DecidableEq V] in
private theorem binary_data_eq :
    (prepareBinary B src tgt s t index arcs).data =
      prepare (prepareBinary B src tgt s t index arcs).weight
        (index ∘ (source (V := V) (k := k))) (index ∘ (sink (V := V) (k := k))) := rfl

private def cachedLength (b : BinaryPrepared E n k) (u v : Vertex V k) : ℝ :=
  match ArcScan.lookup index b.labels u v with
  | none => 1
  | some e => (augmentedNatWeight B B.denominatorProduct e : ℕ)

include complete in
private theorem cachedLength_spec (b : BinaryPrepared E n k)
    (hb : b = prepareBinary B src tgt s t index arcs) (u v : Vertex V k) :
    cachedLength B index b u v = (B.integerInput src tgt s t).normalize.len u v := by
  let I := B.integerInput src tgt s t
  have hl := ArcScan.lookup_minLen index I.augmentedSrc I.augmentedTgt I.augmentedWeight
    (augmentedArcList arcs) (mem_augmentedArcList complete) u v
  dsimp only at hl
  rw [← prepareBinary_labels B src tgt s t index arcs, ← hb] at hl
  unfold cachedLength
  cases he : ArcScan.lookup index b.labels u v with
  | none =>
    simp only [ArcScan.lookup] at he
    rw [he] at hl
    change 1 = minLen I.augmentedSrc I.augmentedTgt I.augmentedWeight u v
    rw [minLen, dif_neg]
    rintro ⟨e, h⟩
    exact hl ⟨e, (Finset.mem_filter.mp h).2⟩
  | some e =>
    simp only [ArcScan.lookup] at he
    rw [he] at hl
    exact (cast_augmentedNatWeight B src tgt s t e).trans hl.2.2

/-- The normalized theorem is indexed by the instance reconstructed from the
retained labels. Its lengths are supplied by data, including at unused pairs. -/
def binaryModel (b : BinaryPrepared E n k)
    (hb : b = prepareBinary B src tgt s t index arcs) : Instance (Vertex V k) (pairCount k) where
  arc u v := u ≠ v ∧ ∃ e, (augmentedEnds src tgt s t e).1 = u ∧ (augmentedEnds src tgt s t e).2 = v
  len := cachedLength B index b
  len_pos u v h := by
    rw [cachedLength_spec B src tgt s t index arcs complete b hb]
    apply (B.integerInput src tgt s t).normalize.len_pos u v
    rcases h with ⟨hne, e, he₁, he₂⟩
    refine ⟨hne, e, ?_⟩
    rcases e with e | (i | i | i) <;> exact ⟨he₁, he₂⟩
  s := source
  t := sink
  terminals_injective := terminals_injective
  two_le_k := two_le_pairCount k

theorem binaryModel_eq (b : BinaryPrepared E n k)
    (hb : b = prepareBinary B src tgt s t index arcs) :
    binaryModel B src tgt s t index arcs complete b hb = (B.integerInput src tgt s t).normalize := by
  unfold binaryModel DirectedInput.normalize simpleInst
  congr 1
  · funext u v
    apply propext
    constructor <;> rintro ⟨hne, e, hs, ht⟩ <;>
      refine ⟨hne, e, ?_⟩ <;>
      rcases e with e | (i | i | i) <;> exact ⟨hs, ht⟩
  · funext u v
    exact cachedLength_spec B src tgt s t index arcs complete b hb u v

def binaryTableInput (b : BinaryPrepared E n k)
    (hb : b = prepareBinary B src tgt s t index arcs) :
    TableInput (binaryModel B src tgt s t index arcs complete b hb) := by
  let G := binaryModel B src tgt s t index arcs complete b hb
  let _ : NeZero (pairCount k) := ⟨by have := two_le_pairCount k; omega⟩
  have he : G.s = source := rfl
  have ht : G.t = sink := rfl
  have repr : Represents G index (prepareBinary B src tgt s t index arcs).weight := by
    rw [show G = _ from binaryModel_eq B src tgt s t index arcs complete b hb]
    exact prepareBinary_represents B src tgt s t index arcs complete
  have hData : b.data =
      prepare (prepareBinary B src tgt s t index arcs).weight (index ∘ G.s) (index ∘ G.t) := by
    rw [hb, he, ht, binary_data_eq]
  refine tableInputAt (G := G) b.data index (index (source 0)) (index (sink 0)) ?_ ?_ ?_
  · rw [hData]
    exact prepared_inD repr
  · rw [hData]
    exact classTest_spec repr
  · rw [hData, ← he, ← ht]
    intro i u v hedge hsame
    simp only [prepare]
    have ho := common_order G hedge ((centered_eq_iff G u v).mpr hsame)
    exact_mod_cast (potential_correct repr 0 u).trans_lt
      (ho.trans_eq (potential_correct repr 0 v).symm)

/-- Deterministic decision and recovery for a positive binary rational multigraph. -/
def solveRational : Option (StepFamily V E k) :=
  if hz : k = 0 then some (fun i => Fin.elim0 (Fin.cast hz i))
  else if conflictingTerminals s t then none
  else
    let b := prepareBinary B src tgt s t index arcs
    if b.data.reachable then
      (solveNormalizedAt (binaryTableInput B src tgt s t index arcs complete b rfl)
        (preparedCellTests b.data index) source sink).map
        (ArcScan.recoverWithTable index b.labels)
    else none

set_option maxHeartbeats 350000 in
theorem solveRational_sound {P : StepFamily V E k}
    (h : solveRational B src tgt s t index arcs complete = some P) :
    (B.input src tgt s t).graph.IsVertexSolution s t P := by
  by_cases hk : k = 0
  · subst k
    exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  · let b := prepareBinary B src tgt s t index arcs
    let input := binaryTableInput B src tgt s t index arcs complete b rfl
    let tests := preparedCellTests b.data index
    unfold solveRational at h
    simp only [hk, ↓reduceDIte] at h
    split at h
    · contradiction
    split at h
    · obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.mp h
      apply (B.integerInput_solution_iff src tgt s t _).mp
      have hs := solveNormalized_sound input tests hQ
      rw [binaryModel_eq] at hs
      rw [prepareBinary_labels]
      exact ArcScan.recoverWithTable_correct (B.integerInput src tgt s t)
        index (augmentedArcList arcs) (mem_augmentedArcList complete) hs
    · contradiction

set_option maxHeartbeats 350000 in
theorem solveRational_correct :
    (solveRational B src tgt s t index arcs complete).isSome = true ↔
      (B.input src tgt s t).HasSolution := by
  constructor
  · intro h
    obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp h
    exact ⟨P, solveRational_sound B src tgt s t index arcs complete hP⟩
  · intro h
    let b := prepareBinary B src tgt s t index arcs
    let input := binaryTableInput B src tgt s t index arcs complete b rfl
    let tests := preparedCellTests b.data index
    unfold solveRational
    split
    · rfl
    · have hI := ((B.integerInput src tgt s t).normalize_hasSolution_iff).mp
        ((B.integerNormalized_hasSolution_iff src tgt s t).mpr h)
      have hc : conflictingTerminals s t = false := by
        cases hc : conflictingTerminals s t
        · rfl
        · exact (((B.integerInput src tgt s t).no_sharedTerminal hI)
            ((B.integerInput src tgt s t).terminalConflict_correct.mp hc)).elim
      have hr : (prepareBinary B src tgt s t index arcs).data.reachable = true :=
        (prepareBinary_reachable B src tgt s t index arcs complete).mpr
          ((B.integerInput src tgt s t).allReachable_of_hasSolution hI)
      simp only [hc, hr, Bool.false_eq_true, ↓reduceIte, Option.isSome_map]
      have hModel := binaryModel_eq B src tgt s t index arcs complete b rfl
      have hTests : tests.Correct (centered (binaryModel B src tgt s t index arcs complete b rfl)) := by
        apply preparedCellTests_of_coordinate
        rw [hModel]
        exact prepareBinary_coordinate B src tgt s t index arcs complete
      have hNorm : (binaryModel B src tgt s t index arcs complete b rfl).HasSolution := by
        rw [hModel]
        exact (B.integerNormalized_hasSolution_iff src tgt s t).mpr h
      have hResult : (solveNormalized input tests).isSome = true :=
        (solveNormalized_correct input tests hTests).mpr hNorm
      exact hResult

end Binary


end DSPP.Logarithmic.Preprocess
