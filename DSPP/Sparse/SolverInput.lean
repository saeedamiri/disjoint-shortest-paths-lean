import DSPP.Sparse.SolverRecovery
import DSPP.Sparse.CountingBounds
import DSPP.Logarithmic.IndexedSolver
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Floor

namespace DSPP.Sparse

open Instance Logarithmic

def heightFloor (k : ℕ) : ℕ := ⌊harmonic k⌋₊

theorem heightFloor_eq (k : ℕ) : heightFloor k = ⌊harmonicReal k⌋₊ := by
  rw [heightFloor, harmonicReal_eq, ← Int.floor_toNat, ← Int.floor_toNat, Rat.floor_cast]

def solverWidth (k : ℕ) : ℕ := 2000 * k * ((heightFloor k).sqrt + 3)

def solverCrossings (k : ℕ) : ℕ := 265 * k * (heightFloor k + 1)

def selectedLevel (M : CountingMachine) (k : ℕ) : Option ℕ :=
  selectCountingLevel (boundedCountingLevel M.seed) (heightFloor k)

theorem solverWidth_bounds (k : ℕ) [NeZero k] :
    widthBound k ≤ solverWidth k ∧ (solverWidth k : ℝ) ≤ 8000 * k * Real.sqrt (harmonicReal k) := by
  have hH := one_le_harmonicReal k
  have hFloor : (heightFloor k : ℝ) ≤ harmonicReal k := by
    rw [heightFloor_eq]
    exact Nat.floor_le (by linarith)
  have hHigh : harmonicReal k < (heightFloor k : ℝ) + 1 := by
    rw [heightFloor_eq]
    exact Nat.lt_floor_add_one _
  have hS : ((heightFloor k).sqrt : ℝ) ≤ Real.sqrt (harmonicReal k) := by
    apply Real.le_sqrt_of_sq_le
    exact le_trans (by exact_mod_cast Nat.sqrt_le' (heightFloor k)) hFloor
  have hS' : Real.sqrt (harmonicReal k) ≤ (heightFloor k).sqrt + 1 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, hHigh.le.trans ?_⟩
    exact_mod_cast Nat.succ_le_succ_sqrt' (heightFloor k)
  have hCeil : ⌈Real.sqrt (harmonicReal k)⌉₊ ≤ (heightFloor k).sqrt + 1 := by
    apply Nat.ceil_le.mpr
    exact_mod_cast hS'
  have hOne : (1 : ℝ) ≤ Real.sqrt (harmonicReal k) := by
    simpa using Real.sqrt_le_sqrt hH
  constructor
  · unfold widthBound geometryBudget radialBound τ solverWidth
    have h := Nat.mul_le_mul_left (2000 * k)
      (show ⌈Real.sqrt (harmonicReal k)⌉₊ + 2 ≤ (heightFloor k).sqrt + 3 by omega)
    calc
      _ = 2000 * k * (⌈Real.sqrt (harmonicReal k)⌉₊ + 2) := by ring
      _ ≤ _ := h
  · unfold solverWidth
    push_cast
    have h := mul_le_mul_of_nonneg_left (show ((heightFloor k).sqrt : ℝ) + 3 ≤
      4 * Real.sqrt (harmonicReal k) by linarith) (show 0 ≤ 2000 * (k : ℝ) by positivity)
    linarith only [h]

theorem solverCrossings_bounds (k : ℕ) [NeZero k] :
    sparseCrossingBound k ≤ solverCrossings k ∧ (solverCrossings k : ℝ) ≤ 530 * k * harmonicReal k := by
  have hH := one_le_harmonicReal k
  have hF : (heightFloor k : ℝ) ≤ harmonicReal k := by
    rw [heightFloor_eq]
    exact Nat.floor_le (by linarith)
  have hC : harmonicReal k ≤ (heightFloor k : ℝ) + 1 := by
    rw [heightFloor_eq]
    exact (Nat.lt_floor_add_one _).le
  constructor
  · have h : (sparseCrossingBound k : ℝ) ≤ (solverCrossings k : ℝ) := by
      refine (crossing_le_harmonic k).trans ?_
      unfold solverCrossings
      push_cast
      gcongr
    exact_mod_cast h
  · unfold solverCrossings
    push_cast
    have h := mul_le_mul_of_nonneg_left (show (heightFloor k : ℝ) + 1 ≤ 2 * harmonicReal k by linarith)
      (show (0 : ℝ) ≤ 265 * k by positivity)
    linarith only [h]

theorem selectedLevel_bounds (M : CountingMachine) (hSeed : 1 ≤ M.seed) (k : ℕ) :
    (selectedLevel M k = none ↔ harmonicReal k < (M.level 0 : ℝ) ^ 32) ∧
    ∀ j, selectedLevel M k = some j →
      (M.level j : ℝ) ^ 32 ≤ harmonicReal k ∧ harmonicReal k < (M.level j : ℝ) ^ 320 := by
  have hH : 0 ≤ harmonicReal k := by unfold harmonicReal; positivity
  obtain ⟨hn, hs⟩ := select_countingLevel_spec M.seed hSeed (heightFloor k)
  constructor
  · change selectCountingLevel (boundedCountingLevel M.seed) (heightFloor k) = none ↔ _
    rw [hn, heightFloor_eq]
    change ⌊harmonicReal k⌋₊ < M.level 0 ^ 32 ↔ harmonicReal k < (M.level 0 : ℝ) ^ 32
    rw [← Nat.cast_pow]
    exact Nat.floor_lt hH
  · intro j hj
    obtain ⟨hfit, hfail⟩ := hs j hj
    rw [heightFloor_eq k] at hfit hfail
    exact selectedCountingLevel_window _ hH hfit hfail (countingLevel_step M.seed hSeed j).2

end DSPP.Sparse

namespace DSPP.Logarithmic.Preprocess

open DirectedInput Sparse

variable {V E : Type*} {n k : ℕ}

def cappedDistance (D : Distances n) (s t u : Fin n) : ℕ :=
  let d := (getDistance D s t).getD 0
  min ((getDistance D s u).getD d) d

def cappedComparisons (D : Distances n) (index : V ≃ Fin n) (s t : Fin k → V) : Comparisons V k :=
  let position := Vector.ofFn fun j : Fin k => Vector.ofFn fun v : Fin n =>
    cappedDistance D (index (s j)) (index (t j)) v
  fun j u v => decide ((position.get j).get (index u) ≤ (position.get j).get (index v))

variable [Fintype V] [DecidableEq V]

private theorem capped_getDistance_getD {G : Instance V k} {index : V ≃ Fin n} {weight : Weights n}
    (repr : Represents G index weight) (u v : V) :
    (((getDistance (distances weight) (index u) (index v)).getD 0 : ℕ) : ℝ) = G.dist u v := by
  cases h : getDistance (distances weight) (index u) (index v) with
  | some d => exact (getDistance_some repr h).2
  | none =>
    have hUnreachable : ¬ G.Reach u v := by simpa [h] using getDistance_correct repr u v
    have hEmpty : {a | ∃ R, G.IsWalk R u v ∧ G.wlen R = a} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨R, hR, _⟩ => hUnreachable ⟨R, hR⟩
    simp [Instance.dist, hEmpty]

theorem cappedDistance_correct {G : Instance V k} {index : V ≃ Fin n} {weight : Weights n}
    (repr : Represents G index weight) (j : Fin k) (v : V) :
    (cappedDistance (distances weight) (index (G.s j)) (index (G.t j)) (index v) : ℝ) = capped G v j := by
  classical
  have hd : (((getDistance (distances weight) (index (G.s j)) (index (G.t j))).getD 0 : ℕ) : ℝ) =
      G.d j := capped_getDistance_getD repr _ _
  cases h : getDistance (distances weight) (index (G.s j)) (index v) with
  | none =>
    have hr : ¬ G.Reach (G.s j) v := by simpa [h] using getDistance_correct repr (G.s j) v
    simp [cappedDistance, capped, h, hr, hd]
  | some a =>
    obtain ⟨hr, ha⟩ := getDistance_some repr h
    simp [cappedDistance, capped, h, hr, Nat.cast_min, hd, ha]

theorem cappedComparisons_correct {G : Instance V k} {index : V ≃ Fin n} {weight : Weights n}
    (repr : Represents G index weight) :
    (cappedComparisons (distances weight) index G.s G.t).Correct (capped G) := by
  intro j u v
  simp only [cappedComparisons, Vector.get_ofFn, decide_eq_true_eq]
  rw [← cappedDistance_correct repr j u, ← cappedDistance_correct repr j v]
  exact_mod_cast Iff.rfl

section Rational

variable [Fintype E] (M : CountingMachine) (B : BinaryWeights E) (src tgt : E → V)
    (s t : Fin k → V) (index : Vertex V k ≃ Fin n) (arcs : List E) (complete : ∀ e, e ∈ arcs)

def solveSparseRational : Option (StepFamily V E k) :=
  let b := prepareBinary B src tgt s t index arcs
  if b.data.reachable then
    let input := binaryTableInput B src tgt s t index arcs complete b rfl
    let comparisons := cappedComparisons b.data.table index source sink
    (EncodedTable.recoverRoot M (selectedLevel M (pairCount k)) input index comparisons
      (Sparse.solverWidth (pairCount k)) (Sparse.solverCrossings (pairCount k)) source sink).map
      (ArcScan.recoverWithTable index b.labels)
  else none

set_option maxHeartbeats 450000 in
theorem solveSparseRational_sound (hM : M.Exact) {P : StepFamily V E k}
    (h : solveSparseRational M B src tgt s t index arcs complete = some P) :
    (B.input src tgt s t).graph.IsVertexSolution s t P := by
  unfold solveSparseRational at h
  dsimp only at h
  split at h
  · obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.mp h
    apply (B.integerInput_solution_iff src tgt s t _).mp
    have hs := EncodedTable.recoverRoot_sound M hM _ _ index _ _ _ hQ
    rw [binaryModel_eq] at hs
    rw [prepareBinary_labels]
    exact ArcScan.recoverWithTable_correct (B.integerInput src tgt s t)
      index (augmentedArcList arcs) (mem_augmentedArcList complete) hs
  · contradiction

set_option maxHeartbeats 450000 in
theorem solveSparseRational_correct (hM : M.Exact) :
    (solveSparseRational M B src tgt s t index arcs complete).isSome = true ↔ (B.input src tgt s t).HasSolution := by
  constructor
  · intro h
    obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp h
    exact ⟨P, solveSparseRational_sound M B src tgt s t index arcs complete hM hP⟩
  · intro h
    let b := prepareBinary B src tgt s t index arcs
    let G := binaryModel B src tgt s t index arcs complete b rfl
    let input := binaryTableInput B src tgt s t index arcs complete b rfl
    let T := cappedComparisons b.data.table index source sink
    let : NeZero (pairCount k) := ⟨by have := two_le_pairCount k; omega⟩
    have hNorm : G.HasSolution := by
      unfold G
      rw [binaryModel_eq]
      exact (B.integerNormalized_hasSolution_iff src tgt s t).mpr h
    have hr : (prepareBinary B src tgt s t index arcs).data.reachable = true :=
      (prepareBinary_reachable B src tgt s t index arcs complete).mpr
        ((B.integerInput src tgt s t).allReachable_of_hasSolution
          ((B.integerInput src tgt s t).normalize_hasSolution_iff.mp
            ((B.integerNormalized_hasSolution_iff src tgt s t).mpr h)))
    have repr : Represents G index b.weight := by
      unfold G
      rw [binaryModel_eq]
      exact prepareBinary_represents B src tgt s t index arcs complete
    have hT : T.Correct (capped G) := cappedComparisons_correct (G := G) repr
    have hResult := (EncodedTable.recoverRoot_correct M hM (selectedLevel M (pairCount k)) input index T hT _ _
      (solverWidth_bounds (pairCount k)).1 (solverCrossings_bounds (pairCount k)).1).mpr hNorm
    unfold solveSparseRational
    simp only [hr, ↓reduceIte, Option.isSome_map]
    exact hResult

end Rational

namespace IndexedBinaryInput

variable {n m k : ℕ} (B : IndexedBinaryInput n m k) (M : CountingMachine)

def solveSparse : Option (Vector (List (Fin m × Fin n)) k) :=
  (solveSparseRational M B.weights B.tails.get B.heads.get B.sources.get B.targets.get
    (normalizedIndex n k) (List.finRange m) List.mem_finRange).map Vector.ofFn

theorem solveSparse_sound (hM : M.Exact) {P : Vector (List (Fin m × Fin n)) k}
    (h : B.solveSparse M = some P) : B.graphInput.graph.IsVertexSolution B.sources.get B.targets.get P.get := by
  obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.mp h
  have hs := solveSparseRational_sound M B.weights B.tails.get B.heads.get B.sources.get B.targets.get
    (normalizedIndex n k) (List.finRange m) List.mem_finRange hM hQ
  have he : (Vector.ofFn Q).get = Q := by funext i; simp
  rw [he]
  exact hs

theorem solveSparse_correct (hM : M.Exact) :
    (B.solveSparse M).isSome = true ↔ B.graphInput.HasSolution := by
  unfold solveSparse graphInput
  rw [Option.isSome_map]
  exact solveSparseRational_correct M B.weights B.tails.get B.heads.get B.sources.get B.targets.get
    (normalizedIndex n k) (List.finRange m) List.mem_finRange hM

end IndexedBinaryInput
end DSPP.Logarithmic.Preprocess
