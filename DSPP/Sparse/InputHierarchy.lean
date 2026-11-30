import DSPP.Sparse.Descriptions

namespace DSPP.Sparse

open Logarithmic

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

def partitionTest (U : Finset V) (children : Finset (Finset V)) : Bool :=
  decide (U.Nonempty ∧ (∀ A ∈ children, A.Nonempty ∧ A ⊂ U) ∧
    (∀ A ∈ children, ∀ B ∈ children, A = B ∨ Disjoint A B) ∧ children.biUnion id = U)

theorem partitionTest_correct (U : Finset V) (children : Finset (Finset V)) :
    partitionTest U children = true ↔ Partition U children := by
  rw [partitionTest, decide_eq_true_eq]
  constructor
  · rintro ⟨hn, hc, hd, he⟩
    refine ⟨hn, fun A h => (hc A h).1, fun A h => (hc A h).2, ?_, he⟩
    intro A hA B hB hn
    exact (hd A hA B hB).resolve_left hn
  · intro hp
    refine ⟨hp.parent_nonempty, fun A h => ⟨hp.child_nonempty A h, hp.child_proper A h⟩, ?_, hp.cover⟩
    intro A hA B hB
    by_cases hn : A = B
    · exact Or.inl hn
    · exact Or.inr (hp.disjoint hA hB hn)

def Comparisons.inputSplits (T : Comparisons V k) (U : Finset V) : Finset (Finset (Finset V)) :=
  (T.splitCandidates U).filter fun children =>
    partitionTest U children && decide (children.card ≤ 2 ∨ ∀ A ∈ children, A ∈ T.regularCells)

theorem inputSplits_bound (T : Comparisons V k) (U : Finset V) :
    (T.inputSplits U).card ≤ Fintype.card (SplitDescription V k) :=
  (Finset.card_filter_le (T.splitCandidates U) _).trans (splitCandidates_bound T U)

theorem sparseSplit_mem_input [NeZero k] {T : Comparisons V k} {x : V → Fin k → ℝ}
    (hT : T.Correct x) {R : Fin k → List V} {U : Finset V} {children : Finset (Finset V)}
    (hp : Partition U children) (hshape : ∀ A ∈ children, CellShape x A)
    (hj : SparseJoin x R U children) : children ∈ T.inputSplits U := by
  unfold Comparisons.inputSplits
  apply Finset.mem_filter.mpr
  refine ⟨sparseSplit_mem hT hp hshape hj, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨(partitionTest_correct U children).mpr hp, ?_⟩
  rcases hj with hb | ⟨c, r, σ, hpos, he, hreg, hs⟩
  · exact Or.inl hb
  · right
    intro A hA
    obtain ⟨D, hD⟩ := exists_box_description hT (hreg A hA)
    exact Finset.mem_erase.mpr ⟨(hp.child_nonempty A hA).ne_empty,
      Finset.mem_image.mpr ⟨D, Finset.mem_univ _, hD⟩⟩

def InputNode (T : Comparisons V k) (R : Fin k → List V) (U : Finset V) : Prop :=
  U ∈ T.cells ∧ numPieces R U ≤ widthBound k

def InputJoin (T : Comparisons V k) (R : Fin k → List V)
    (U : Finset V) (children : Finset (Finset V)) : Prop :=
  children ∈ T.inputSplits U ∧ children.card ≤ 2 * k + 1 ∧
    (children.card ≤ 2 ∨ count (crossChildren U children) R ≤ sparseCrossingBound k)

omit [Fintype V] in
theorem PartitionTree.node {Node Leaf : Finset V → Prop}
    {Join : Finset V → Finset (Finset V) → Prop} {U : Finset V}
    (t : PartitionTree Node Leaf Join U) : Node U := by
  cases t with
  | leaf _ h _ => exact h
  | split h _ _ _ => exact h

theorem realizes_hierarchy [NeZero k] {T : Comparisons V k} {x : V → Fin k → ℝ}
    (hT : T.Correct x) {R : Fin k → List V} {U : Finset V}
    (t : PartitionTree (SparseNode x R) (SingletonRuns R) (SparseJoin x R) U) :
    Nonempty (PartitionTree (InputNode T R) (SingletonRuns R) (InputJoin T R) U) := by
  induction t with
  | leaf hn hN hL =>
    exact ⟨.leaf hn ⟨cell_mem_of_shape hT hn hN.1, hN.2⟩ hL⟩
  | split hN hp hJ sub ih =>
    rename_i P children
    have hshape := fun A hA => ((sub A hA).node).1
    have hj : InputJoin T R P children := by
      refine ⟨sparseSplit_mem_input hT hp hshape hJ, hJ.arity, ?_⟩
      rcases hJ with hb | ⟨c, r, σ, hpos, he, hreg, hs⟩
      · exact Or.inl hb
      · exact Or.inr hs
    exact ⟨.split ⟨cell_mem_of_shape hT hp.parent_nonempty hN.1, hN.2⟩ hp hj
      (fun A hA => Classical.choice (ih A hA))⟩

/-- Every fixed family of shortest role paths has a bounded hierarchy inside the same
input-only families of cells and splits, with singleton certificate leaves. -/
theorem input_sparse_hierarchy [NeZero k] (G : Instance V k) (T : Comparisons V k)
    (hT : T.Correct (capped G)) (R : Fin k → List V) (hR : G.IsSolution R) :
    Nonempty (PartitionTree (InputNode T R) (SingletonRuns R) (InputJoin T R) Finset.univ) := by
  obtain ⟨t⟩ := capped_hierarchy G R hR
  exact realizes_hierarchy hT t

theorem width_le_sqrt (k : ℕ) [NeZero k] :
    (widthBound k : ℝ) ≤ 8000 * k * Real.sqrt (harmonicReal k) := by
  have hs : (1 : ℝ) ≤ Real.sqrt (harmonicReal k) := by
    simpa using Real.sqrt_le_sqrt (one_le_harmonicReal k)
  have ht := τ_le_sqrt_add k
  have hm := mul_le_mul_of_nonneg_left (show (τ k : ℝ) ≤ 4 * Real.sqrt (harmonicReal k) by linarith)
    (show 0 ≤ 2000 * (k : ℝ) by positivity)
  unfold widthBound geometryBudget radialBound
  push_cast
  linarith only [hm]

theorem crossing_le_harmonic (k : ℕ) [NeZero k] :
    (sparseCrossingBound k : ℝ) ≤ 265 * k * harmonicReal k := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hH := one_le_harmonicReal k
  have hm := mul_le_mul hk hH zero_le_one (by positivity : (0 : ℝ) ≤ k)
  unfold sparseCrossingBound
  linarith only [hm, Nat.ceil_lt_add_one
    (show 0 ≤ 264 * (k : ℝ) * harmonicReal k by positivity)]

end DSPP.Sparse
