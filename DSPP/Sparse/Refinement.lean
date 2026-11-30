import DSPP.Sparse.Cells

open Classical

namespace DSPP.Sparse

open Logarithmic

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]

def SparseJoin (x : V → Fin k → ℝ) (R : Fin k → List V)
    (U : Finset V) (children : Finset (Finset V)) : Prop :=
  children.card ≤ 2 ∨
    ∃ (c r : Fin k → ℝ) (σ : Equiv.Perm (Fin k)),
      (∀ j, 0 ≤ r j) ∧ children = fibers U (cutoffCode x c r σ) ∧
      (∀ A ∈ children, Regular x A) ∧ count (crossChildren U children) R ≤ sparseCrossingBound k

theorem code_count (k : ℕ) : Fintype.card (Code k) = 2 * k + 1 := by
  simp [Code, Nat.mul_comm]

omit [Fintype V] in
theorem SparseJoin.arity {x : V → Fin k → ℝ} {R : Fin k → List V}
    {U : Finset V} {children : Finset (Finset V)}
    (h : SparseJoin x R U children) : children.card ≤ 2 * k + 1 := by
  rcases h with hb | ⟨c, r, σ, _, rfl, _, _⟩
  · have := Nat.pos_of_ne_zero (NeZero.ne k)
    omega
  · exact (fibers_card _ _).trans_eq (code_count k)

omit [DecidableEq V] in
theorem cut_nonneg {x : V → Fin k → ℝ} {c : Fin k → ℝ} {R : Fin k → List V} {a : ℝ}
    (C : CutAt x c R a) (ha : 0 < a) (j : Fin k) : 0 ≤ C.cutoff j := by
  linarith only [C.lower j, ha]

theorem fiber_newEnds {x : V → Fin k → ℝ} {c : Fin k → ℝ} {R : Fin k → List V}
    {a b : ℝ} (C : CutAt x c R a) (D : CutAt x c R b) (U : Finset V)
    (hQ : ∀ v, inBox x c C.cutoff v → radius x c v ≤ 8 * b) (z : Code k) :
    let O := boxCell x c C.cutoff U
    let S := fiber O D.code z
    count (fun u v => u ∈ U ∧ v ∈ U ∧ crosses (fun v => v ∈ S) u v) R ≤ geometryBudget k := by
  dsimp only
  cases z with
  | none =>
    exact radial_newEnds U _ C.cutoff D.cutoff true
      (fun v hv => by simp [hv, D.code_zero]) C.radial D.radial
  | some p =>
    obtain ⟨j, s⟩ := p
    let O := boxCell x c C.cutoff U
    let S := fiber O D.code (some (j, s))
    let P := fun u v => u ∈ U ∧ v ∈ U ∧ crosses (fun v => v ∈ S) u v
    let Q := fun u v => radius x c u ≤ 8 * b ∧ radius x c v ≤ 8 * b ∧
      (D.code u ≠ D.code v ∧ incident j (D.code u) (D.code v))
    have hbound : count P R ≤ count (crosses (inBox x c C.cutoff)) R + count Q R := by
      apply count_bound_add
      intro u v ⟨hu, hv, hc⟩
      rcases crosses_inside_or_outside (P := fun v => v ∈ S) (Q := fun v => v ∈ O)
          (fun v h => (mem_fiber.mp h).1) hc with hr | ⟨huo, hvo⟩
      · exact Or.inl (crosses_imp_of_same (P := fun v => v ∈ O) (Q := inBox x c C.cutoff)
          (by simp [O, hu]) (by simp [O, hv]) hr)
      · right
        have hr := crosses_imp_of_same (P := fun v => v ∈ S) (Q := fun v => D.code v = some (j, s))
          (show u ∈ S ↔ D.code u = some (j, s) by simp [S, huo])
          (show v ∈ S ↔ D.code v = some (j, s) by simp [S, hvo]) hc
        refine ⟨hQ _ (mem_boxCell.mp huo).2, hQ _ (mem_boxCell.mp hvo).2, ?_, ?_⟩
        · intro he
          exact hr (congrArg (fun w => w = some (j, s)) he)
        · by_cases he : D.code u = some (j, s)
          · exact ⟨s, Or.inl he⟩
          · by_cases he' : D.code v = some (j, s)
            · exact ⟨s, Or.inr he'⟩
            · exact (hr (propext ⟨fun h => (he h).elim, fun h => (he' h).elim⟩)).elim
    exact hbound.trans ((Nat.add_le_add C.radial ((D.each_inside j).trans (incidence_le_radial k))).trans_eq
      (by unfold geometryBudget; omega))

theorem core_refine {x : V → Fin k → ℝ} {c : Fin k → ℝ} {R : Fin k → List V}
    {a b : ℝ} (C : CutAt x c R a) (D : CutAt x c R b) (hb : 0 < b) (U : Finset V)
    (hU : Regular x U) (hM : (cellMarks R U).length ≤ widthBound k)
    (hmarks : cellMarks R U ≠ [])
    (hQ : ∀ v, inBox x c C.cutoff v → radius x c v ≤ 8 * b)
    (hhalf : ∀ z, 2 * occurrences (cellMarks R U)
      (fun v => v ∈ fiber (boxCell x c C.cutoff U) D.code z) ≤ (cellMarks R U).length) :
    let A := boxCell x c C.cutoff U
    A.Nonempty → Nonempty (PartitionTree (SparseNode x R) (RegularChild x R U) (SparseJoin x R) A) := by
  intro A hn
  have hsub : A ⊆ U := Finset.filter_subset _ _
  have hA := regular_boxCell hU c C.cutoff
  have hN := intermediate_node hM hsub (.inl hA)
    (one_radial_newEnds U A C.cutoff true (fun v hv => by simp [A, hv]) C.radial)
  have hreg (z : Code k) : Regular x (fiber A D.code z) :=
    regular_fiber hA c D.cutoff (cut_nonneg D hb) D.priority z
  refine PartitionTree.refine_fibers D.code hn hN (.inr ⟨c, D.cutoff, D.priority, cut_nonneg D hb,
    rfl, ?_, code_crossing_bound D A (fun v hv => hQ v (mem_boxCell.mp hv).2)⟩) ?_
  · intro S hS
    obtain ⟨_, z, rfl⟩ := mem_fibers.mp hS
    exact hreg z
  · intro z hz
    have h := child_of_half ((Finset.filter_subset _ _).trans hsub) (hreg z) hM hmarks (hhalf z)
      (fiber_newEnds C D U hQ z)
    refine ⟨.leaf hz (node_marks (Or.inl (hreg z)) ?_) h⟩
    have hh := h.2.2
    change (cellMarks R (fiber A D.code z)).length ≤ widthBound k at hh
    unfold widthBound at hh
    omega

theorem shell_refine {x : V → Fin k → ℝ} {c : Fin k → ℝ} {R : Fin k → List V}
    {a b : ℝ} (C : CutAt x c R a) (D : CutAt x c R b) (hb : 0 < b) (U : Finset V)
    (hU : Regular x U) (hM : (cellMarks R U).length ≤ widthBound k)
    (hmarks : cellMarks R U ≠ [])
    (hQ : ∀ v, inBox x c C.cutoff v → radius x c v ≤ 8 * b)
    (hhalf : 2 * occurrences (cellMarks R U) (fun v => ¬inBox x c D.cutoff v) ≤ (cellMarks R U).length) :
    let A := boxCell x c C.cutoff U \ boxCell x c D.cutoff U
    A.Nonempty → Nonempty (PartitionTree (SparseNode x R) (RegularChild x R U) (SparseJoin x R) A) := by
  intro A hn
  let O := boxCell x c C.cutoff U
  have hO := regular_boxCell hU c C.cutoff
  have hD := regular_boxCell hU c D.cutoff
  have hshape : CellShape x A := Or.inr ⟨_, _, hO, hD, rfl⟩
  have hsub : A ⊆ U := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have hnew := radial_newEnds U A C.cutoff D.cutoff false (fun v hv => by simp [A, hv]) C.radial D.radial
  have hN := intermediate_node hM hsub hshape hnew
  have hcode (z : Code k) (hz : (fiber A D.code z).Nonempty) :
      fiber A D.code z = fiber O D.code z := by
    obtain ⟨v, hv⟩ := hz
    have he : z ≠ none := by
      intro he
      have h := (mem_fiber.mp hv).1
      simp only [A, Finset.mem_sdiff, mem_boxCell] at h
      exact h.2 ⟨h.1.1, (D.code_zero v).mp ((mem_fiber.mp hv).2.trans he)⟩
    ext w
    simp only [A, O, mem_fiber, Finset.mem_sdiff, mem_boxCell]
    constructor
    · exact fun ⟨⟨hw, _⟩, h⟩ => ⟨hw, h⟩
    · rintro ⟨hw, h⟩
      exact ⟨⟨hw, fun hn => he (h.symm.trans ((D.code_zero w).mpr hn.2))⟩, h⟩
  have hreg (z : Code k) (hz : (fiber A D.code z).Nonempty) : Regular x (fiber A D.code z) := by
    rw [hcode z hz]
    exact regular_fiber hO c D.cutoff (cut_nonneg D hb) D.priority z
  refine PartitionTree.refine_fibers D.code hn hN (.inr ⟨c, D.cutoff, D.priority, cut_nonneg D hb,
    rfl, ?_, code_crossing_bound D A (fun v hv => hQ v (mem_boxCell.mp (Finset.mem_sdiff.mp hv).1).2)⟩) ?_
  · intro S hS
    obtain ⟨hSn, z, rfl⟩ := mem_fibers.mp hS
    exact hreg z hSn
  · intro z hz
    have hh : 2 * occurrences (cellMarks R U) (fun v => v ∈ fiber A D.code z) ≤
        (cellMarks R U).length := by
      have h := occurrences_mono (L := cellMarks R U) (p := fun v => v ∈ fiber A D.code z)
        (q := fun v => ¬inBox x c D.cutoff v) (fun v hv hv' hV =>
          (Finset.mem_sdiff.mp (mem_fiber.mp hv').1).2 (mem_boxCell.mpr ⟨mem_cellMarks hv, hV⟩))
      omega
    have h := child_of_half ((Finset.filter_subset _ _).trans hsub) (hreg z hz) hM hmarks hh
      (by
        change count (fun u v => u ∈ U ∧ v ∈ U ∧ crosses (fun v => v ∈ fiber A D.code z) u v) R ≤ _
        rw [hcode z hz]
        exact fiber_newEnds C D U hQ z)
    refine ⟨.leaf hz (node_marks (Or.inl (hreg z hz)) ?_) h⟩
    have hv := h.2.2
    change (cellMarks R (fiber A D.code z)).length ≤ widthBound k at hv
    unfold widthBound at hv
    omega

end

end DSPP.Sparse
