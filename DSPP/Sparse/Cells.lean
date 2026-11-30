import DSPP.Sparse.Cut
import DSPP.Sparse.Tree
import DSPP.Logarithmic.PartitionStep

open Classical

namespace DSPP.Sparse

open Logarithmic

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]

def boxCell (x : V → Fin k → ℝ) (c r : Fin k → ℝ) (U : Finset V) : Finset V :=
  U.filter (inBox x c r)

omit [Fintype V] [DecidableEq V] [NeZero k] in
@[simp] theorem mem_boxCell {x : V → Fin k → ℝ} {c r : Fin k → ℝ} {U : Finset V} {v : V} :
    v ∈ boxCell x c r U ↔ v ∈ U ∧ inBox x c r v := Finset.mem_filter

omit [Fintype V] [DecidableEq V] [NeZero k] in
theorem regular_boxCell {x : V → Fin k → ℝ} {U : Finset V} (hU : Regular x U)
    (c r : Fin k → ℝ) : Regular x (boxCell x c r U) := by
  have h := hU.filter_box (fun j => Set.Icc (c j - r j) (c j + r j)) fun j => inferInstance
  convert h using 1
  ext v
  simp only [mem_boxCell, Finset.mem_filter, inBox, Set.mem_Icc, abs_le]
  exact and_congr_right fun _ => forall_congr' fun j => by
    constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]

def CellShape (x : V → Fin k → ℝ) (A : Finset V) : Prop :=
  Regular x A ∨ ∃ B C, Regular x B ∧ Regular x C ∧ A = B \ C

def geometryBudget (k : ℕ) : ℕ := 2 * radialBound k

def widthBound (k : ℕ) : ℕ := 2 * geometryBudget k

theorem le_geometryBudget (k : ℕ) : k ≤ geometryBudget k := by
  unfold geometryBudget radialBound
  have h := Nat.mul_le_mul_left (500 * k) (show 1 ≤ τ k by have := two_le_τ k; omega)
  omega

theorem incidence_le_radial (k : ℕ) : incidenceBound k ≤ radialBound k := by
  unfold incidenceBound radialBound
  gcongr
  omega

def SparseNode (x : V → Fin k → ℝ) (R : Fin k → List V) (A : Finset V) : Prop :=
  CellShape x A ∧ numPieces R A ≤ widthBound k

def RegularChild (x : V → Fin k → ℝ) (R : Fin k → List V) (U A : Finset V) : Prop :=
  A ⊂ U ∧ Regular x A ∧ (cellMarks R A).length ≤ widthBound k

omit [NeZero k] in
theorem node_marks {x : V → Fin k → ℝ} {R : Fin k → List V} {A : Finset V}
    (hshape : CellShape x A) (hMA : (cellMarks R A).length ≤ 3 * geometryBudget k) :
    SparseNode x R A := by
  rw [cellMarks_length] at hMA
  exact ⟨hshape, by unfold widthBound; omega⟩

omit [NeZero k] in
theorem intermediate_node {x : V → Fin k → ℝ} {R : Fin k → List V} {U A : Finset V}
    (hU : (cellMarks R U).length ≤ widthBound k) (hsub : A ⊆ U) (hshape : CellShape x A)
    (hnew : count (fun u v => u ∈ U ∧ v ∈ U ∧ crosses (fun v => v ∈ A) u v) R ≤ geometryBudget k) :
    SparseNode x R A := by
  apply node_marks hshape
  rw [cellMarks_split R hsub, total_newEnds_eq]
  have hi := occurrences_le_length (cellMarks R U) (fun v => v ∈ A)
  unfold count at hnew
  unfold widthBound at hU
  omega

omit [Fintype V] [NeZero k] in
theorem child_of_half {x : V → Fin k → ℝ} {R : Fin k → List V} {U A : Finset V}
    (hsub : A ⊆ U) (hA : Regular x A) (hU : (cellMarks R U).length ≤ widthBound k)
    (hne : cellMarks R U ≠ [])
    (hhalf : 2 * occurrences (cellMarks R U) (fun v => v ∈ A) ≤ (cellMarks R U).length)
    (hnew : count (fun u v => u ∈ U ∧ v ∈ U ∧ crosses (fun v => v ∈ A) u v) R ≤ geometryBudget k) :
    RegularChild x R U A := by
  refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩, hA, ?_⟩
  · intro h
    rw [h] at hhalf
    have he : occurrences (cellMarks R U) (fun v => v ∈ U) = (cellMarks R U).length := by
      rw [← occurrences_true]
      exact occurrences_eq fun _ hv => iff_true_intro (mem_cellMarks hv)
    have hp := List.length_pos_iff_ne_nil.mpr hne
    omega
  · rw [cellMarks_split R hsub, total_newEnds_eq]
    unfold count at hnew
    unfold widthBound at hU ⊢
    omega

def clips (P Q : V → Prop) (u v : V) : Prop := crosses (fun v => P v ∧ Q v) u v

theorem crosses_clips (P Q : V → Prop) {u v : V} (h : clips P Q u v) :
    crosses P u v ∨ crosses Q u v := by
  by_cases hp : crosses P u v
  · exact Or.inl hp
  · right
    intro hq
    exact h (congrArg₂ And (not_ne_iff.mp hp) hq)

omit [NeZero k] in
theorem radial_newEnds {x : V → Fin k → ℝ} {c : Fin k → ℝ} {R : Fin k → List V}
    (U A : Finset V) (p q : Fin k → ℝ) (b : Bool)
    (hA : ∀ v ∈ U, v ∈ A ↔ inBox x c p v ∧ (if b then inBox x c q v else ¬inBox x c q v))
    (hp : count (crosses (inBox x c p)) R ≤ radialBound k)
    (hq : count (crosses (inBox x c q)) R ≤ radialBound k) :
    count (fun u v => u ∈ U ∧ v ∈ U ∧ crosses (fun v => v ∈ A) u v) R ≤ geometryBudget k := by
  unfold geometryBudget
  have hh := count_bound_add R (Q := crosses (inBox x c p)) (T := crosses (inBox x c q))
    (P := fun u v => u ∈ U ∧ v ∈ U ∧ crosses (fun v => v ∈ A) u v)
    (fun u v ⟨hu, hv, hc⟩ => by
      let S := fun v => if b then inBox x c q v else ¬inBox x c q v
      have h := crosses_imp_of_same (P := fun v => v ∈ A) (Q := fun v => inBox x c p v ∧ S v)
        (hA u hu) (hA v hv) hc
      rcases crosses_clips (inBox x c p) S h with h | h
      · exact Or.inl h
      · right
        cases b
        · exact fun he => h (congrArg Not he)
        · exact h)
  exact hh.trans ((Nat.add_le_add hp hq).trans_eq (by omega))

omit [Fintype V] [DecidableEq V] [NeZero k] in
theorem one_radial_newEnds {x : V → Fin k → ℝ} {c : Fin k → ℝ} {R : Fin k → List V}
    (U A : Finset V) (p : Fin k → ℝ) (b : Bool)
    (hA : ∀ v ∈ U, v ∈ A ↔ (if b then inBox x c p v else ¬inBox x c p v))
    (hp : count (crosses (inBox x c p)) R ≤ radialBound k) :
    count (fun u v => u ∈ U ∧ v ∈ U ∧ crosses (fun v => v ∈ A) u v) R ≤ geometryBudget k := by
  unfold geometryBudget
  have hh := count_mono R (P := fun u v => u ∈ U ∧ v ∈ U ∧ crosses (fun v => v ∈ A) u v)
    (Q := crosses (inBox x c p)) (fun u v ⟨hu, hv, hc⟩ => by
      have h := crosses_imp_of_same (P := fun v => v ∈ A)
        (Q := fun v => if b then inBox x c p v else ¬inBox x c p v) (hA u hu) (hA v hv) hc
      cases b
      · exact fun he => h (congrArg Not he)
      · exact h)
  exact hh.trans (hp.trans (by omega))

theorem regular_fiber {x : V → Fin k → ℝ} {U : Finset V} (hU : Regular x U)
    (c r : Fin k → ℝ) (hr : ∀ j, 0 ≤ r j) (σ : Equiv.Perm (Fin k)) (z : Code k) :
    Regular x (fiber U (cutoffCode x c r σ) z) := by
  cases z with
  | none =>
    have he : fiber U (cutoffCode x c r σ) none = boxCell x c r U := by
      ext v
      simp [cutoffCode_none]
    rw [he]
    exact regular_boxCell hU _ _
  | some p =>
    obtain ⟨j, b⟩ := p
    let S := fun q => if q = j then
      if b then Set.Ioi (c q + r q) else Set.Iio (c q - r q)
      else if σ q < σ j then Set.Icc (c q - r q) (c q + r q) else Set.univ
    have ho (q : Fin k) : (S q).OrdConnected := by
      unfold S
      split_ifs <;> infer_instance
    have h := hU.filter_box S ho
    convert h using 1
    ext v
    simp only [mem_fiber, Finset.mem_filter, cutoffCode, signedCode_some]
    apply and_congr_right
    intro _
    have he (q : Fin k) (hq : σ q < σ j) :
        c q - r q ≤ x v q ∧ x v q ≤ c q + r q ↔
          signedStatus (r q) (x v q - c q) = none := by
      rw [signedStatus_none, abs_le]
      constructor <;> intro h <;> constructor <;> linarith only [h.1, h.2]
    have hside : x v j ∈ S j ↔ signedStatus (r j) (x v j - c j) = some b := by
      cases b
      · simp only [S, ↓reduceIte, Bool.false_eq_true, Set.mem_Iio, signedStatus_false (hr j)]
        constructor <;> intro h <;> linarith only [h]
      · simp only [S, ↓reduceIte, Set.mem_Ioi, signedStatus_true]
        constructor <;> intro h <;> linarith only [h]
    constructor
    · rintro ⟨hj, hmin⟩ q
      by_cases hqj : q = j
      · subst q
        exact hside.mpr hj
      · by_cases hq : σ q < σ j
        · simpa only [S, ite_eq_right hqj, ite_eq_left hq, Set.mem_Icc] using (he q hq).mpr (hmin q hq)
        · simp [S, hqj, hq]
    · intro hall
      refine ⟨hside.mp (hall j), fun q hq => (he q hq).mp ?_⟩
      have hqj : q ≠ j := by intro h; simp [h] at hq
      simpa only [S, ite_eq_right hqj, ite_eq_left hq, Set.mem_Icc] using hall q

def crossChildren (U : Finset V) (children : Finset (Finset V)) (u v : V) : Prop :=
  u ∈ U ∧ v ∈ U ∧ ∃ A ∈ children, ∃ B ∈ children, A ≠ B ∧ u ∈ A ∧ v ∈ B

omit [Fintype V] [NeZero k] in
theorem crossChildren_fibers {U : Finset V} {f : V → Code k} {u v : V}
    (h : crossChildren U (fibers U f) u v) : u ∈ U ∧ v ∈ U ∧ f u ≠ f v := by
  obtain ⟨hu, hv, A, hA, B, hB, hne, hAu, hBv⟩ := h
  obtain ⟨_, a, rfl⟩ := mem_fibers.mp hA
  obtain ⟨_, b, rfl⟩ := mem_fibers.mp hB
  exact ⟨hu, hv, fun he => hne (congrArg (fiber U f)
    ((mem_fiber.mp hAu).2.symm.trans (he.trans (mem_fiber.mp hBv).2)))⟩

theorem code_crossing_bound {x : V → Fin k → ℝ} {c : Fin k → ℝ} {R : Fin k → List V}
    {a : ℝ} (C : CutAt x c R a) (A : Finset V)
    (hA : ∀ v ∈ A, radius x c v ≤ 8 * a) :
    count (crossChildren A (fibers A C.code)) R ≤ sparseCrossingBound k :=
  (count_mono R (fun _ _ h => by
    obtain ⟨hu, hv, hne⟩ := crossChildren_fibers h
    exact ⟨hA _ hu, hA _ hv, hne⟩)).trans C.total_inside

end

end DSPP.Sparse
