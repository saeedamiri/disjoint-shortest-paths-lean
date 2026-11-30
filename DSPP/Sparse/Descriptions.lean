import DSPP.Sparse.Hierarchy

namespace DSPP.Sparse

open Logarithmic

/-- Unbounded, impossible, or a threshold supplied by an input value. The
impossible test retains a side even if every input value lies outside it. -/
abbrev SideIndex (V : Type*) := Option (Option V)

abbrev BoxDescription (V : Type*) (k : ℕ) :=
  (Fin k → SideIndex V) × (Fin k → SideIndex V)

abbrev CellDescription (V : Type*) (k : ℕ) :=
  BoxDescription V k × Option (BoxDescription V k)

abbrev SplitDescription (V : Type*) (k : ℕ) :=
  (CellDescription V k × CellDescription V k) ⊕ (BoxDescription V k × Equiv.Perm (Fin k))

abbrev Comparisons (V : Type*) (k : ℕ) := Fin k → V → V → Bool

def Comparisons.Correct {V : Type*} {k : ℕ} (T : Comparisons V k) (x : V → Fin k → ℝ) : Prop :=
  ∀ j u v, T j u v = true ↔ x u j ≤ x v j

def sideTest {V : Type*} (test : V → Bool) : SideIndex V → Bool
  | none => true
  | some none => false
  | some (some bound) => test bound

namespace Comparisons

variable {V : Type*} {k : ℕ} (T : Comparisons V k)

def lower (D : BoxDescription V k) (v : V) (j : Fin k) : Bool :=
  sideTest (fun w => T j w v) (D.1 j)

def upper (D : BoxDescription V k) (v : V) (j : Fin k) : Bool :=
  sideTest (fun w => T j v w) (D.2 j)

def boxTest (D : BoxDescription V k) (v : V) : Bool :=
  (List.finRange k).all fun j => T.lower D v j && T.upper D v j

def boxMask [Fintype V] (D : BoxDescription V k) : Finset V :=
  Finset.univ.filter fun v => T.boxTest D v = true

def cellMask [Fintype V] [DecidableEq V] (D : CellDescription V k) : Finset V :=
  D.2.elim (T.boxMask D.1) fun E => T.boxMask D.1 \ T.boxMask E

def state (D : BoxDescription V k) (v : V) (j : Fin k) : Option Bool :=
  if T.upper D v j then if T.lower D v j then none else some false else some true

/-- Evaluate the signed code by scanning priority ranks using only input comparisons. -/
def codeTest (D : BoxDescription V k) (σ : Equiv.Perm (Fin k)) (v : V) : Code k :=
  (Fin.find? fun i => (T.state D v (σ.symm i)).isSome).bind fun i =>
    (T.state D v (σ.symm i)).map fun b => (σ.symm i, b)

def cells [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  (Finset.univ.image T.cellMask).erase ∅

def regularCells [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  (Finset.univ.image T.boxMask).erase ∅

def splitFamily [Fintype V] [DecidableEq V] (U : Finset V) :
    SplitDescription V k → Finset (Finset V)
  | .inl (A, B) => {T.cellMask A, T.cellMask B}
  | .inr (D, σ) => fibers U (T.codeTest D σ)

def splitCandidates [Fintype V] [DecidableEq V] (U : Finset V) : Finset (Finset (Finset V)) :=
  Finset.univ.image (T.splitFamily U)

end Comparisons

section Proofs

open Classical

variable {V : Type*} {k : ℕ} [Fintype V] [DecidableEq V]
  {T : Comparisons V k} {x : V → Fin k → ℝ}

omit [Fintype V] [DecidableEq V] in
theorem codeTest_eq (T : Comparisons V k) (D : BoxDescription V k) (σ : Equiv.Perm (Fin k))
    (v : V) : T.codeTest D σ v = signedCode (T.state D v) σ := by
  let A := fun i => (T.state D v (σ.symm i)).isSome
  unfold Comparisons.codeTest
  cases he : Fin.find? A with
  | none =>
    change none = signedCode (T.state D v) σ
    symm
    apply signedCode_none.mpr
    intro j
    cases hj : T.state D v j with
    | none => rfl
    | some b =>
      have hx : ∃ i, A i := ⟨σ j, by simp [A, hj]⟩
      rw [Fin.find?_eq_some_find_of_exists hx] at he
      contradiction
  | some i =>
    have hi : i ∈ Fin.find? A := by rw [he]; simp
    obtain ⟨hyes, hbefore⟩ := Fin.mem_find?_iff.mp hi
    let j := σ.symm i
    cases hs : T.state D v j with
    | none => simp [A, j, hs] at hyes
    | some b =>
      change (T.state D v j).map (fun b => (j, b)) = signedCode (T.state D v) σ
      rw [hs, Option.map_some]
      symm
      apply signedCode_some.mpr
      refine ⟨hs, fun q hq => ?_⟩
      have hlt : σ q < i := by simpa [j] using hq
      cases ht : T.state D v q with
      | none => rfl
      | some a => exact (hbefore (σ q) hlt (by simp [A, ht])).elim

omit [DecidableEq V] in
theorem exists_side_lower (hT : T.Correct x) (j : Fin k) (b : ℝ) :
    ∃ d : SideIndex V, ∀ v, sideTest (fun w => T j w v) d = true ↔ b ≤ x v j := by
  let U := Finset.univ.filter fun v => b ≤ x v j
  by_cases hn : U.Nonempty
  · obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image U (fun v => x v j) hn
    refine ⟨some (some w), fun v => (hT j w v).trans ⟨?_, ?_⟩⟩
    · exact (Finset.mem_filter.mp hw).2.trans
    · exact fun hv => hmin v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
  · refine ⟨some none, fun v => ?_⟩
    have h : ¬b ≤ x v j := fun hv => hn ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    simp [sideTest, h]

omit [DecidableEq V] in
theorem exists_side_upper (hT : T.Correct x) (j : Fin k) (b : ℝ) :
    ∃ d : SideIndex V, ∀ v, sideTest (fun w => T j v w) d = true ↔ x v j ≤ b := by
  let U := Finset.univ.filter fun v => x v j ≤ b
  by_cases hn : U.Nonempty
  · obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image U (fun v => x v j) hn
    refine ⟨some (some w), fun v => (hT j v w).trans ⟨?_, ?_⟩⟩
    · exact fun h => h.trans (Finset.mem_filter.mp hw).2
    · exact fun hv => hmax v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
  · refine ⟨some none, fun v => ?_⟩
    have h : ¬x v j ≤ b := fun hv => hn ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    simp [sideTest, h]

omit [DecidableEq V] in
theorem exists_code_description (hT : T.Correct x) (c r : Fin k → ℝ)
    (σ : Equiv.Perm (Fin k)) :
    ∃ D : BoxDescription V k, ∀ v, T.codeTest D σ v = cutoffCode x c r σ v := by
  choose lo hlo using fun j => exists_side_lower hT j (c j - r j)
  choose hi hhi using fun j => exists_side_upper hT j (c j + r j)
  refine ⟨(lo, hi), fun v => ?_⟩
  rw [codeTest_eq, cutoffCode]
  congr 1
  funext j
  have hl := hlo j v
  have hu := hhi j v
  change T.lower (lo, hi) v j = true ↔ _ at hl
  change T.upper (lo, hi) v j = true ↔ _ at hu
  by_cases hb : r j < x v j - c j
  · have hb' : T.upper (lo, hi) v j ≠ true := hu.not.mpr (by linarith only [hb])
    simp [Comparisons.state, hb, hb', signedStatus]
  · have hb' : T.upper (lo, hi) v j = true := hu.mpr (by linarith only [hb])
    by_cases hd : r j < -(x v j - c j)
    · have hd' : T.lower (lo, hi) v j ≠ true := hl.not.mpr (by linarith only [hd])
      rw [Comparisons.state, ite_eq_left hb', ite_eq_right hd', signedStatus,
        ite_eq_right hb, ite_eq_left hd]
    · have hd' : T.lower (lo, hi) v j = true := hl.mpr (by linarith only [hd])
      rw [Comparisons.state, ite_eq_left hb', ite_eq_left hd', signedStatus,
        ite_eq_right hb, ite_eq_right hd]

omit [DecidableEq V] in
theorem exists_coordinate_description (hT : T.Correct x) (j : Fin k)
    (A : Set ℝ) (hA : A.OrdConnected) :
    ∃ L H : SideIndex V, ∀ v,
      (sideTest (fun w => T j w v) L && sideTest (fun w => T j v w) H) = true ↔ x v j ∈ A := by
  let U := Finset.univ.filter fun v => x v j ∈ A
  by_cases hn : U.Nonempty
  · obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image U (fun v => x v j) hn
    obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image U (fun v => x v j) hn
    refine ⟨some (some u), some (some w), fun v => ?_⟩
    simp only [sideTest, Bool.and_eq_true, hT j]
    refine ⟨fun h => hA.out (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hw).2 h, fun h => ?_⟩
    have hv : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    exact ⟨hmin v hv, hmax v hv⟩
  · refine ⟨some none, none, fun v => ?_⟩
    have h : x v j ∉ A := fun hv => hn ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    simp [sideTest, h]

omit [DecidableEq V] in
theorem exists_box_description (hT : T.Correct x) {U : Finset V} (hU : Regular x U) :
    ∃ D : BoxDescription V k, T.boxMask D = U := by
  obtain ⟨A, hA, hU⟩ := hU
  choose L H h using fun j => exists_coordinate_description hT j (A j) (hA j)
  refine ⟨(L, H), ?_⟩
  ext v
  rw [hU]
  simp only [Comparisons.boxMask, Finset.mem_filter, Finset.mem_univ, true_and,
    Comparisons.boxTest, List.all_eq_true, List.mem_finRange, true_implies,
    Comparisons.lower, Comparisons.upper]
  exact forall_congr' (h · v)

theorem exists_cell_description (hT : T.Correct x) {U : Finset V} (hU : CellShape x U) :
    ∃ D : CellDescription V k, T.cellMask D = U := by
  rcases hU with hr | ⟨A, B, hA, hB, rfl⟩
  · obtain ⟨D, hD⟩ := exists_box_description hT hr
    exact ⟨(D, none), hD⟩
  · obtain ⟨D, hD⟩ := exists_box_description hT hA
    obtain ⟨E, hE⟩ := exists_box_description hT hB
    exact ⟨(D, some E), congrArg₂ (· \ ·) hD hE⟩

theorem cell_mem_of_shape (hT : T.Correct x) {U : Finset V} (hne : U.Nonempty)
    (hU : CellShape x U) : U ∈ T.cells := by
  obtain ⟨D, hD⟩ := exists_cell_description hT hU
  exact Finset.mem_erase.mpr ⟨hne.ne_empty, Finset.mem_image.mpr ⟨D, Finset.mem_univ _, hD⟩⟩

theorem cellDescription_card (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Fintype.card (CellDescription V k) =
      ((Fintype.card V + 2) ^ k) ^ 2 * (((Fintype.card V + 2) ^ k) ^ 2 + 1) := by
  simp [CellDescription, BoxDescription, SideIndex, pow_two, Nat.add_assoc]

theorem cells_bound (T : Comparisons V k) :
    T.cells.card ≤ Fintype.card (CellDescription V k) := by
  have h : (Finset.univ.image T.cellMask).card ≤ (Finset.univ : Finset (CellDescription V k)).card :=
    Finset.card_image_le
  unfold Comparisons.cells
  simpa only [Finset.card_univ] using (Finset.card_le_card (Finset.erase_subset _ _)).trans h

theorem splitDescription_card (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Fintype.card (SplitDescription V k) = Fintype.card (CellDescription V k) ^ 2 +
      ((Fintype.card V + 2) ^ k) ^ 2 * k.factorial := by
  simp [SplitDescription, BoxDescription, SideIndex, pow_two, Nat.add_assoc, Fintype.card_perm]

theorem splitCandidates_bound (T : Comparisons V k) (U : Finset V) :
    (T.splitCandidates U).card ≤ Fintype.card (SplitDescription V k) := by
  have h : (Finset.univ.image (T.splitFamily U)).card ≤
      (Finset.univ : Finset (SplitDescription V k)).card := Finset.card_image_le
  unfold Comparisons.splitCandidates
  simpa only [Finset.card_univ] using h

theorem sparseSplit_mem [NeZero k] (hT : T.Correct x) {R : Fin k → List V}
    {U : Finset V} {children : Finset (Finset V)} (hp : Partition U children)
    (hshape : ∀ A ∈ children, CellShape x A) (hj : SparseJoin x R U children) :
    children ∈ T.splitCandidates U := by
  rcases hj with hbin | ⟨c, r, σ, _, hchildren, _, _⟩
  · have hne : children.Nonempty := by
      obtain ⟨v, hv⟩ := hp.parent_nonempty
      rw [← hp.cover] at hv
      obtain ⟨A, hA, _⟩ := Finset.mem_biUnion.mp hv
      exact ⟨A, hA⟩
    have htwo : children.card = 2 := by
      by_contra he
      have hone : children.card = 1 := by have := hne.card_pos; omega
      obtain ⟨A, hA⟩ := Finset.card_eq_one.mp hone
      have hpr := hp.child_proper A (by simp [hA])
      have he : children.biUnion id = A := by rw [hA]; ext v; simp
      exact (Finset.ssubset_iff_subset_ne.mp hpr).2 (he.symm.trans hp.cover)
    obtain ⟨A, B, _, hAB⟩ := Finset.card_eq_two.mp htwo
    obtain ⟨D, hD⟩ := exists_cell_description hT (hshape A (by simp [hAB]))
    obtain ⟨E, hE⟩ := exists_cell_description hT (hshape B (by simp [hAB]))
    exact Finset.mem_image.mpr ⟨.inl (D, E), Finset.mem_univ _, by simp [Comparisons.splitFamily, hD, hE, hAB]⟩
  · obtain ⟨D, hD⟩ := exists_code_description hT c r σ
    exact Finset.mem_image.mpr ⟨.inr (D, σ), Finset.mem_univ _, by
      rw [hchildren]
      exact congrArg (fibers U) (funext hD)⟩

end Proofs

end DSPP.Sparse
