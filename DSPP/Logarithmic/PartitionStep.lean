import DSPP.Logarithmic.MaskTree
import DSPP.Logarithmic.CellBounds

open Classical

namespace DSPP.Logarithmic

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]

def HierarchyNode (x : V → Fin k → ℝ) (R : Fin k → List V) (S : Finset V) : Prop :=
  Describable x S ∧ (cellMarks R S).length ≤ 24 * cutBound k

def RegularChild (x : V → Fin k → ℝ) (R : Fin k → List V) (U S : Finset V) : Prop :=
  S ⊂ U ∧ Regular x S ∧ (cellMarks R S).length ≤ 16 * cutBound k

omit [Fintype V] in
theorem node_of_newEnds {x : V → Fin k → ℝ} {R : Fin k → List V} {U S : Finset V}
    (hS : S ⊆ U) (hd : Describable x S) (hU : (cellMarks R U).length ≤ 16 * cutBound k)
    (hnew : (∑ i, newEnds U S (R i)) ≤ 8 * cutBound k) : HierarchyNode x R S := by
  refine ⟨hd, ?_⟩
  rw [cellMarks_split R hS]
  have hIn := occurrences_le_length (cellMarks R U) (fun v => v ∈ S)
  omega

theorem child_of_half {x : V → Fin k → ℝ} {R : Fin k → List V} {U S : Finset V}
    (hS : S ⊆ U) (hbox : Regular x S) (hU : (cellMarks R U).length ≤ 16 * cutBound k)
    (hmarks : cellMarks R U ≠ [])
    (hhalf : 2 * occurrences (cellMarks R U) (fun v => v ∈ S) ≤ (cellMarks R U).length)
    (hnew : (∑ i, newEnds U S (R i)) ≤ 8 * cutBound k) :
    RegularChild x R U S := by
  refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hS, ?_⟩, hbox, ?_⟩
  · intro he
    rw [he] at hhalf
    have hall : occurrences (cellMarks R U) (fun v => v ∈ U) = (cellMarks R U).length := by
      rw [← occurrences_true]
      exact occurrences_eq fun _ hv => iff_true_intro (mem_cellMarks hv)
    have hpos := List.length_pos_iff_ne_nil.mpr hmarks
    omega
  · rw [cellMarks_split R hS]
    omega

omit [Fintype V] in
/-- Peel the signed codes in increasing order, keeping every intermediate interval. -/
theorem peel_codes (x : V → Fin k → ℝ) (c : Fin k → ℝ) (r : ℝ)
    (σ : Equiv.Perm (Fin k)) (D : Finset V) {Node Leaf : Finset V → Prop}
    (hNode : ∀ p q : ℤ, -(k : ℤ) ≤ p → p ≤ q → q ≤ k →
      Node (codeInterval D (cutCode x c r σ) p q))
    (hLeaf : ∀ p : ℤ, -(k : ℤ) ≤ p → p ≤ k →
      (codeInterval D (cutCode x c r σ) p p).Nonempty →
      Leaf (codeInterval D (cutCode x c r σ) p p)) (hn : D.Nonempty) :
    Nonempty (MaskTree Node Leaf D) := by
  let f := cutCode x c r σ
  let p := fun j : ℕ => (j : ℤ) - (k : ℤ)
  let A := fun j => codeInterval D f (p j) (p j)
  let B := fun j => codeInterval D f (p j) (k : ℤ)
  have hB : B 0 = D := by simpa [B, p, f] using codeInterval_full D x c r σ
  have hl (j : ℕ) : -(k : ℤ) ≤ p j := by dsimp [p]; omega
  have hu (j : ℕ) (hj : j ≤ 2 * k) : p j ≤ k := by dsimp [p]; omega
  have hsplit (j : ℕ) (hj : j < 2 * k) :
      Disjoint (A j) (B (j + 1)) ∧ A j ∪ B (j + 1) = B j := by
    have hsucc : p (j + 1) = p j + 1 := by dsimp [p]; omega
    constructor
    · rw [Finset.disjoint_left]
      intro v ha hb
      simp only [A, B, mem_codeInterval, hsucc] at ha hb
      omega
    · ext v
      simp only [A, B, Finset.mem_union, mem_codeInterval, hsucc]
      constructor
      · rintro (h | h)
        · exact ⟨h.1, h.2.1, h.2.2.trans (hu j hj.le)⟩
        · exact ⟨h.1, by omega, h.2.2⟩
      · intro h
        by_cases he : f v ≤ p j
        · exact Or.inl ⟨h.1, h.2.1, he⟩
        · exact Or.inr ⟨h.1, by omega, h.2.2⟩
  have hEnd : B (2 * k) = A (2 * k) := by
    have hpk : p (2 * k) = k := by dsimp [p]; omega
    rw [show B (2 * k) = codeInterval D f (p (2 * k)) k by rfl,
      show A (2 * k) = codeInterval D f (p (2 * k)) (p (2 * k)) by rfl, hpk]
  have htree := MaskTree.peel (2 * k) A B hsplit
    (fun j hj => hNode _ _ (hl j) (hu j hj.le) le_rfl)
    (fun j hj ht =>
      ⟨.leaf ht (hNode _ _ (hl j) le_rfl (hu j hj.le)) (hLeaf _ (hl j) (hu j hj.le) ht)⟩)
    (by rw [hEnd]
        intro ht
        exact ⟨.leaf ht (hNode _ _ (hl _) le_rfl (hu _ le_rfl)) (hLeaf _ (hl _) (hu _ le_rfl) ht)⟩)
  rw [hB] at htree
  exact htree hn

theorem peel_band_codes {x : V → Fin k → ℝ} {c : Fin k → ℝ} {R : Fin k → List V}
    {a : ℝ} (ha : 0 < a) (C : CutAt x c R a) {U : Finset V} (hU : Regular x U)
    (h16 : (cellMarks R U).length ≤ 16 * cutBound k) (hmarks : cellMarks R U ≠ [])
    (hc : CenterFromInput x c)
    {lo hi : Option ℝ} (hlo : Nonnegative lo) (hhi : Nonnegative hi)
    (hl : HasRadialBound x c R lo) (hh : HasRadialBound x c R hi)
    (hQ : ∀ v ∈ band U (radius x c) lo hi, radius x c v ≤ 4 * a)
    (hFinish : ∀ p : ℤ, (composite x U c lo hi C.r C.σ p p).Nonempty →
      Regular x (composite x U c lo hi C.r C.σ p p) ∧
      2 * occurrences (cellMarks R U)
        (fun v => v ∈ composite x U c lo hi C.r C.σ p p) ≤ (cellMarks R U).length)
    (hn : (band U (radius x c) lo hi).Nonempty) :
    Nonempty (MaskTree (HierarchyNode x R) (RegularChild x R U) (band U (radius x c) lo hi)) := by
  have hr : 0 ≤ C.r := (ha.trans C.lower).le
  have hs (p q : ℤ) : composite x U c lo hi C.r C.σ p q ⊆ U :=
    (codeInterval_subset _ _ _ _).trans (band_subset _ _ _ _)
  refine peel_codes x c C.r C.σ _ (fun p q hp hpq hq => ?_) (fun p _ _ hne => ?_) hn
  · exact node_of_newEnds (hs p q)
      (Or.inr ⟨U, c, lo, hi, C.r, C.σ, p, q, hU, hc, hlo, hhi, hr, hp, hpq, hq, rfl⟩)
      h16 (composite_newEnds C U hl hh hQ p q)
  · obtain ⟨hbox, hhalf⟩ := hFinish p hne
    exact child_of_half (hs p p) hbox h16 hmarks hhalf (composite_newEnds C U hl hh hQ p p)

def AtMostOnePosition (x : V → Fin k → ℝ) (R : Fin k → List V) (U : Finset V) : Prop :=
  ∀ u ∈ U, ∀ i, u ∈ R i → ∀ v ∈ U, ∀ j, v ∈ R j → x u = x v

def ContiguousPositions (x : V → Fin k → ℝ) (R : Fin k → List V) : Prop :=
  ∀ i (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hc : c < (R i).length),
    x ((R i)[a]'(by omega)) = x ((R i)[c]'hc) →
    x ((R i)[a]'(by omega)) = x ((R i)[b]'(by omega))

omit [NeZero k] in
theorem point_marks_le {x : V → Fin k → ℝ} {R : Fin k → List V}
    (hContig : ContiguousPositions x R) (S : Finset V) (c : Fin k → ℝ)
    (hS : ∀ v, v ∈ S ↔ x v = c) : (cellMarks R S).length ≤ 2 * k := by
  rw [cellMarks_length]
  suffices h : numPieces R S ≤ k by omega
  unfold numPieces
  calc
    _ ≤ ∑ _ : Fin k, 1 := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_contra! hg
      obtain ⟨a, b, d, hab, hbd, hd, ha, hb, hc⟩ :=
        exists_gap_of_two_pieces (U := S) (by omega : 2 ≤ (pieces S (R i)).length)
      have he := hContig i a b d hab.le hbd.le hd ((hS _).mp ha |>.trans ((hS _).mp hc).symm)
      exact hb ((hS _).mpr (he.symm.trans ((hS _).mp ha)))
    _ = k := by simp

omit [Fintype V] [DecidableEq V] [NeZero k] in
theorem reg_same {x : V → Fin k → ℝ} {S : Finset V} (hS : Regular x S) {v w : V}
    (h : x v = x w) : v ∈ S ↔ w ∈ S := by
  obtain ⟨A, _, hA⟩ := hS
  rw [hA, hA, h]

omit [Fintype V] [DecidableEq V] in
theorem exists_isolating_scale (U : Finset V) (ρ : V → ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ v ∈ U, 0 < ρ v → 2 * a < ρ v := by
  let P := (U.image ρ).filter (fun d => 0 < d)
  by_cases hP : P.Nonempty
  · have hm := Finset.mem_filter.mp (Finset.min'_mem P hP)
    refine ⟨P.min' hP / 3, by linarith [hm.2], fun v hv hr => ?_⟩
    have hle := Finset.min'_le P (ρ v) (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hv, hr⟩)
    linarith [hm.2]
  · refine ⟨1, by norm_num, fun v hv hr => ?_⟩
    exact (hP ⟨ρ v, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hv, hr⟩⟩).elim

omit [Fintype V] [DecidableEq V] in
theorem dyadic_cover (U : Finset V) (ρ : V → ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ J : ℕ, ∀ v ∈ U, ρ v ≤ 2 ^ J * a := by
  let d := ∑ v ∈ U, max (ρ v) 0
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (d / a) (by norm_num : (1 : ℝ) < 2)
  refine ⟨J, fun v hv => ?_⟩
  have hm : max (ρ v) 0 ≤ d := Finset.single_le_sum (f := fun w => max (ρ w) 0)
    (fun _ _ => le_max_right _ _) hv
  exact (le_max_left _ _).trans (hm.trans (le_of_lt ((div_lt_iff₀ ha).mp hJ)))

omit [Fintype V] in
theorem band_split (U : Finset V) (ρ : V → ℝ) (lo : Option ℝ) (r : ℝ)
    (hle : ∀ a, lo = some a → a ≤ r) :
    band U ρ lo (some r) ∪ band U ρ (some r) none = band U ρ lo none := by
  cases lo with
  | none =>
    ext v
    simp only [Finset.mem_union, mem_band, InBand, Option.elim_none, Option.elim_some,
      true_and, and_true]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      exact (le_or_gt (ρ v) r).imp (And.intro h) (And.intro h)
  | some a =>
    have h := hle a rfl
    ext v
    simp only [Finset.mem_union, mem_band, InBand, Option.elim_none, Option.elim_some, and_true]
    constructor
    · rintro (h₁ | h₂)
      · exact ⟨h₁.1, h₁.2.1⟩
      · exact ⟨h₂.1, h.trans_lt h₂.2⟩
    · rintro ⟨hv, ha⟩
      exact (le_or_gt (ρ v) r).imp (fun hr => ⟨hv, ha, hr⟩) (And.intro hv)

omit [Fintype V] [DecidableEq V] in
theorem band_disjoint (U : Finset V) (ρ : V → ℝ) (lo : Option ℝ) (r : ℝ) :
    Disjoint (band U ρ lo (some r)) (band U ρ (some r) none) := by
  rw [Finset.disjoint_left]
  intro v h₁ h₂
  exact not_lt_of_ge (mem_band.mp h₁).2.2 (mem_band.mp h₂).2.1

end

end DSPP.Logarithmic
