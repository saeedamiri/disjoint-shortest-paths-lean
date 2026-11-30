import DSPP.Logarithmic.Marks
import DSPP.Correctness.Lists

open Classical

namespace DSPP.Logarithmic

noncomputable section

variable {α β : Type*}

/-- Counting occurrences in a list, preserving their multiplicities. -/
def occurrences (L : List α) (p : α → Prop) : ℕ :=
  L.countP (fun a => decide (p a))

theorem occurrences_cons (a : α) (L : List α) (p : α → Prop) :
    occurrences (a :: L) p = (if p a then 1 else 0) + occurrences L p := by
  unfold occurrences
  rw [List.countP_cons]
  by_cases h : p a <;> simp [h, Nat.add_comm]

theorem occurrences_mono {L : List α} {p q : α → Prop}
    (h : ∀ a ∈ L, p a → q a) : occurrences L p ≤ occurrences L q := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hL := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    have ha := h a List.mem_cons_self
    rw [occurrences_cons, occurrences_cons]
    by_cases hp : p a
    · simp [hp, ha hp, hL]
    · by_cases hq : q a <;> simp [hp, hq] <;> omega

theorem occurrences_eq {L : List α} {p q : α → Prop}
    (h : ∀ a ∈ L, p a ↔ q a) : occurrences L p = occurrences L q :=
  le_antisymm (occurrences_mono fun a ha => (h a ha).mp)
    (occurrences_mono fun a ha => (h a ha).mpr)

theorem occurrences_true (L : List α) : occurrences L (fun _ => True) = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => simp_all [occurrences]

theorem occurrences_zero {L : List α} {p : α → Prop} (h : ∀ a ∈ L, ¬ p a) :
    occurrences L p = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hL := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    simp [occurrences, h a List.mem_cons_self, occurrences] at hL ⊢
    exact hL

theorem occurrences_compl (L : List α) (p : α → Prop) :
    occurrences L p + occurrences L (fun a => ¬ p a) = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [occurrences_cons, occurrences_cons, List.length_cons]
    by_cases h : p a
    · rw [ite_eq_left h, ite_eq_right (not_not_intro h)]
      omega
    · rw [ite_eq_right h, ite_eq_left h]
      omega

theorem occurrences_le_length (L : List α) (p : α → Prop) : occurrences L p ≤ L.length := by
  rw [← occurrences_true]
  exact occurrences_mono fun _ _ _ => trivial

/-- The first marked value whose lower closed ray contains a strict majority.
Its two strict sides each contain at most half the occurrences. -/
theorem exists_weighted_median [LinearOrder β] (L : List α) (hL : L ≠ []) (f : α → β) :
    ∃ a ∈ L, L.length < 2 * occurrences L (fun b => f b ≤ f a) ∧
      2 * occurrences L (fun b => f b < f a) ≤ L.length ∧
      2 * occurrences L (fun b => f a < f b) ≤ L.length ∧
      ∀ b ∈ L, L.length < 2 * occurrences L (fun u => f u ≤ f b) → f a ≤ f b := by
  let S := L.toFinset.image f
  have hS : S.Nonempty := by simpa [S] using hL
  let A := S.filter fun t => L.length < 2 * occurrences L (fun b => f b ≤ t)
  have hA : A.Nonempty := by
    refine ⟨S.max' hS, Finset.mem_filter.mpr ⟨Finset.max'_mem _ _, ?_⟩⟩
    have he : occurrences L (fun b => f b ≤ S.max' hS) = L.length := by
      rw [← occurrences_true]
      refine occurrences_eq fun b hb => iff_true_intro ?_
      exact Finset.le_max' S _ (Finset.mem_image.mpr ⟨b, by simpa using hb, rfl⟩)
    rw [he]
    have := List.length_pos_iff_ne_nil.mpr hL
    omega
  let m := A.min' hA
  have hm' : m ∈ A := Finset.min'_mem A hA
  have hm := Finset.mem_filter.mp hm'
  obtain ⟨a, ha, ham⟩ := Finset.mem_image.mp hm.1
  have ham' : a ∈ L := List.mem_toFinset.mp ha
  refine ⟨a, ham', by simpa only [ham] using hm.2, ?_, ?_, ?_⟩
  · rw [ham]
    let T := S.filter fun t => t < m
    by_cases hT : T.Nonempty
    · let t := T.max' hT
      have ht := Finset.mem_filter.mp (Finset.max'_mem T hT)
      have hmax : occurrences L (fun b => f b < m) =
          occurrences L (fun b => f b ≤ t) := by
        apply occurrences_eq
        intro b hb
        constructor
        · intro h
          exact Finset.le_max' T _ (Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨b, List.mem_toFinset.mpr hb, rfl⟩, h⟩)
        · exact fun h => h.trans_lt ht.2
      rw [hmax]
      by_contra! h
      exact (not_le_of_gt ht.2) (Finset.min'_le A _ (Finset.mem_filter.mpr ⟨ht.1, h⟩))
    · rw [occurrences_zero (fun b hb h => hT
        ⟨f b, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨b, List.mem_toFinset.mpr hb, rfl⟩, h⟩⟩)]
      simp
  · rw [ham]
    have hc := occurrences_compl L (fun b => f b ≤ m)
    simp only [not_le] at hc
    have h := hm.2
    change L.length < 2 * occurrences L (fun b => f b ≤ m) at h
    omega
  · intro b hb ht
    rw [ham]
    exact Finset.min'_le A _ (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨b, List.mem_toFinset.mpr hb, rfl⟩, ht⟩)

variable {V : Type*} [DecidableEq V] {k : ℕ}

/-- The list of all mark incidences in the cell, retaining both singleton ends. -/
def cellMarks (R : Fin k → List V) (U : Finset V) : List V :=
  (List.ofFn fun i => marks U (R i)).flatten

theorem cellMarks_length [Fintype V] (R : Fin k → List V) (U : Finset V) :
    (cellMarks R U).length = 2 * numPieces R U := by
  rw [cellMarks, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact total_marks_eq_two_mul_pieces U R

theorem mem_cellMarks {R : Fin k → List V} {U : Finset V} {v : V} (hv : v ∈ cellMarks R U) :
    v ∈ U := by
  obtain ⟨S, hS, hs⟩ := List.mem_flatten.mp hv
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hS
  exact marks_mem hs

theorem cellMarks_split (R : Fin k → List V) {U S : Finset V} (hS : S ⊆ U) :
    (cellMarks R S).length =
      occurrences (cellMarks R U) (fun v => v ∈ S) + ∑ i, newEnds U S (R i) := by
  simp only [cellMarks, List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  simp_rw [marks_split hS, Finset.sum_add_distrib]
  congr 1
  simp only [occurrences, List.countP_flatten, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, inheritedMarks]
  refine Finset.sum_congr rfl fun i _ => List.countP_congr fun v _ => ?_
  simp only [decide_eq_true_eq]

theorem cellMarks_ne_nil [Fintype V] {R : Fin k → List V} {U : Finset V} {i : Fin k} {v : V}
    (hv : v ∈ U) (hi : v ∈ R i) : cellMarks R U ≠ [] := by
  have hm : v ∈ (pieces U (R i)).flatten := by
    rw [flatten_pieces]
    exact List.mem_filter.mpr ⟨hi, by simpa⟩
  obtain ⟨S, hS, _⟩ := List.mem_flatten.mp hm
  have hp : 0 < (pieces U (R i)).length :=
    List.length_pos_iff_ne_nil.mpr (by intro h; simp [h] at hS)
  have hle : (pieces U (R i)).length ≤ numPieces R U :=
    Finset.single_le_sum (f := fun j => (pieces U (R j)).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  intro h
  have he := cellMarks_length R U
  rw [h, List.length_nil] at he
  omega

theorem cellMarks_univ_le [Fintype V] (R : Fin k → List V) :
    (cellMarks R Finset.univ).length ≤ 2 * k := by
  simp only [cellMarks, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  calc
    _ ≤ ∑ _ : Fin k, 2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa [marks_eq_two_mul_pieces, PiecesProof.bdArcs] using
        PiecesProof.two_mul_pieces_le (Finset.univ : Finset V) (R i)
    _ = 2 * k := by simp [mul_comm]

end

end DSPP.Logarithmic

