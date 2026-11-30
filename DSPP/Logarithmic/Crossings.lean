import DSPP.Logarithmic.Filled

open Classical

namespace DSPP.Logarithmic

noncomputable section

variable {α : Type*}

def countArcs (P : α → α → Prop) (R : List α) : ℕ :=
  (arcs R).countP fun e => decide (P e.1 e.2)

theorem countArcs_real (P : α → α → Prop) (R : List α) :
    (countArcs P R : ℝ) = arcSum (fun u v => indicator (P u v)) R := by
  unfold countArcs arcSum
  induction arcs R with
  | nil => simp
  | cons e L ih =>
    by_cases h : P e.1 e.2 <;> simp [h, indicator, ih, add_comm]

theorem RadiusGrid.weighted_arcSum {a b : ℝ} {excluded : Finset ℝ}
    (grid : RadiusGrid a b excluded) (hab : a < b) (f : ℝ → α → α → ℝ) (R : List α) :
    grid.weighted (fun r => arcSum (f r) R) =
      arcSum (fun u v => grid.weighted (fun r => f r u v)) R := by
  induction R with
  | nil => simp [grid.weighted_const hab]
  | cons u R ih =>
    cases R with
    | nil => simp [grid.weighted_const hab]
    | cons v R => simp only [arcSum_cons_cons, grid.weighted_add, ih]

theorem RadiusGrid.weighted_radial_arc {a b : ℝ} {excluded : Finset ℝ}
    (grid : RadiusGrid a b excluded) (hab : a < b) {u v : ℝ} (hu : u ∈ excluded) (hv : v ∈ excluded) :
    grid.weighted (fun r => indicator ((u ≤ r) ≠ (v ≤ r))) ≤ |v - u| := by
  have hmin : min u v ∈ excluded := by
    rcases le_total u v with h | h
    · simpa only [min_eq_left h] using hu
    · simpa only [min_eq_right h] using hv
  have hmax : max u v ∈ excluded := by
    rcases le_total u v with h | h
    · simpa only [max_eq_right h] using hv
    · simpa only [max_eq_left h] using hu
  have hle : grid.weighted (fun r => indicator ((u ≤ r) ≠ (v ≤ r))) ≤
      grid.weighted (fun r => indicator (min u v < r ∧ r < max u v)) := by
    apply grid.weighted_mono _ _ hab
    intro r _ _ hr
    apply indicator_mono
    have hru : r ≠ u := fun h => hr (h ▸ hu)
    have hrv : r ≠ v := fun h => hr (h ▸ hv)
    intro h
    by_cases hur : u ≤ r
    · by_cases hvr : v ≤ r
      · exact (h (propext ⟨fun _ => hvr, fun _ => hur⟩)).elim
      · exact ⟨(min_le_left u v).trans_lt (lt_of_le_of_ne hur hru.symm),
          (lt_of_not_ge hvr).trans_le (le_max_right u v)⟩
    · by_cases hvr : v ≤ r
      · exact ⟨(min_le_right u v).trans_lt (lt_of_le_of_ne hvr hrv.symm),
          (lt_of_not_ge hur).trans_le (le_max_left u v)⟩
      · exact (h (propext ⟨fun hp => (hur hp).elim, fun hp => (hvr hp).elim⟩)).elim
  exact hle.trans ((grid.weighted_interval hmin hmax (min_le_max (a := u) (b := v))).trans_eq
    (by rw [max_sub_min_eq_abs', abs_sub_comm]))

theorem FilledInterval.core_chain {Q : α → Prop} {R : List α} (F : FilledInterval Q R)
    {rel : α → α → Prop} (hR : R.IsChain rel) : F.core.IsChain rel := by
  rw [F.decompose, List.append_assoc] at hR
  exact hR.right_of_append.left_of_append

theorem FilledInterval.core_ends {Q : α → Prop} {R : List α} (F : FilledInterval Q R)
    {u : α} {T : List α} (h : F.core = u :: T) : Q u ∧ Q (T.getLastD u) := by
  constructor
  · exact F.first_hit u (by simp [h])
  · apply F.last_hit
    rw [h]
    have hl : (u :: T).getLast? = some ((u :: T).getLastD u) := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (List.cons_ne_nil u T)]
      rfl
    rw [hl, List.getLastD_cons]
    simp

theorem crossing_prefix (code : α → ℤ) (p : ℤ) (R : List α) :
    countArcs (fun u v => crosses (fun a => code a ≤ p) u v) R ≤
      2 * countArcs (fun u v => code u < code v) R + 1 := by
  let P := fun u => code u ≤ p
  let ex := fun u v => indicator (P u ∧ ¬ P v)
  let en := fun u v => indicator (¬ P u ∧ P v)
  have hcross : arcSum (fun u v => indicator (crosses P u v)) R = arcSum ex R + arcSum en R := by
    rw [← arcSum_add]
    apply arcSum_congr
    intro u v _
    by_cases hu : P u <;> by_cases hv : P v <;> simp [ex, en, indicator, crosses, hu, hv]
  have hinc : arcSum ex R ≤ arcSum (fun u v => indicator (code u < code v)) R := by
    apply arcSum_mono
    intro u v _
    apply indicator_mono
    exact fun h => h.1.trans_lt (lt_of_not_ge h.2)
  have himb : arcSum en R ≤ arcSum ex R + 1 := by
    cases R with
    | nil => simp
    | cons u T =>
      have he : arcSum en (u :: T) - arcSum ex (u :: T) =
          indicator (P (T.getLastD u)) - indicator (P u) := by
        rw [← sum_arc_differences (fun a => indicator (P a)) u T]
        change _ = arcSum (fun a b => indicator (P b) - indicator (P a)) (u :: T)
        rw [sub_eq_iff_eq_add, ← arcSum_add]
        apply arcSum_congr
        intro a b _
        by_cases ha : P a <;> by_cases hb : P b <;> simp [en, ex, indicator, ha, hb]
      linarith [indicator_le_one (P (T.getLastD u)), indicator_nonneg (P u)]
  have h : (countArcs (fun u v => crosses P u v) R : ℝ) ≤
      2 * (countArcs (fun u v => code u < code v) R : ℝ) + 1 := by
    rw [countArcs_real, countArcs_real, hcross]
    linarith
  exact_mod_cast h

theorem crossing_code_interval (c : α → ℤ) (p q : ℤ) (R : List α) :
    countArcs (fun u v => crosses (fun a => p ≤ c a ∧ c a ≤ q) u v) R ≤
      4 * countArcs (fun u v => c u < c v) R + 2 := by
  have h₁ := crossing_prefix c (p - 1) R
  have h₂ := crossing_prefix c q R
  have h : (countArcs (fun u v => crosses (fun a => p ≤ c a ∧ c a ≤ q) u v) R : ℝ) ≤
      (countArcs (fun u v => crosses (fun a => c a ≤ p - 1) u v) R : ℝ) +
      (countArcs (fun u v => crosses (fun a => c a ≤ q) u v) R : ℝ) := by
    rw [countArcs_real, countArcs_real, countArcs_real, ← arcSum_add]
    apply arcSum_mono
    intro u v _
    apply indicator_le_add_of_imp
    unfold crosses
    intro h
    by_contra! hn
    apply h
    apply propext
    have hu : (p ≤ c u) ↔ ¬ c u ≤ p - 1 := by omega
    have hv : (p ≤ c v) ↔ ¬ c v ≤ p - 1 := by omega
    simp only [hu, hv, hn.1, hn.2]
  exact (by exact_mod_cast h : _ ≤ _).trans (by omega)

end

end DSPP.Logarithmic
