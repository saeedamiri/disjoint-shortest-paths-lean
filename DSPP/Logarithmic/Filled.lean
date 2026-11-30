import DSPP.Logarithmic.RadiusAverage

open Classical

namespace DSPP.Logarithmic

noncomputable section

variable {α : Type*}

theorem arcSum_append_cons (w : α → α → ℝ) (A : List α) (b : α) (B : List α) :
    arcSum w (A ++ b :: B) = arcSum w (A ++ [b]) + arcSum w (b :: B) := by
  induction A with
  | nil => simp
  | cons a A ih =>
    cases A with
    | nil => simp
    | cons a' A =>
      simp only [List.cons_append, arcSum_cons_cons] at ih ⊢
      rw [ih]
      ring

theorem indicator_nonneg (P : Prop) : 0 ≤ indicator P := by unfold indicator; split_ifs <;> norm_num

theorem indicator_le_one (P : Prop) : indicator P ≤ 1 := by unfold indicator; split_ifs <;> norm_num

theorem indicator_mono {P Q : Prop} (h : P → Q) : indicator P ≤ indicator Q := by
  by_cases hp : P
  · simp [indicator, hp, h hp]
  · simpa [indicator, hp] using indicator_nonneg Q

theorem indicator_le_add_of_imp {P Q S : Prop} (h : P → Q ∨ S) :
    indicator P ≤ indicator Q + indicator S := by
  by_cases hp : P
  · rcases h hp with hq | hs
    · rw [show indicator P = 1 by simp [indicator, hp], show indicator Q = 1 by simp [indicator, hq]]
      linarith [indicator_nonneg S]
    · rw [show indicator P = 1 by simp [indicator, hp], show indicator S = 1 by simp [indicator, hs]]
      linarith [indicator_nonneg Q]
  · simpa [indicator, hp] using add_nonneg (indicator_nonneg Q) (indicator_nonneg S)

def crosses (P : α → Prop) (u v : α) : Prop := P u ≠ P v

def crossingCount (P : α → Prop) (R : List α) : ℝ := arcSum (fun u v => indicator (crosses P u v)) R

theorem crossingCount_nonneg (P : α → Prop) (R : List α) : 0 ≤ crossingCount P R := by
  induction R with
  | nil => simp [crossingCount]
  | cons u R ih =>
    cases R with
    | nil => simp [crossingCount]
    | cons v R => exact add_nonneg (indicator_nonneg _) ih

/-- A filled interval retains every vertex between the first and last hit. -/
structure FilledInterval (Q : α → Prop) (R : List α) where
  before : List α
  core : List α
  after : List α
  decompose : R = (before ++ core) ++ after
  before_miss : ∀ u ∈ before, ¬ Q u
  after_miss : ∀ u ∈ after, ¬ Q u
  first_hit : ∀ u ∈ core.head?, Q u
  last_hit : ∀ u ∈ core.getLast?, Q u

theorem exists_first_hit (Q : α → Prop) (R : List α) :
    ∃ A B, R = A ++ B ∧ (∀ u ∈ A, ¬ Q u) ∧ ∀ u ∈ B.head?, Q u := by
  induction R with
  | nil => exact ⟨[], [], by simp⟩
  | cons u R ih =>
    by_cases h : Q u
    · exact ⟨[], u :: R, by simp [h]⟩
    · obtain ⟨A, B, he, hA, hB⟩ := ih
      refine ⟨u :: A, B, by rw [he, List.cons_append], ?_, hB⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h
      · exact hA v hv

theorem exists_last_hit (Q : α → Prop) (R : List α) :
    ∃ A B, R = A ++ B ∧ (∀ u ∈ B, ¬ Q u) ∧ ∀ u ∈ A.getLast?, Q u := by
  obtain ⟨B, A, he, hB, hA⟩ := exists_first_hit Q R.reverse
  refine ⟨A.reverse, B.reverse, ?_, ?_, ?_⟩
  · simpa using congrArg List.reverse he
  · exact fun u hu => hB u (List.mem_reverse.mp hu)
  · intro u hu
    exact hA u (by simpa using hu)

theorem exists_filled (Q : α → Prop) (R : List α) : Nonempty (FilledInterval Q R) := by
  obtain ⟨A, tail, ht, hA, hf⟩ := exists_first_hit Q R
  obtain ⟨C, B, hc, hB, hl⟩ := exists_last_hit Q tail
  refine ⟨⟨A, C, B, by rw [ht, hc, List.append_assoc], hA, hB, ?_, hl⟩⟩
  intro u hu
  apply hf u
  cases C with
  | nil => simp at hu
  | cons x xs => simpa [hc] using hu

theorem arcSum_append_le_one {w : α → α → ℝ} {A B : List α}
    (hw : ∀ u v, w u v ≤ 1) : arcSum w (A ++ B) ≤ arcSum w A + arcSum w B + 1 := by
  induction A with
  | nil => simp
  | cons u A ih =>
    cases A with
    | nil =>
      cases B with
      | nil => simp
      | cons v B =>
        simp only [List.cons_append, List.nil_append, arcSum_cons_cons, arcSum_single, zero_add]
        linarith [hw u v]
    | cons v A =>
      simp only [List.cons_append, arcSum_cons_cons] at ih ⊢
      linarith

theorem crossingCount_zero {P : α → Prop} {R : List α} (h : ∀ u ∈ R, ¬ P u) :
    crossingCount P R = 0 := by
  induction R with
  | nil => rfl
  | cons u R ih =>
    cases R with
    | nil => rfl
    | cons v R =>
      have hu := h u (by simp)
      have hv := h v (by simp)
      have htail := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
      simp [crossingCount, crosses, indicator, hu, hv] at htail ⊢
      exact htail

/-- Only the entering and leaving arcs of a filled interval can cross a smaller set outside it. -/
theorem FilledInterval.crossingCount_le {P Q : α → Prop} {R : List α} (F : FilledInterval Q R)
    (h : ∀ u, P u → Q u) : crossingCount P R ≤ crossingCount P F.core + 2 := by
  have hb := crossingCount_zero (fun u hu hp => F.before_miss u hu (h u hp))
  have ha := crossingCount_zero (fun u hu hp => F.after_miss u hu (h u hp))
  have h₁ := arcSum_append_le_one (A := F.before) (B := F.core)
    (fun u v => indicator_le_one (crosses P u v))
  have h₂ := arcSum_append_le_one (A := F.before ++ F.core) (B := F.after)
    (fun u v => indicator_le_one (crosses P u v))
  change crossingCount P (F.before ++ F.core) ≤ _ at h₁
  change crossingCount P ((F.before ++ F.core) ++ F.after) ≤ _ at h₂
  change crossingCount P (F.before ++ F.core) ≤ crossingCount P F.before + crossingCount P F.core + 1 at h₁
  change crossingCount P ((F.before ++ F.core) ++ F.after) ≤
    crossingCount P (F.before ++ F.core) + crossingCount P F.after + 1 at h₂
  calc
    _ = crossingCount P ((F.before ++ F.core) ++ F.after) := congrArg (crossingCount P) F.decompose
    _ ≤ _ := by linarith

theorem arcSum_append_eq_of_exterior {Q : α → Prop} {w : α → α → ℝ} {A B : List α}
    (hA : ∀ u ∈ A, ¬ Q u) (hw : ∀ u v, ¬ Q u → w u v = 0) :
    arcSum w (A ++ B) = arcSum w B := by
  induction A with
  | nil => simp
  | cons u A ih =>
    have he := ih (fun u hu => hA u (List.mem_cons_of_mem _ hu))
    cases h : A ++ B with
    | nil => rw [h] at he; simp [h, ← he]
    | cons v tail => simp [h, hw u v (hA u (by simp)), ← he]

theorem arcSum_append_eq_of_trailing {Q : α → Prop} {w : α → α → ℝ} {A B : List α}
    (hB : ∀ u ∈ B, ¬ Q u) (hw : ∀ u v, ¬ Q v → w u v = 0) :
    arcSum w (A ++ B) = arcSum w A := by
  have hzero : ∀ R : List α, (∀ u ∈ R, ¬ Q u) → arcSum w R = 0 := by
    intro R hR
    induction R with
    | nil => simp
    | cons u R ih =>
      cases R with
      | nil => simp
      | cons v R =>
        simp only [arcSum_cons_cons, hw u v (hR v (by simp)), zero_add]
        exact ih (fun u hu => hR u (List.mem_cons_of_mem _ hu))
  induction A with
  | nil => simpa using hzero B hB
  | cons u A ih =>
    cases A with
    | nil =>
      cases B with
      | nil => simp
      | cons v B => simp [hw u v (hB v (by simp)), hzero (v :: B) hB]
    | cons v A =>
      simp only [List.cons_append, arcSum_cons_cons] at ih ⊢
      rw [ih]

theorem FilledInterval.arcSum_preserved {Q : α → Prop} {R : List α} (F : FilledInterval Q R)
    (w : α → α → ℝ) (hw : ∀ u v, w u v ≠ 0 → Q u ∧ Q v) :
    arcSum w R = arcSum w F.core := by
  calc
    _ = arcSum w ((F.before ++ F.core) ++ F.after) := congrArg (arcSum w) F.decompose
    _ = _ := by
      rw [List.append_assoc,
        arcSum_append_eq_of_exterior F.before_miss (fun u v h => not_not.mp (fun h' => h (hw u v h').1)),
        arcSum_append_eq_of_trailing F.after_miss (fun u v h => not_not.mp (fun h' => h (hw u v h').2))]

end

end DSPP.Logarithmic
