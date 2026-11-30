import DSPP.Logarithmic.Centered

namespace DSPP.Logarithmic

noncomputable section

section Variation

variable {α : Type*}

/-- The sum of `w` over consecutive pairs in a list, counting occurrences. -/
def arcSum (w : α → α → ℝ) (R : List α) : ℝ :=
  ((arcs R).map fun e => w e.1 e.2).sum

@[simp] theorem arcSum_nil (w : α → α → ℝ) : arcSum w [] = 0 := rfl

@[simp] theorem arcSum_single (w : α → α → ℝ) (u : α) : arcSum w [u] = 0 := rfl

@[simp] theorem arcSum_cons_cons (w : α → α → ℝ) (u v : α) (R : List α) :
    arcSum w (u :: v :: R) = w u v + arcSum w (v :: R) := rfl

theorem arcSum_add (w z : α → α → ℝ) (R : List α) :
    arcSum (fun u v => w u v + z u v) R = arcSum w R + arcSum z R := by
  induction R with
  | nil => simp
  | cons u R ih =>
    cases R with
    | nil => simp
    | cons v R => simp only [arcSum_cons_cons, ih]; ring

theorem arcSum_mul (c : ℝ) (w : α → α → ℝ) (R : List α) :
    arcSum (fun u v => c * w u v) R = c * arcSum w R := by
  induction R with
  | nil => simp
  | cons u R ih =>
    cases R with
    | nil => simp
    | cons v R => simp only [arcSum_cons_cons, ih, mul_add]

theorem arcSum_le_of_chain {rel : α → α → Prop} {w z : α → α → ℝ} {R : List α}
    (hR : R.IsChain rel) (h : ∀ u v, rel u v → w u v ≤ z u v) :
    arcSum w R ≤ arcSum z R := by
  induction R with
  | nil => simp
  | cons u R ih =>
    cases R with
    | nil => simp
    | cons v R =>
      obtain ⟨huv, ht⟩ := List.isChain_cons_cons.mp hR
      simpa only [arcSum_cons_cons] using add_le_add (h _ _ huv) (ih ht)

/-- Positive variation and total variation differ by the net change. -/
theorem total_variation (f : α → ℝ) (u : α) (R : List α) :
    arcSum (fun a b => |f b - f a|) (u :: R) + (f (R.getLastD u) - f u) =
      2 * arcSum (fun a b => max (f b - f a) 0) (u :: R) := by
  rw [← sum_arc_differences f u R]
  change arcSum (fun a b => |f b - f a|) (u :: R) +
    arcSum (fun a b => f b - f a) (u :: R) = _
  rw [← arcSum_add, ← arcSum_mul]
  congr 1
  funext a b
  by_cases h : 0 ≤ f b - f a
  · rw [abs_of_nonneg h, max_eq_left h]; ring
  · have h' := le_of_not_ge h
    rw [abs_of_nonpos h', max_eq_right h']; ring

theorem total_variation_neg (f : α → ℝ) (u : α) (R : List α) :
    arcSum (fun a b => |f b - f a|) (u :: R) + (f u - f (R.getLastD u)) =
      2 * arcSum (fun a b => max (f a - f b) 0) (u :: R) := by
  have hd (a b : α) : -f b - -f a = f a - f b := by ring
  have ha (a b : α) : |f a - f b| = |f b - f a| := abs_sub_comm _ _
  simpa only [hd, ha] using total_variation (fun a => -f a) u R

/-- Taking the pointwise maximum adds at most the variation of the two functions. -/
theorem variation_max (f g : α → ℝ) (R : List α) :
    arcSum (fun a b => |max (f b) (g b) - max (f a) (g a)|) R ≤
      arcSum (fun a b => |f b - f a|) R + arcSum (fun a b => |g b - g a|) R := by
  rw [← arcSum_add]
  refine arcSum_le_of_chain (rel := fun _ _ => True) (by rw [List.isChain_iff_getElem]; simp)
    (fun a b _ => ?_)
  rw [abs_le]
  have hf := abs_le.mp (le_rfl (a := |f b - f a|))
  have hg := abs_le.mp (le_rfl (a := |g b - g a|))
  constructor
  · have h : max (f a) (g a) ≤ max (f b) (g b) + (|f b - f a| + |g b - g a|) := by
      exact max_le (by linarith [le_max_left (f b) (g b), abs_nonneg (g b - g a), hf.1])
        (by linarith [le_max_right (f b) (g b), abs_nonneg (f b - f a), hg.1])
    linarith
  · have h : max (f b) (g b) ≤ max (f a) (g a) + (|f b - f a| + |g b - g a|) := by
      exact max_le (by linarith [le_max_left (f a) (g a), abs_nonneg (g b - g a), hf.2])
        (by linarith [le_max_right (f a) (g a), abs_nonneg (f b - f a), hg.2])
    linarith

end Variation

section Radial

open Classical

variable {α : Type*} {k : ℕ} [NeZero k]

/-- The largest signed deviation in the positive direction. -/
noncomputable def posDeviation (x : α → Fin k → ℝ) (c : Fin k → ℝ) (v : α) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => x v j - c j)

/-- The largest signed deviation in the negative direction. -/
noncomputable def negDeviation (x : α → Fin k → ℝ) (c : Fin k → ℝ) (v : α) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => c j - x v j)

noncomputable def radius (x : α → Fin k → ℝ) (c : Fin k → ℝ) (v : α) : ℝ :=
  max (posDeviation x c v) (negDeviation x c v)

theorem radius_le_iff (x : α → Fin k → ℝ) (c : Fin k → ℝ) (v : α) (b : ℝ) :
    radius x c v ≤ b ↔ ∀ j, |x v j - c j| ≤ b := by
  simp only [radius, max_le_iff, posDeviation, negDeviation, Finset.sup'_le_iff,
    Finset.mem_univ, true_implies, abs_le, ← forall_and]
  exact forall_congr' fun j => by constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem deviations_of_radius_le (x : α → Fin k → ℝ) (c : Fin k → ℝ) {v : α} {b : ℝ}
    (hv : radius x c v ≤ b) :
    |posDeviation x c v| ≤ b ∧ |negDeviation x c v| ≤ b := by
  have h := (radius_le_iff x c v b).mp hv 0
  have hp : x v 0 - c 0 ≤ posDeviation x c v :=
    Finset.le_sup' (fun j => x v j - c j) (Finset.mem_univ (0 : Fin k))
  have hn : c 0 - x v 0 ≤ negDeviation x c v :=
    Finset.le_sup' (fun j => c j - x v j) (Finset.mem_univ (0 : Fin k))
  have hu := max_le_iff.mp hv
  rw [abs_le] at h ⊢
  rw [abs_le]
  exact ⟨⟨by linarith [h.1], hu.1⟩, ⟨by linarith [h.2], hu.2⟩⟩

theorem posDeviation_step (x : α → Fin k → ℝ) (c : Fin k → ℝ) {u v : α} {l : ℝ}
    (h : ∀ j, x v j - x u j ≤ l) : posDeviation x c v - posDeviation x c u ≤ l := by
  apply sub_le_iff_le_add.mpr
  apply Finset.sup'_le
  intro j hj
  have hu : x u j - c j ≤ posDeviation x c u := Finset.le_sup' (fun q => x u q - c q) hj
  linarith [h j]

theorem negDeviation_step (x : α → Fin k → ℝ) (c : Fin k → ℝ) {u v : α} {l : ℝ}
    (h : ∀ j, x v j - x u j ≤ l) : negDeviation x c u - negDeviation x c v ≤ l := by
  apply sub_le_iff_le_add.mpr
  apply Finset.sup'_le
  intro j hj
  have hv : c j - x v j ≤ negDeviation x c v := Finset.le_sup' (fun q => c q - x v q) hj
  linarith [h j]

/-- The radial variation on a filled subpath whose ends are in the radius-`b` box. -/
theorem radial_variation (x : α → Fin k → ℝ) (c : Fin k → ℝ) (i : Fin k)
    (u : α) (R : List α) (b : ℝ)
    (hR : (u :: R).IsChain fun a d =>
      (∀ j, x d j - x a j ≤ x d i - x a i) ∧ 0 ≤ x d i - x a i)
    (hu : radius x c u ≤ b) (hv : radius x c (R.getLastD u) ≤ b) :
    arcSum (fun a d => |radius x c d - radius x c a|) (u :: R) ≤ 12 * b := by
  have he (w : α) (hw : radius x c w ≤ b) : |x w i - c i| ≤ b :=
    (radius_le_iff x c w b).mp hw i
  have hsum : arcSum (fun a d => x d i - x a i) (u :: R) ≤ 2 * b := by
    unfold arcSum
    rw [sum_arc_differences (fun w => x w i) u R]
    have h1 := abs_le.mp (he u hu)
    have h2 := abs_le.mp (he (R.getLastD u) hv)
    linarith [h1.1, h2.2]
  have hpos := arcSum_le_of_chain hR (w := fun a d =>
    max (posDeviation x c d - posDeviation x c a) 0)
    (fun _ _ h => max_le (posDeviation_step x c h.1) h.2)
  have hneg := arcSum_le_of_chain hR (w := fun a d =>
    max (negDeviation x c a - negDeviation x c d) 0)
    (fun _ _ h => max_le (negDeviation_step x c h.1) h.2)
  have hp := total_variation (posDeviation x c) u R
  have hn := total_variation_neg (negDeviation x c) u R
  have hu' := deviations_of_radius_le x c hu
  have hv' := deviations_of_radius_le x c hv
  have hu₁ := abs_le.mp hu'.1
  have hu₂ := abs_le.mp hu'.2
  have hv₁ := abs_le.mp hv'.1
  have hv₂ := abs_le.mp hv'.2
  have hm := variation_max (posDeviation x c) (negDeviation x c) (u :: R)
  change arcSum (fun a d => |radius x c d - radius x c a|) (u :: R) ≤ _ at hm
  linarith [hu₁.2, hu₂.1, hv₁.1, hv₂.2]

end Radial

end

end DSPP.Logarithmic
