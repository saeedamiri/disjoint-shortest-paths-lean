import DSPP.Potentials

open Classical

namespace DSPP.Logarithmic

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- The potentials with their common mean removed. -/
noncomputable def centered (G : Instance V k) (v : V) (j : Fin k) : ℝ :=
  G.F j v - (∑ h : Fin k, G.F h v) / (k : ℝ)

theorem sum_centered (G : Instance V k) (v : V) : ∑ j, centered G v j = 0 := by
  by_cases hk : k = 0
  · subst k
    simp
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  simp only [centered, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem centered_sub (G : Instance V k) (v : V) (i j : Fin k) :
    centered G v i - centered G v j = G.Xv i j v := by
  unfold centered Instance.Xv X Instance.pt
  ring

theorem centered_eq_iff (G : Instance V k) (u v : V) :
    centered G u = centered G v ↔ G.SameClass u v := by
  constructor
  · intro h i j
    rw [← centered_sub, ← centered_sub, h]
  · intro h
    funext i
    have hj (j : Fin k) : centered G u i - centered G v i =
        centered G u j - centered G v j := by
      have h' := h i j
      rw [← centered_sub, ← centered_sub] at h'
      linarith
    have hsum : (k : ℝ) * (centered G u i - centered G v i) = 0 := by
      calc
        _ = ∑ _ : Fin k, (centered G u i - centered G v i) := by
          simp [nsmul_eq_mul, mul_sub]
        _ = ∑ j : Fin k, (centered G u j - centered G v j) := by
          exact Finset.sum_congr rfl fun j _ => hj j
        _ = 0 := by simp [Finset.sum_sub_distrib, sum_centered]
    have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt i.pos)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left hk)

/-- Every coordinate increase is bounded by the owner's increase, which is nonnegative. -/
theorem owner_increment (G : Instance V k) {i : Fin k} {u v : V} (h : G.inD i u v) :
    (∀ j, centered G v j - centered G u j ≤ centered G v i - centered G u i) ∧
      0 ≤ centered G v i - centered G u i := by
  have hd := (G.lem_W0 h.1 i).2 h
  have hmax (j : Fin k) : centered G v j - centered G u j ≤
      centered G v i - centered G u i := by
    have hj := (G.lem_W0 h.1 j).1
    dsimp [centered]
    linarith
  refine ⟨hmax, ?_⟩
  by_contra! hneg
  have hsum : (∑ j : Fin k, (centered G v j - centered G u j)) = 0 := by
    simp [Finset.sum_sub_distrib, sum_centered]
  have hlt := Finset.sum_lt_sum_of_nonempty (f := fun j : Fin k => centered G v j -
    centered G u j) (g := fun _ => (0 : ℝ)) ⟨i, Finset.mem_univ _⟩
    (fun j _ => (hmax j).trans_lt hneg)
  simp [hsum] at hlt

theorem centered_eq_of_owner_zero (G : Instance V k) {i : Fin k} {u v : V}
    (h : G.inD i u v) (hz : centered G v i - centered G u i = 0) :
    centered G u = centered G v := by
  funext j
  have hmax (q : Fin k) : centered G v q - centered G u q ≤ 0 :=
    (owner_increment G h).1 q |>.trans_eq hz
  have hsum : (∑ q : Fin k, (centered G v q - centered G u q)) = 0 := by
    simp [Finset.sum_sub_distrib, sum_centered]
  have hz' : centered G v j - centered G u j = 0 := by
    by_contra! hn
    have ht := Finset.sum_lt_sum (s := Finset.univ)
      (f := fun q : Fin k => centered G v q - centered G u q) (g := fun _ => (0 : ℝ))
      (fun q _ => hmax q) ⟨j, Finset.mem_univ _, lt_of_le_of_ne (hmax j) hn⟩
    simp [hsum] at ht
  exact (sub_eq_zero.mp hz').symm

theorem centered_solution_chain (G : Instance V k) {P : Fin k → List V}
    (hP : G.IsSolution P) (i : Fin k) : (P i).IsChain fun u v =>
      (∀ j, centered G v j - centered G u j ≤ centered G v i - centered G u i) ∧
        0 ≤ centered G v i - centered G u i :=
  ((G.lem_Di_b (hP.1 i).1).1 (hP.1 i)).imp fun _ _ h => owner_increment G h

theorem centered_on_interval (G : Instance V k) {i : Fin k} {R : List V}
    (hR : G.IsDPath i R) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c < R.length)
    (hac : centered G (R[a]'(by omega)) = centered G (R[c]'hc)) :
    centered G (R[a]'(by omega)) = centered G (R[b]'(by omega)) :=
  (centered_eq_iff G _ _).2 <|
    G.lem_classpiece hR hab hbc hc ((centered_eq_iff G _ _).1 hac)

theorem common_order (G : Instance V k) [NeZero k] {i : Fin k} {u v : V}
    (h : G.inD i u v) (hclass : centered G u = centered G v) : G.F 0 u < G.F 0 v := by
  obtain ⟨hp, hstep⟩ := G.lem_W2 h ((centered_eq_iff G _ _).1 hclass)
  linarith [hstep 0]

section Sequences

variable {α : Type*}

/-- Telescoping adjacent differences includes all intervening vertices. -/
theorem sum_arc_differences (f : α → ℝ) (u : α) (R : List α) :
    ((arcs (u :: R)).map fun e => f e.2 - f e.1).sum = f (R.getLastD u) - f u := by
  induction R generalizing u with
  | nil => simp [arcs]
  | cons v R ih =>
    change f v - f u + ((arcs (v :: R)).map fun e => f e.2 - f e.1).sum = _
    rw [ih, List.getLastD_cons]
    ring

/-- The sum of the maximal centered increments on a labeled subpath. -/
theorem sum_owner_increments (G : Instance V k) (i : Fin k) (u : V) (R : List V) :
    ((arcs (u :: R)).map fun e => centered G e.2 i - centered G e.1 i).sum =
      centered G (R.getLastD u) i - centered G u i :=
  sum_arc_differences (fun v => centered G v i) u R

end Sequences

end DSPP.Logarithmic
