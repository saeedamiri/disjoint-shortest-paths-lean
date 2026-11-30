import DSPP.Sparse.Average

open Classical

namespace DSPP.Sparse

open Logarithmic

noncomputable section

variable {V : Type*} {k : ℕ}

/-- Count labeled occurrences along all paths, retaining both directions of each crossing. -/
def count (P : V → V → Prop) (R : Fin k → List V) : ℕ :=
  ∑ i, countArcs P (R i)

theorem count_real (P : V → V → Prop) (R : Fin k → List V) :
    (count P R : ℝ) = ∑ i, arcSum (fun u v => indicator (P u v)) (R i) := by
  simp [count, countArcs_real]

theorem count_mono {P Q : V → V → Prop} (R : Fin k → List V)
    (h : ∀ u v, P u v → Q u v) : count P R ≤ count Q R := by
  suffices hh : (count P R : ℝ) ≤ (count Q R : ℝ) by exact_mod_cast hh
  simp only [count_real]
  exact Finset.sum_le_sum fun i _ => arcSum_mono fun u v _ => indicator_mono (h u v)

theorem count_bound_add {P Q T : V → V → Prop} (R : Fin k → List V)
    (h : ∀ u v, P u v → Q u v ∨ T u v) : count P R ≤ count Q R + count T R := by
  suffices hh : (count P R : ℝ) ≤ (count Q R : ℝ) + (count T R : ℝ) by exact_mod_cast hh
  simp only [count_real, ← Finset.sum_add_distrib, ← arcSum_add]
  exact Finset.sum_le_sum fun i _ => arcSum_mono fun u v _ => indicator_le_add_of_imp (h u v)

theorem count_bound_union {ι : Type*} (R : Fin k → List V) (J : Finset ι)
    {P : V → V → Prop} (Q : ι → V → V → Prop)
    (h : ∀ u v, P u v → ∃ j ∈ J, Q j u v) :
    count P R ≤ ∑ j ∈ J, count (Q j) R := by
  suffices hh : (count P R : ℝ) ≤ ∑ j ∈ J, (count (Q j) R : ℝ) by exact_mod_cast hh
  simp only [count_real]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← arcSum_finset_sum]
  apply arcSum_mono
  intro u v _
  by_cases hp : P u v
  · obtain ⟨j, hj, hq⟩ := h u v hp
    rw [show indicator (P u v) = indicator (Q j u v) by simp [indicator, hp, hq]]
    exact Finset.single_le_sum (fun j _ => indicator_nonneg _) hj
  · simp only [indicator, ite_eq_right hp]
    exact Finset.sum_nonneg fun j _ => indicator_nonneg _

def changes {α : Type*} (f : V → α) (R : Fin k → List V) : ℕ :=
  count (fun u v => f u ≠ f v) R

def sparseCrossingBound (k : ℕ) : ℕ := ⌈264 * (k : ℝ) * harmonicReal k⌉₊

def τ (k : ℕ) : ℕ := ⌈Real.sqrt (harmonicReal k)⌉₊ + 2

theorem two_le_τ (k : ℕ) : 2 ≤ τ k := by unfold τ; omega

theorem harmonic_le_tau_sq (k : ℕ) :
    harmonicReal k ≤ (τ k : ℝ) ^ 2 := by
  have hn : 0 ≤ harmonicReal k := by unfold harmonicReal; positivity
  have hs : Real.sqrt (harmonicReal k) ≤ (τ k : ℝ) := by
    unfold τ
    push_cast
    linarith [Nat.le_ceil (Real.sqrt (harmonicReal k))]
  calc
    _ = (Real.sqrt (harmonicReal k)) ^ 2 := (Real.sq_sqrt hn).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2

theorem τ_le_sqrt_add (k : ℕ) : (τ k : ℝ) ≤ Real.sqrt (harmonicReal k) + 3 := by
  unfold τ
  push_cast
  linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (harmonicReal k))]

theorem RadiusGrid.exists_weighted_lt {a b : ℝ} {excluded : Finset ℝ}
    (grid : RadiusGrid a b excluded) {ι : Type*} (J : Finset ι)
    (hab : a < b) (f : ℝ → ι → ℝ)
    (h : grid.weighted (fun r => ∑ j ∈ J, f r j) < (b - a) * J.card) :
    ∃ r, a < r ∧ r < b ∧ r ∉ excluded ∧ ∃ j ∈ J, f r j < 1 := by
  by_contra! hh
  have hlow : grid.weighted (fun _ => (J.card : ℝ)) ≤
      grid.weighted (fun r => ∑ j ∈ J, f r j) := by
    apply grid.weighted_mono _ _ hab
    intro r hr hr' he
    calc
      _ = ∑ _ ∈ J, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum (hh r hr hr' he)
  rw [grid.weighted_const hab] at hlow
  exact (not_lt_of_ge hlow) h

variable [Fintype V] [NeZero k]

theorem commonCut (x : V → Fin k → ℝ) (c : Fin k → ℝ) (R : Fin k → List V)
    (hR : OnOwnerArcs x R) {a : ℝ} (ha : 0 < a) :
    ∃ (F : ∀ i, FilledInterval (fun v => radius x c v ≤ 8 * a) (R i))
      (r : ℝ) (σ : Equiv.Perm (Fin k)),
      a < r ∧ r < 2 * a ∧ r ∉ levels x c ∧
      radialCount x c r R ≤ 104 * k ∧
      changes (cutoffCode x c (fun _ => r) σ) (fun i => (F i).core) ≤ sparseCrossingBound k := by
  let grid := RadiusGrid.ofFinset a (2 * a) (levels x c)
  let F₂ (i) := Classical.choice (exists_filled (fun v => radius x c v ≤ 2 * a) (R i))
  let F₈ (i) := Classical.choice (exists_filled (fun v => radius x c v ≤ 8 * a) (R i))
  let R₈ := fun i => (F₈ i).core
  let K := orders (k := k)
  let H := harmonicReal k
  have hK : 0 < K := orders_pos
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one (one_le_harmonicReal k)
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hab : a < 2 * a := by linarith
  let d := fun r => (radialCount x c r R : ℝ)
  let t := fun r σ => (changes (cutoffCode x c (fun _ => r) σ) R₈ : ℝ)
  have hd : grid.weighted d ≤ 26 * a * k := by
    have hc (r : ℝ) (i : Fin k) : (countArcs (fun u v => crosses (fun w => radius x c w ≤ r) u v)
        (R i) : ℝ) = crossingCount (fun w => radius x c w ≤ r) (R i) := countArcs_real _ _
    simp only [d, radialCount, Nat.cast_sum, hc, grid.weighted_sum]
    calc
      _ ≤ ∑ _ : Fin k, 26 * a := Finset.sum_le_sum fun i _ =>
        radial_avg_path x c i (R i) (hR i) ha grid (F₂ i)
      _ = _ := by simp [nsmul_eq_mul, mul_comm, mul_left_comm]
  have ht : grid.weighted (fun r => ∑ σ, t r σ) ≤ K * (66 * a * H) * k := by
    simp only [t, changes, count, Nat.cast_sum]
    rw [show (fun r => ∑ σ : Equiv.Perm (Fin k), ∑ i : Fin k,
        (countArcs (fun u v => cutoffCode x c (fun _ => r) σ u ≠
          cutoffCode x c (fun _ => r) σ v) (R₈ i) : ℝ)) =
        (fun r => ∑ i : Fin k, ∑ σ : Equiv.Perm (Fin k),
        (countArcs (fun u v => cutoffCode x c (fun _ => r) σ u ≠
          cutoffCode x c (fun _ => r) σ v) (R₈ i) : ℝ)) from funext fun _ => Finset.sum_comm]
    rw [grid.weighted_sum]
    calc
      _ ≤ ∑ _ : Fin k, K * (66 * a * H) := Finset.sum_le_sum fun i _ =>
        signed_avg_path x c i (R i) (hR i) ha grid (F₈ i)
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  let q := (104 * (k : ℝ))⁻¹
  let p := (264 * (k : ℝ) * H)⁻¹
  have hq : 0 < q := by dsimp [q]; positivity
  have hp : 0 < p := by dsimp [p]; positivity
  have qid : q * (26 * a * k) = a / 4 := by
    dsimp [q]
    field_simp
    ring
  have pid : p * (K * (66 * a * H) * k) = a * K / 4 := by
    dsimp [p]
    field_simp
    ring
  have havg : grid.weighted (fun r => ∑ σ : Equiv.Perm (Fin k), (q * d r + p * t r σ)) <
      (2 * a - a) * ((Finset.univ : Finset (Equiv.Perm (Fin k))).card : ℝ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      ← Finset.mul_sum, ← mul_assoc, grid.weighted_add, grid.weighted_mul]
    change K * q * grid.weighted d + p * grid.weighted (fun r => ∑ σ, t r σ) < (2 * a - a) * K
    calc
      _ ≤ K * q * (26 * a * k) + p * (K * (66 * a * H) * k) :=
        add_le_add (mul_le_mul_of_nonneg_left hd (mul_nonneg hK.le hq.le))
          (mul_le_mul_of_nonneg_left ht hp.le)
      _ = a * K / 2 := by rw [mul_assoc, qid, pid]; ring
      _ < _ := by nlinarith only [mul_pos ha hK]
  obtain ⟨r, hr, hr', he, σ, _, hs⟩ := RadiusGrid.exists_weighted_lt
    grid Finset.univ hab (fun r σ => q * d r + p * t r σ) havg
  have hrad : q * d r < 1 := lt_of_le_of_lt (le_add_of_nonneg_right (by dsimp [t]; positivity)) hs
  have hcode : p * t r σ < 1 := lt_of_le_of_lt (le_add_of_nonneg_left (by dsimp [d]; positivity)) hs
  have hrad' : d r ≤ 104 * k := by
    dsimp [q] at hrad
    rw [mul_comm, ← div_eq_mul_inv, div_lt_iff₀ (by positivity), one_mul] at hrad
    exact hrad.le
  have hcode' : t r σ ≤ 264 * k * H := by
    dsimp [p] at hcode
    rw [mul_comm, ← div_eq_mul_inv, div_lt_iff₀ (by positivity), one_mul] at hcode
    exact hcode.le
  refine ⟨F₈, r, σ, hr, hr', he, ?_, ?_⟩
  · dsimp [d] at hrad'
    exact_mod_cast hrad'
  · have hh : t r σ ≤ (sparseCrossingBound k : ℝ) := hcode'.trans (Nat.le_ceil _)
    dsimp [t] at hh
    exact_mod_cast hh

theorem weighted_status_change {a b : ℝ} {excluded : Finset ℝ}
    (grid : RadiusGrid a b excluded) (hab : a < b) {z w : ℝ}
    (hz : z ∈ excluded ∧ -z ∈ excluded) (hw : w ∈ excluded ∧ -w ∈ excluded) :
    grid.weighted (fun r => indicator (signedStatus r z ≠ signedStatus r w)) ≤ 2 * |w - z| := by
  have hs : grid.weighted (fun r => indicator (signedStatus r z ≠ signedStatus r w)) ≤
      grid.weighted (fun r => indicator ((z ≤ r) ≠ (w ≤ r))) +
        grid.weighted (fun r => indicator ((-z ≤ r) ≠ (-w ≤ r))) := by
    rw [← grid.weighted_add]
    apply grid.weighted_mono _ _ hab
    intro r _ _ _
    apply indicator_le_add_of_imp
    contrapose!
    rintro ⟨h₁, h₂⟩
    have hn₁ : (r < z) = (r < w) := by
      rw [← not_le, ← not_le, h₁]
    have hn₂ : (r < -z) = (r < -w) := by
      rw [← not_le, ← not_le, h₂]
    simp only [signedStatus, hn₁, hn₂]
  have h₁ := grid.weighted_radial_arc hab hz.1 hw.1
  have h₂ := grid.weighted_radial_arc hab hz.2 hw.2
  rw [show -w - -z = -(w - z) by ring, abs_neg] at h₂
  linarith only [hs, h₁, h₂]

theorem smallerCutoffs (x : V → Fin k → ℝ) (c : Fin k → ℝ) (R : Fin k → List V)
    (hR : OnOwnerArcs x R) {a : ℝ} (ha : 0 < a)
    (F : ∀ i, FilledInterval (fun v => radius x c v ≤ 8 * a) (R i)) :
    ∃ r : Fin k → ℝ, ∀ j, a / 2 < r j ∧ r j < a ∧ r j ∉ levels x c ∧
      changes (fun v => signedStatus (r j) (x v j - c j)) (fun i => (F i).core) ≤ 192 * k := by
  let grid := RadiusGrid.ofFinset (a / 2) a (levels x c)
  have hab : a / 2 < a := by linarith
  suffices h : ∀ j : Fin k, ∃ r, a / 2 < r ∧ r < a ∧ r ∉ levels x c ∧
      changes (fun v => signedStatus r (x v j - c j)) (fun i => (F i).core) ≤ 192 * k by
    choose r hr using h
    exact ⟨r, hr⟩
  intro j
  let f := fun r => changes (fun v => signedStatus r (x v j - c j)) (fun i => (F i).core)
  have havg : grid.weighted (fun r => (f r : ℝ)) ≤ 96 * a * k := by
    simp only [f, changes, count_real, grid.weighted_sum]
    calc
      _ ≤ ∑ _ : Fin k, 96 * a := by
        apply Finset.sum_le_sum
        intro i _
        rw [grid.weighted_arcSum hab]
        calc
          _ ≤ arcSum (fun u v => 2 * |x v j - x u j|) (F i).core := by
            apply arcSum_mono
            intro u v _
            have hh := weighted_status_change grid hab
              (signed_mem_levels x c u j) (signed_mem_levels x c v j)
            rwa [show x v j - c j - (x u j - c j) = x v j - x u j by ring] at hh
          _ ≤ _ := by
            rw [arcSum_mul]
            linarith only [scalar_filled_variation x c i j (hR i) (show 0 ≤ 8 * a by positivity) (F i)]
      _ = _ := by simp [nsmul_eq_mul, mul_comm, mul_left_comm]
  have hs : grid.weighted (fun r => ∑ _ ∈ (Finset.univ : Finset Unit), (f r : ℝ)) ≤
      (a - a / 2) * ((Finset.univ : Finset Unit).card : ℝ) * ((192 * k : ℕ) : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul,
      Nat.cast_one, mul_one, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [havg]
  obtain ⟨r, hr, hr', he, _, _, hbound⟩ := grid.exists_of_weighted_sum_le Finset.univ
    Finset.univ_nonempty hab (192 * k) (fun r (_ : Unit) => f r) hs
  exact ⟨r, hr, hr', he, hbound⟩

end

end DSPP.Sparse
