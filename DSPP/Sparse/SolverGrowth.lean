import DSPP.Sparse.SolverExponent

namespace DSPP.Sparse

open Logarithmic

noncomputable def sparseExponent (k : ℕ) : ℝ :=
  let L := Real.logb 2 ((k : ℝ) + 1)
  k * L / Real.sqrt (1 + Real.logb 2 L)

noncomputable def manuscriptExponent (k : ℕ) : ℝ :=
  (k : ℝ) * Real.logb 2 ((k : ℝ) + 1) /
    Real.sqrt (1 + Real.logb 2 (Real.logb 2 ((k : ℝ) + 3)))

private theorem logb_two_le_twice_sub_one {x : ℝ} (hx : 1 ≤ x) :
    Real.logb 2 x ≤ 2 * (x - 1) := by
  rw [Real.logb, div_le_iff₀ (by positivity : 0 < Real.log 2)]
  have h₂ : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith only [Real.log_le_sub_one_of_pos (by linarith : 0 < x),
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h₂)]

private theorem logb_roles_ge_one (k : ℕ) [NeZero k] : 1 ≤ Real.logb 2 ((k : ℝ) + 1) := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  simpa using Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ k + 1 by linarith)

theorem linear_le_sparseExponent (k : ℕ) [NeZero k] : (k : ℝ) ≤ sparseExponent k := by
  let L := Real.logb 2 ((k : ℝ) + 1)
  have hL : 1 ≤ L := logb_roles_ge_one k
  have hLog := Real.logb_nonneg (b := 2) (by norm_num) hL
  have hD : Real.sqrt (1 + Real.logb 2 L) ≤ L := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith only [logb_two_le_twice_sub_one hL, sq_nonneg (L - 1)]
  change (k : ℝ) ≤ k * L / Real.sqrt (1 + Real.logb 2 L)
  apply (le_div_iff₀ (Real.sqrt_pos.mpr (by linarith))).mpr
  exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg k)

theorem sparseExponent_le_square (k : ℕ) [NeZero k] : sparseExponent k ≤ (k : ℝ) ^ 2 := by
  let L := Real.logb 2 ((k : ℝ) + 1)
  have hL : 1 ≤ L := logb_roles_ge_one k
  have hK : L ≤ k := by
    have hNat : k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt Nat.lt_two_pow_self
    have hReal : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast hNat
    have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hReal
    simpa only [L, Real.logb_pow, Real.logb_self_eq_one (b := 2) (by norm_num), mul_one] using hl
  have hD : 1 ≤ Real.sqrt (1 + Real.logb 2 L) := by
    have hLog : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hL
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + Real.logb 2 L by linarith)
  change (k : ℝ) * L / Real.sqrt (1 + Real.logb 2 L) ≤ (k : ℝ) ^ 2
  refine (div_le_self (by positivity) hD).trans ?_
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg k)

theorem harmonicReal_le_two_logs (k : ℕ) [NeZero k] : harmonicReal k ≤ 2 * Real.logb 2 ((k : ℝ) + 1) := by
  let L := Real.logb 2 ((k : ℝ) + 1)
  have hL : 1 ≤ L := logb_roles_ge_one k
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hH := harmonic_le_one_add_log k
  have hLog := Real.log_le_log hk (show (k : ℝ) ≤ k + 1 by linarith)
  have hDivide : Real.log ((k : ℝ) + 1) = L * Real.log 2 := by
    dsimp [L, Real.logb]
    field_simp
  have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hMul := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ L by linarith)
  rw [harmonicReal_eq]
  linarith

theorem width_le_sparseExponent (k : ℕ) [NeZero k] :
    (solverWidth k : ℝ) ≤ 16000 * sparseExponent k := by
  let L := Real.logb 2 ((k : ℝ) + 1)
  let D := Real.sqrt (1 + Real.logb 2 L)
  let H := harmonicReal k
  have hL : 1 ≤ L := logb_roles_ge_one k
  have hD : 0 < D := Real.sqrt_pos.mpr (by linarith [Real.logb_nonneg (b := 2) (by norm_num) hL])
  have hD' : D ≤ Real.sqrt (2 * L) := Real.sqrt_le_sqrt (by linarith [logb_two_le_twice_sub_one hL])
  have hH : Real.sqrt H ≤ Real.sqrt (2 * L) := Real.sqrt_le_sqrt (harmonicReal_le_two_logs k)
  have hProd : Real.sqrt H * D ≤ 2 * L := by
    calc
      _ ≤ Real.sqrt (2 * L) * Real.sqrt (2 * L) :=
        mul_le_mul hH hD' hD.le (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (by linarith)
  have hTerm : (k : ℝ) * Real.sqrt H ≤ 2 * sparseExponent k := by
    change (k : ℝ) * Real.sqrt H ≤ 2 * (k * L / D)
    rw [← mul_div_assoc, le_div_iff₀ hD]
    nlinarith only [mul_le_mul_of_nonneg_left hProd (Nat.cast_nonneg k : 0 ≤ (k : ℝ))]
  calc
    (solverWidth k : ℝ) ≤ 8000 * k * Real.sqrt H := (solverWidth_bounds k).2
    _ ≤ 16000 * sparseExponent k := by linarith only [hTerm]

theorem sparseExponent_le_manuscript (k : ℕ) [NeZero k] :
    sparseExponent k ≤ 2 * manuscriptExponent k := by
  let L := Real.logb 2 ((k : ℝ) + 1)
  let L' := Real.logb 2 ((k : ℝ) + 3)
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hL : 1 ≤ L := logb_roles_ge_one k
  have hL' : 1 ≤ L' := hL.trans (Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith))
  have hFirst : L' ≤ 2 * L := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity : 0 < (k : ℝ) + 3)
      (show (k : ℝ) + 3 ≤ 2 * ((k : ℝ) + 1) by linarith)
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)] at h
    dsimp [L, L'] at *
    linarith
  have hSecond : Real.logb 2 L' ≤ 1 + Real.logb 2 L := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith : 0 < L') hFirst
    rw [Real.logb_mul (by norm_num) (by linarith : L ≠ 0), Real.logb_self_eq_one (by norm_num)] at h
    exact h
  have hLog := Real.logb_nonneg (b := 2) (by norm_num) hL
  have hLog' := Real.logb_nonneg (b := 2) (by norm_num) hL'
  have hRoot : Real.sqrt (1 + Real.logb 2 L') ≤ 2 * Real.sqrt (1 + Real.logb 2 L) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 + Real.logb 2 L)]
    linarith
  change (k : ℝ) * L / Real.sqrt (1 + Real.logb 2 L) ≤ 2 * (k * L / Real.sqrt (1 + Real.logb 2 L'))
  rw [show 2 * (↑k * L / Real.sqrt (1 + Real.logb 2 L')) =
      2 * (↑k * L) / Real.sqrt (1 + Real.logb 2 L') by ring,
    div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith))]
  calc
    _ ≤ ((k : ℝ) * L) * (2 * Real.sqrt (1 + Real.logb 2 L)) :=
      mul_le_mul_of_nonneg_left hRoot (by positivity)
    _ = _ := by ring

/-- Worst direct-assignment exponent among the joins considered at a level. -/
def directExponent (level : Option ℕ) (width sparseLimit : ℕ) : ℕ :=
  match level with
  | none => 2 * max (2 * width) sparseLimit
  | some _ => 4 * width

theorem directExponent_le (M : CountingMachine) (hSeed : 1 ≤ M.seed) (k : ℕ) [NeZero k] :
    (directExponent (selectedLevel M k) (solverWidth k) (solverCrossings k) : ℝ) ≤
      (64000 + 1060 * (M.level 0 : ℝ) ^ 32) * sparseExponent k := by
  have hWidth := width_le_sparseExponent k
  have hLin := linear_le_sparseExponent k
  have hE : 0 ≤ sparseExponent k := (Nat.cast_nonneg k).trans hLin
  cases hLevel : selectedLevel M k with
  | some j =>
    simp only [directExponent, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith only [hWidth, mul_nonneg (show 0 ≤ 1060 * (M.level 0 : ℝ) ^ 32 by positivity) hE]
  | none =>
    have hH := (selectedLevel_bounds M hSeed k).1.mp hLevel
    have hS := (solverCrossings_bounds k).2
    have hH₀ : 0 ≤ harmonicReal k := zero_le_one.trans (one_le_harmonicReal k)
    have hTerm : (solverCrossings k : ℝ) ≤ 530 * (M.level 0 : ℝ) ^ 32 * sparseExponent k := by
      calc
        _ ≤ 530 * k * harmonicReal k := hS
        _ ≤ 530 * sparseExponent k * (M.level 0 : ℝ) ^ 32 := by gcongr
        _ = _ := by ring
    simp only [directExponent, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_max]
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    apply max_le
    · nlinarith only [hWidth, mul_nonneg (show 0 ≤ 1060 * (M.level 0 : ℝ) ^ 32 by positivity) hE]
    · nlinarith only [hTerm, hE]

end DSPP.Sparse
