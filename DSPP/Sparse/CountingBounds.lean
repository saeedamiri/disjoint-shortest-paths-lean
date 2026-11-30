import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace DSPP.Sparse

private theorem log_two_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private theorem logb_two_le {x : ℝ} (hx : 0 < x) : Real.logb 2 x ≤ 2 * x := by
  rw [Real.logb, div_le_iff₀ (by positivity : 0 < Real.log 2)]
  have h := Real.log_le_sub_one_of_pos hx
  nlinarith [mul_nonneg hx.le (sub_nonneg.mpr log_two_half)]

theorem logb_le_two_harmonic (k : ℕ) (hk : 0 < k) :
    Real.logb 2 k ≤ 2 * (harmonic k : ℝ) := by
  rw [Real.logb, div_le_iff₀ (by positivity : 0 < Real.log 2)]
  have hpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hm := Real.log_le_log hpos (show (k : ℝ) ≤ k + 1 by linarith)
  have hh := log_add_one_le_harmonic k
  rw [Nat.cast_add_one] at hh
  have hH : (0 : ℝ) ≤ harmonic k := by
    exact (Real.log_nonneg (by linarith : 1 ≤ (k : ℝ) + 1)).trans hh
  nlinarith [mul_nonneg hH (sub_nonneg.mpr log_two_half)]

theorem harmonic_le_index (k : ℕ) : (harmonic k : ℝ) ≤ k := by
  induction k with
  | zero => simp [harmonic_zero]
  | succ k ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ]
    have h : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg k))
    linarith

private theorem logb_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.logb 2 x ≤ Real.logb 2 y := Real.logb_le_logb_of_le (by norm_num) hx hxy

theorem harmonic_ratio_le (k : ℕ) (h : 2 ≤ (harmonic k : ℝ)) :
    (harmonic k : ℝ) / Real.sqrt (Real.logb 2 (harmonic k)) ≤
      4 * (Real.logb 2 ((k : ℝ) + 1) / Real.sqrt (Real.logb 2 (Real.logb 2 ((k : ℝ) + 1)))) := by
  let H : ℝ := harmonic k
  let X := Real.logb 2 ((k : ℝ) + 1)
  have hk : 2 ≤ k := by exact_mod_cast h.trans (harmonic_le_index k)
  have hk₂ : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hX : 1 < X := by
    have hl := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num : 0 < (2 : ℝ))
      (show (2 : ℝ) < k + 1 by linarith)
    simpa [X] using hl
  have hlogtwo : 0 < Real.log 2 := by positivity
  have hXle : X ≤ 2 * H := by
    rw [show X = Real.logb 2 ((k : ℝ) + 1) from rfl, Real.logb, div_le_iff₀ hlogtwo]
    have hh := log_add_one_le_harmonic k
    rw [Nat.cast_add_one] at hh
    nlinarith [mul_nonneg (show 0 ≤ H by linarith) (sub_nonneg.mpr log_two_half)]
  have hHle : H ≤ 2 * X := by
    have hh := harmonic_le_one_add_log k
    have hl := Real.log_le_log (show (0 : ℝ) < k by linarith) (show (k : ℝ) ≤ k + 1 by linarith)
    have hxlog : Real.log ((k : ℝ) + 1) = X * Real.log 2 := by
      dsimp [X, Real.logb]
      field_simp
    have hlog_lt : Real.log 2 < 1 := by
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
      norm_num at h
      exact h
    have hm := mul_le_mul_of_nonneg_left hlog_lt.le (show 0 ≤ X by linarith)
    linarith
  have hbase : 1 ≤ Real.logb 2 H := by
    simpa using logb_mono (by norm_num : (0 : ℝ) < 2) h
  have hroot : Real.sqrt (Real.logb 2 X) ≤ 2 * Real.sqrt (Real.logb 2 H) := by
    have hlog := logb_mono (show 0 < X by linarith) hXle
    rw [Real.logb_mul (by norm_num) (by linarith : H ≠ 0)] at hlog
    simp at hlog
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ Real.logb 2 H)]
    linarith
  change H / Real.sqrt (Real.logb 2 H) ≤ 4 * (X / Real.sqrt (Real.logb 2 X))
  have hp : 0 < Real.sqrt (Real.logb 2 X) := Real.sqrt_pos.mpr (Real.logb_pos (by norm_num) hX)
  have hq : 0 < Real.sqrt (Real.logb 2 H) := Real.sqrt_pos.mpr (by linarith)
  rw [← mul_div_assoc, div_le_div_iff₀ hq hp]
  calc
    _ ≤ (2 * X) * (2 * Real.sqrt (Real.logb 2 H)) := by gcongr
    _ = _ := by ring

private theorem logb_size_le {A b k H K X : ℝ}
    (hA : 1 ≤ A) (hb : 1 ≤ b) (hk : 1 ≤ k) (hH : 1 ≤ H) (hK : 1 ≤ K)
    (hKH : K ≤ H) (hklog : Real.logb 2 k ≤ 2 * H)
    (hX : 0 < X) (hXle : X ≤ A * b * k * H) :
    Real.logb 2 (K * X) ≤ (2 * A + 8) * (b * H) := by
  have hlogs : Real.logb 2 (K * X) ≤ 2 * A + 2 * b + 6 * H := by
    apply (logb_mono (by positivity) (mul_le_mul_of_nonneg_left hXle (by positivity))).trans
    have hsplit : Real.logb 2 (K * (A * b * k * H)) =
        Real.logb 2 K + Real.logb 2 A + Real.logb 2 b + Real.logb 2 k + Real.logb 2 H := by
      rw [Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity : A * b * k ≠ 0) (by positivity : H ≠ 0),
        Real.logb_mul (by positivity : A * b ≠ 0) (by positivity : k ≠ 0),
        Real.logb_mul (by positivity : A ≠ 0) (by positivity : b ≠ 0)]
      ring
    rw [hsplit]
    linarith [logb_two_le (show 0 < K by linarith), logb_two_le (show 0 < A by linarith),
      logb_two_le (show 0 < b by linarith), logb_two_le (show 0 < H by linarith)]
  have hbH : b ≤ b * H := le_mul_of_one_le_right (by positivity) hH
  have hHb : H ≤ b * H := le_mul_of_one_le_left (by positivity) hb
  have h1 : 1 ≤ b * H := hb.trans hbH
  apply hlogs.trans
  nlinarith [mul_nonneg (show 0 ≤ A by linarith) (sub_nonneg.mpr h1)]

/-- Bound the logarithm of both the operation count and the state size after
expanding their product terms. The two polynomial factors have arbitrary
fixed degrees, and the same estimate includes the search among groupings. -/
theorem countingSlack_absorbed {A R C₀ C₁ b k H K g P lam B' B e : ℝ}
    (hA : 1 ≤ A) (hR : 0 ≤ R) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hb : 1 ≤ b) (hK : 2 ≤ K) (hlo : K ^ 32 ≤ H) (hhi : H ≤ K ^ 320)
    (hHk : H ≤ k) (hklog : Real.logb 2 k ≤ 2 * H)
    (hg : g = 3 * K ^ 8) (hP : 0 ≤ P) (hlam : 0 ≤ lam)
    (hwidth : K ^ 2 * lam ≤ A * b * k * H) (hmass : g * P ≤ A * b * k * H)
    (hclique : 0 < lam + B') (hcliqueSize : lam + B' ≤ A * b * k * H)
    (hnetwork : 0 < g * (P + B)) (hnetworkSize : g * (P + B) ≤ A * b * k * H)
    (he : e ≤ R / Real.sqrt (Real.logb 2 K)) :
    (e * K ^ 2 * lam + C₀ * K ^ 2 * Real.logb 2 (K * (lam + B')) +
      2 * g * P / K + g * Real.logb 2 K + C₁ * Real.logb 2 (g * (P + B))) ≤
    (18 * R * A + 2 * C₀ * (2 * A + 8) + 52 * A + 12 + 2 * C₁ * (2 * A + 8)) *
      (b * k * H / Real.sqrt (Real.logb 2 H)) := by
  let D := Real.sqrt (Real.logb 2 H)
  have hK0 : 0 < K := by linarith
  have hKH : K ≤ H := by
    exact (le_self_pow₀ (by linarith : 1 ≤ K) (by decide : 32 ≠ 0)).trans hlo
  have hH : 2 ≤ H := hK.trans hKH
  have hD : 0 < D := Real.sqrt_pos.2 (Real.logb_pos (by norm_num) (by linarith))
  have hDK : 0 < Real.sqrt (Real.logb 2 K) := Real.sqrt_pos.2 (Real.logb_pos (by norm_num) (by linarith))
  have hLogs := logb_mono (show 0 < H by linarith) hhi
  rw [Real.logb_pow] at hLogs
  have hD_e : D ≤ 18 * Real.sqrt (Real.logb 2 K) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Real.logb_nonneg (by norm_num) (by linarith))]
    norm_num at hLogs ⊢
    linarith [Real.logb_nonneg (b := 2) (by norm_num) (show 1 ≤ K by linarith)]
  have hD_K : D ≤ 26 * K := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    norm_num at hLogs
    nlinarith only [hLogs, logb_two_le hK0,
      mul_nonneg hK0.le (sub_nonneg.mpr (show 1 ≤ K by linarith))]
  have hD_H : D ≤ 2 * Real.sqrt H := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ H)]
    linarith [logb_two_le (show 0 < H by linarith)]
  have hK2_H : K ^ 2 ≤ Real.sqrt H := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ K) (by decide : 4 ≤ 32)).trans hlo
  have hK_D : K ^ 2 * D ≤ 2 * k := by
    calc
      K ^ 2 * D ≤ Real.sqrt H * (2 * Real.sqrt H) := by gcongr
      _ = 2 * H := by rw [← mul_assoc, mul_comm (Real.sqrt H) 2, mul_assoc, ← sq,
        Real.sq_sqrt (by linarith : 0 ≤ H)]
      _ ≤ 2 * k := by linarith
  have hD_k : D ≤ 2 * k := by
    have h' : D ≤ K ^ 2 * D := le_mul_of_one_le_left hD.le (by nlinarith)
    exact h'.trans hK_D
  have hLogClique : Real.logb 2 (K * (lam + B')) ≤ (2 * A + 8) * (b * H) :=
    logb_size_le hA hb (by linarith) (by linarith) (by linarith) hKH hklog hclique hcliqueSize
  have hLogNetwork : Real.logb 2 (g * (P + B)) ≤ (2 * A + 8) * (b * H) := by
    apply (logb_mono hnetwork (le_mul_of_one_le_left hnetwork.le (by linarith : 1 ≤ K))).trans
    exact logb_size_le hA hb (by linarith) (by linarith) (by linarith) hKH hklog hnetwork hnetworkSize
  have hGroup : g * Real.logb 2 K ≤ 6 * H := by
    calc
      g * Real.logb 2 K ≤ g * (2 * K) := by rw [hg]; gcongr; exact logb_two_le hK0
      _ = 6 * K ^ 9 := by rw [hg]; ring
      _ ≤ 6 * H := by gcongr; exact (pow_le_pow_right₀ (by linarith : 1 ≤ K) (by decide : 9 ≤ 32)).trans hlo
  have hRate : e * D ≤ 18 * R := by
    apply (mul_le_mul_of_nonneg_right he hD.le).trans
    calc
      (R / Real.sqrt (Real.logb 2 K)) * D ≤
          (R / Real.sqrt (Real.logb 2 K)) * (18 * Real.sqrt (Real.logb 2 K)) := by gcongr
      _ = 18 * R := by field_simp [ne_of_gt hDK]
  have hRateTerm : (e * K ^ 2 * lam) * D ≤ (18 * R * A) * (b * k * H) := by
    calc
      _ = (e * D) * (K ^ 2 * lam) := by ring
      _ ≤ (18 * R) * (K ^ 2 * lam) := by gcongr
      _ ≤ (18 * R) * (A * b * k * H) := by gcongr
      _ = _ := by ring
  have hCliqueTerm : (C₀ * K ^ 2 * Real.logb 2 (K * (lam + B'))) * D ≤
      (2 * C₀ * (2 * A + 8)) * (b * k * H) := by
    calc
      _ = C₀ * (K ^ 2 * D) * Real.logb 2 (K * (lam + B')) := by ring
      _ ≤ C₀ * (K ^ 2 * D) * ((2 * A + 8) * (b * H)) := by gcongr
      _ ≤ C₀ * (2 * k) * ((2 * A + 8) * (b * H)) := by gcongr
      _ = _ := by ring
  have hMassTerm : (2 * g * P / K) * D ≤ (52 * A) * (b * k * H) := by
    have hg0 : 0 ≤ g := by rw [hg]; positivity
    calc
      _ ≤ (2 * g * P / K) * (26 * K) := by gcongr
      _ = 52 * (g * P) := by field_simp [ne_of_gt hK0]; ring
      _ ≤ 52 * (A * b * k * H) := by gcongr
      _ = _ := by ring
  have hGroupTerm : (g * Real.logb 2 K) * D ≤ 12 * (b * k * H) := by
    calc
      _ ≤ (6 * H) * D := by gcongr
      _ ≤ (6 * H) * (2 * k) := by gcongr
      _ = 12 * (k * H) := by ring
      _ ≤ 12 * (b * (k * H)) :=
        mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (mul_nonneg (by linarith : 0 ≤ k) (by linarith : 0 ≤ H)) hb)
          (by norm_num)
      _ = _ := by ring
  have hNetworkTerm : (C₁ * Real.logb 2 (g * (P + B))) * D ≤
      (2 * C₁ * (2 * A + 8)) * (b * k * H) := by
    calc
      _ ≤ (C₁ * ((2 * A + 8) * (b * H))) * D := by gcongr
      _ ≤ (C₁ * ((2 * A + 8) * (b * H))) * (2 * k) := by gcongr
      _ = _ := by ring
  change _ ≤ _ * (b * k * H / D)
  rw [← mul_div_assoc, le_div_iff₀ hD]
  convert add_le_add (add_le_add (add_le_add (add_le_add hRateTerm hCliqueTerm) hMassTerm)
    hGroupTerm) hNetworkTerm using 1 <;> ring

end DSPP.Sparse
