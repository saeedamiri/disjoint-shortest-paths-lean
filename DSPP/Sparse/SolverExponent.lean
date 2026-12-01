import DSPP.Sparse.SolverInput
import DSPP.Sparse.SolverNetworkWork
import DSPP.Sparse.SolverSlots

namespace DSPP.Sparse

namespace CountingMachine

theorem labelBits_mul_le (K g P U : ℕ) (hK : 1 ≤ K) :
    K ^ 2 * labelBits K g P U ≤ U + g * P + K ^ 2 := by
  let t := K * U + g * P + K ^ 3 - 1
  have h := Nat.div_mul_le_self t (K ^ 3)
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < K)
  calc
    K * (K ^ 2 * labelBits K g P U) = (t / K ^ 3) * K ^ 3 := by unfold labelBits t; ring
    _ ≤ t := h
    _ ≤ K * (U + g * P + K ^ 2) := by
      unfold t
      calc
        _ ≤ K * U + g * P + K ^ 3 := Nat.sub_le _ _
        _ ≤ K * U + K * (g * P) + K ^ 3 := by
          apply Nat.add_le_add_right
          apply Nat.add_le_add_left
          simpa only [Nat.one_mul] using Nat.mul_le_mul_right (g * P) hK
        _ = _ := by ring

theorem cliqueBits_le (K g P B : ℕ) : cliqueBits K g P B ≤ 2 * g * P + K + g ^ 2 * B := by
  unfold cliqueBits
  exact Nat.add_le_add_right ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)) _

end CountingMachine

/-- The coarse linear-in-mass envelope is sufficient even with an integral
    capacity budget and level parameters encoded in unary. -/
theorem groupedMass_bounds {k : ℕ} [NeZero k] {b K g P U : ℕ}
    (hb : 1 ≤ b) (hK : 2 ≤ K) (hH : (K : ℝ) ^ 32 ≤ Logarithmic.harmonicReal k)
    (hg : g = 3 * K ^ 8)
    (hmass : g * P ≤ g + b * (2 * solverCrossings k + g * (2 * solverWidth k)))
    (hU : U ≤ 2 * solverCrossings k * b) :
    let M := (b : ℝ) * k * Logarithmic.harmonicReal k
    let lam := CountingMachine.labelBits K g P U
    let B' := CountingMachine.cliqueBits K g P 1
    (g : ℝ) * P ≤ 50000 * M ∧ (K : ℝ) ^ 2 * lam ≤ 200000 * M ∧
      (lam : ℝ) + B' ≤ 200000 * M ∧ (g : ℝ) * (P + 1) ≤ 200000 * M := by
  let H := Logarithmic.harmonicReal k
  let M := (b : ℝ) * k * H
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hH1 : 1 ≤ H := Logarithmic.one_le_harmonicReal k
  have hHH : H ≤ M := by
    dsimp [M]
    calc
      H = (1 : ℝ) * 1 * H := by ring
      _ ≤ _ := by gcongr
  have hK₂ : (K : ℝ) ^ 2 ≤ H :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ (K : ℝ)) (by decide : 2 ≤ 32)).trans hH
  have hK₁ : (K : ℝ) ≤ H := (le_self_pow₀ (by linarith : 1 ≤ (K : ℝ)) (by decide : 2 ≠ 0)).trans hK₂
  have hK₈ : (K : ℝ) ^ 8 ≤ Real.sqrt H := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ (K : ℝ)) (by decide : 8 * 2 ≤ 32)).trans hH
  have hgReal : (g : ℝ) = 3 * (K : ℝ) ^ 8 := by exact_mod_cast hg
  have hg₂ : (g : ℝ) ^ 2 ≤ 9 * H := by
    have h : (K : ℝ) ^ 16 ≤ H :=
      (pow_le_pow_right₀ (by linarith : 1 ≤ (K : ℝ)) (by decide : 16 ≤ 32)).trans hH
    calc
      _ = 9 * (K : ℝ) ^ 16 := by rw [hgReal]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 9)
  have hg₁ : (g : ℝ) ≤ 3 * H := by
    rw [hgReal]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ (K : ℝ)) (by decide : 8 ≤ 32)).trans hH
  have hW := (solverWidth_bounds k).2
  have hS := (solverCrossings_bounds k).2
  have hgW : (g : ℝ) * (2 * solverWidth k) ≤ 48000 * k * H := by
    calc
      _ ≤ (3 * Real.sqrt H) * (2 * (8000 * k * Real.sqrt H)) := by
        gcongr
        rw [hgReal]
        gcongr
      _ = _ := by
        have hsq := Real.sq_sqrt (by linarith : 0 ≤ H)
        calc
          _ = 48000 * k * (Real.sqrt H) ^ 2 := by ring
          _ = _ := by rw [hsq]
  have hmass' : (g : ℝ) * P ≤ g + b * (2 * solverCrossings k + g * (2 * solverWidth k)) := by
    exact_mod_cast hmass
  have hMass' : (g : ℝ) * P ≤ 50000 * M := by
    apply hmass'.trans
    calc
      _ ≤ 3 * H + b * (2 * (530 * k * H) + 48000 * k * H) := by gcongr
      _ = 3 * H + 49060 * M := by unfold M; ring
      _ ≤ 50000 * M := by linarith only [hHH, hH1]
  have hU' : (U : ℝ) ≤ 1060 * M := by
    have h := (show (U : ℝ) ≤ 2 * solverCrossings k * b by exact_mod_cast hU)
    apply h.trans
    calc
      _ ≤ 2 * (530 * k * H) * b := by gcongr
      _ = _ := by unfold M; ring
  let lam := CountingMachine.labelBits K g P U
  let B' := CountingMachine.cliqueBits K g P 1
  have hLam : (K : ℝ) ^ 2 * lam ≤ U + g * P + (K : ℝ) ^ 2 := by
    exact_mod_cast CountingMachine.labelBits_mul_le K g P U (by omega)
  have hBits : (B' : ℝ) ≤ 2 * (g : ℝ) * P + K + (g : ℝ) ^ 2 := by
    exact_mod_cast (show B' ≤ 2 * g * P + K + g ^ 2 by simpa [B'] using CountingMachine.cliqueBits_le K g P 1)
  have hLam' : (lam : ℝ) ≤ (K : ℝ) ^ 2 * lam := by
    simpa using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (K : ℝ) ^ 2 by nlinarith) (Nat.cast_nonneg lam)
  exact ⟨hMass', by linarith, by linarith, by linarith⟩

open Instance Logarithmic CrossingPattern in
theorem arcIdentifierBits_log {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {G : Instance V k}
    (input : TableInput G) :
    (arcIdentifierBits input : ℝ) ≤ 4 * Real.logb 2 ((Fintype.card V : ℝ) + 2) := by
  let n := Fintype.card V
  let t := Nat.clog 2 (n + 2)
  have ht : 0 < t := Nat.clog_pos (by decide) (by omega)
  have hbase : n ^ 2 + 1 ≤ (n + 2) ^ 2 := by nlinarith only [Nat.zero_le n]
  have hp : (n + 2) ^ 2 ≤ 2 ^ (t * 2) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
  have hb : arcIdentifierBits input ≤ 2 * t := by
    rw [arcIdentifierBits, length_arcAlphabet, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    exact hbase.trans (by simpa only [Nat.mul_comm 2 t] using hp)
  have hlt : (2 : ℝ) ^ t.pred < (n : ℝ) + 2 := by
    exact_mod_cast Nat.pow_pred_clog_lt_self 2 (show 1 < n + 2 by omega)
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hlt.le
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  have hone : (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
    simpa using Real.logb_le_logb_of_le (b := 2) (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ n + 2 by
        linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  have ht' : (t.pred : ℝ) + 1 = t := by exact_mod_cast Nat.succ_pred_eq_of_pos ht
  have hb' : (arcIdentifierBits input : ℝ) ≤ 2 * t := by exact_mod_cast hb
  linarith

theorem harmonic_ratio_with_one (k : ℕ) (h : 2 ≤ (harmonic k : ℝ)) :
    (harmonic k : ℝ) / Real.sqrt (Real.logb 2 (harmonic k)) ≤
      8 * (Real.logb 2 ((k : ℝ) + 1) /
        Real.sqrt (1 + Real.logb 2 (Real.logb 2 ((k : ℝ) + 1)))) := by
  let X := Real.logb 2 ((k : ℝ) + 1)
  have hk : 3 ≤ k := by
    by_contra! hK
    interval_cases k <;> norm_num [harmonic_succ] at h
  have hX : 2 ≤ X := by
    have h₄ : (4 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (show 4 ≤ k + 1 by omega)
    have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 4) h₄
    have hFour : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]
      norm_num [Real.logb_self_eq_one]
    simpa only [hFour, X] using hl
  have hlog : 1 ≤ Real.logb 2 X := by
    simpa using Real.logb_le_logb_of_le (b := 2) (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 2) hX
  have hRoot : Real.sqrt (1 + Real.logb 2 X) ≤ 2 * Real.sqrt (Real.logb 2 X) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ Real.logb 2 X)]
    linarith
  refine (harmonic_ratio_le k h).trans ?_
  change 4 * (X / Real.sqrt (Real.logb 2 X)) ≤ 8 * (X / Real.sqrt (1 + Real.logb 2 X))
  have h₁ : 0 < Real.sqrt (Real.logb 2 X) := Real.sqrt_pos.mpr (by linarith)
  have h₂ : 0 < Real.sqrt (1 + Real.logb 2 X) := Real.sqrt_pos.mpr (by linarith)
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ h₁ h₂]
  calc
    _ ≤ (4 * X) * (2 * Real.sqrt (Real.logb 2 X)) := by gcongr
    _ = _ := by ring

noncomputable def groupedLogCharge (K g P U C₀ C₁ : ℕ) (e : ℝ) : ℝ :=
  let lam := CountingMachine.labelBits K g P U
  let B' := CountingMachine.cliqueBits K g P 1
  e * (K : ℝ) ^ 2 * lam + (C₀ : ℝ) * (K : ℝ) ^ 2 * Real.logb 2 (K * (lam + (B' : ℝ))) +
    2 * (g : ℝ) * P / K + (g : ℝ) * Real.logb 2 K + (C₁ : ℝ) * Real.logb 2 (g * (P + (1 : ℝ)))

def groupedLogCoefficient (R : ℝ) (C₀ C₁ : ℕ) : ℝ :=
  18 * R * 200000 + 2 * C₀ * (2 * 200000 + 8) + 52 * 200000 + 12 + 2 * C₁ * (2 * 200000 + 8)

/-- Bound the exponent of the grouped clique computation and the polynomial
    overheads of its abstract operation budget. -/
theorem groupedLogCharge_le {k : ℕ} [NeZero k] {b K g P U C₀ C₁ : ℕ} {e R : ℝ}
    (hb : 1 ≤ b) (hK : 2 ≤ K) (hP : 1 ≤ P) (hR : 0 ≤ R)
    (hH : (K : ℝ) ^ 32 ≤ Logarithmic.harmonicReal k)
    (hUpper : Logarithmic.harmonicReal k ≤ (K : ℝ) ^ 320) (hg : g = 3 * K ^ 8)
    (hmass : g * P ≤ g + b * (2 * solverCrossings k + g * (2 * solverWidth k)))
    (hU : U ≤ 2 * solverCrossings k * b) (he : e ≤ R / Real.sqrt (Real.logb 2 K)) :
    groupedLogCharge K g P U C₀ C₁ e ≤ groupedLogCoefficient R C₀ C₁ *
      ((b : ℝ) * k * Logarithmic.harmonicReal k / Real.sqrt (Real.logb 2 (Logarithmic.harmonicReal k))) := by
  let H := Logarithmic.harmonicReal k
  let lam := CountingMachine.labelBits K g P U
  let B' := CountingMachine.cliqueBits K g P 1
  obtain ⟨hMass, hWidth, hCliqueSize, hNetworkSize⟩ := groupedMass_bounds hb hK hH hg hmass hU
  have hgNat : 0 < g := by rw [hg]; positivity
  have hB' : 0 < B' := by
    unfold B' CountingMachine.cliqueBits
    positivity
  have hClique : (0 : ℝ) < (lam : ℝ) + B' := by positivity
  have hNetwork : (0 : ℝ) < (g : ℝ) * (P + 1) := by positivity
  have hWidth' : (K : ℝ) ^ 2 * lam ≤ 200000 * b * k * H := by
    simpa only [mul_assoc] using hWidth
  have hCliqueSize' : (lam : ℝ) + B' ≤ 200000 * b * k * H := by
    simpa only [mul_assoc] using hCliqueSize
  have hNetworkSize' : (g : ℝ) * (P + 1) ≤ 200000 * b * k * H := by
    simpa only [mul_assoc] using hNetworkSize
  have hMass' : (g : ℝ) * P ≤ 200000 * b * k * H := by
    apply (show _ ≤ 50000 * ((b : ℝ) * k * H) from hMass).trans
    change 50000 * ((b : ℝ) * k * H) ≤ 200000 * b * k * H
    have hH₀ : 0 ≤ H := zero_le_one.trans (Logarithmic.one_le_harmonicReal k)
    calc
      _ ≤ 200000 * ((b : ℝ) * k * H) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hHk : H ≤ k := by simpa [H, Logarithmic.harmonicReal_eq] using harmonic_le_index k
  have hklog : Real.logb 2 k ≤ 2 * H := by simpa [H, Logarithmic.harmonicReal_eq] using logb_le_two_harmonic k hk
  exact countingSlack_absorbed (A := 200000) (by norm_num) hR (Nat.cast_nonneg C₀) (Nat.cast_nonneg C₁)
    (by exact_mod_cast hb) (by exact_mod_cast hK) hH hUpper hHk hklog (by exact_mod_cast hg)
    (Nat.cast_nonneg P) (Nat.cast_nonneg lam) hWidth' hMass' hClique hCliqueSize' hNetwork hNetworkSize' he

end DSPP.Sparse
