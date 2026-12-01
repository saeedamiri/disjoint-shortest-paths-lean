import DSPP.Sparse.SolverGrowth
import DSPP.Sparse.SolverEncoding

namespace DSPP.Sparse

private theorem pow_eq_two_rpow_log {x : ℝ} (hx : 0 < x) (t : ℕ) :
    x ^ t = (2 : ℝ) ^ ((t : ℝ) * Real.logb 2 x) := by
  rw [mul_comm, Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hx]

/-- Put the native operation and state bounds on one exponential scale. The
    additive terms account for the integral clique ceiling and the first step. -/
theorem grouped_native_exponential {K g P U C₀ C₁ price operations state : ℕ} {e : ℝ}
    (hK : 1 ≤ K) (hg : 1 ≤ g) (hP : 1 ≤ P) (he : 0 ≤ e) (hPrice : 1 ≤ price)
    (hOps : (operations : ℝ) ≤
      ((K : ℝ) ^ g + CountingMachine.cliqueCeiling e K C₀ (CountingMachine.labelBits K g P U)
        (CountingMachine.cliqueBits K g P 1) * (2 : ℝ) ^ (2 * (g : ℝ) * P / K) * price) *
        ((g : ℝ) * (P + 1)) ^ C₁)
    (hState : (state : ℝ) ≤
      CountingMachine.cliqueCeiling e K C₀ (CountingMachine.labelBits K g P U)
        (CountingMachine.cliqueBits K g P 1) + ((g : ℝ) * (P + 1) + (2 * K).size + 1) ^ C₁) :
    let L := groupedLogCharge K g P U C₀ C₁ e
    (operations : ℝ) + 1 ≤ 4 * price * (2 : ℝ) ^ L ∧
      (state : ℝ) ≤ 2 * (2 : ℝ) ^ L + ((g : ℝ) * (P + 1) + (2 * K).size + 1) ^ C₁ := by
  let lam := CountingMachine.labelBits K g P U
  let B' := CountingMachine.cliqueBits K g P 1
  let X := (K : ℝ) * (lam + (B' : ℝ))
  let Y := (g : ℝ) * (P + 1)
  let A := e * (K : ℝ) ^ 2 * lam + (C₀ : ℝ) * (K : ℝ) ^ 2 * Real.logb 2 X
  let E := 2 * (g : ℝ) * P / K
  let G := (g : ℝ) * Real.logb 2 K
  let Z := (C₁ : ℝ) * Real.logb 2 Y
  let L := groupedLogCharge K g P U C₀ C₁ e
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hB : 1 ≤ B' := by
    unfold B' CountingMachine.cliqueBits
    have hG := Nat.one_le_pow 2 g (by omega : 0 < g)
    simpa only [Nat.mul_one] using hG.trans (Nat.le_add_left (g ^ 2) _)
  have hX : 1 ≤ X := by
    unfold X
    have hB' : (1 : ℝ) ≤ B' := by exact_mod_cast hB
    nlinarith only [hK', hB', (show (0 : ℝ) ≤ lam from Nat.cast_nonneg lam), mul_nonneg (sub_nonneg.mpr hK')
      (show 0 ≤ (lam : ℝ) + B' - 1 by linarith)]
  have hY : 1 ≤ Y := by
    unfold Y
    simpa using mul_le_mul hg' (le_add_of_nonneg_left (Nat.cast_nonneg P) : (1 : ℝ) ≤ P + 1)
      (by norm_num) (by linarith)
  have hG : 0 ≤ G := mul_nonneg (Nat.cast_nonneg g) (Real.logb_nonneg (by norm_num) hK')
  have hZ : 0 ≤ Z := mul_nonneg (Nat.cast_nonneg C₁) (Real.logb_nonneg (by norm_num) hY)
  have hA : 0 ≤ A := by
    have hLog := Real.logb_nonneg (b := 2) (by norm_num) hX
    unfold A
    positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hL : L = A + E + G + Z := rfl
  have hRaw : CountingMachine.cliqueBound e K C₀ lam B' = (2 : ℝ) ^ A := by
    unfold CountingMachine.cliqueBound A
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), pow_eq_two_rpow_log (x := X) (by linarith)]
    simp only [Nat.cast_mul, Nat.cast_pow]
  have hCeiling : (CountingMachine.cliqueCeiling e K C₀ lam B' : ℝ) ≤ 2 * (2 : ℝ) ^ A := by
    have h := CountingMachine.cliqueCeiling_le_add_one e K C₀ lam B'
    rw [hRaw] at h
    linarith only [h, Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hA]
  have hLeft : (K : ℝ) ^ g * Y ^ C₁ ≤ (2 : ℝ) ^ L := by
    rw [pow_eq_two_rpow_log (by linarith : 0 < (K : ℝ)), pow_eq_two_rpow_log (by linarith : 0 < Y),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    change G + Z ≤ L
    linarith only [hL, hA, hE]
  have hRight : (CountingMachine.cliqueCeiling e K C₀ lam B' : ℝ) * (2 : ℝ) ^ E * price * Y ^ C₁ ≤
      2 * price * (2 : ℝ) ^ L := by
    have hYpow : Y ^ C₁ = (2 : ℝ) ^ Z := pow_eq_two_rpow_log (by linarith : 0 < Y) C₁
    have hSum : A + E + Z ≤ L := by rw [hL]; linarith only [hG]
    calc
      _ ≤ (2 * (2 : ℝ) ^ A) * (2 : ℝ) ^ E * price * Y ^ C₁ := by gcongr
      _ = 2 * price * (2 : ℝ) ^ (A + E + Z) := by
        rw [hYpow, Real.rpow_add (by norm_num : (0 : ℝ) < 2) (A + E) Z,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2) A E]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hSum) (by positivity)
  have hOp : (operations : ℝ) ≤ (2 : ℝ) ^ L + 2 * price * (2 : ℝ) ^ L := by
    change (operations : ℝ) ≤ ((K : ℝ) ^ g + (CountingMachine.cliqueCeiling e K C₀ lam B' : ℝ) *
      (2 : ℝ) ^ E * price) * Y ^ C₁ at hOps
    rw [add_mul] at hOps
    exact hOps.trans (add_le_add hLeft hRight)
  have hLX : 1 ≤ (2 : ℝ) ^ L := Real.one_le_rpow (by norm_num) (by linarith only [hL, hA, hE, hG, hZ])
  have hPrice' : (1 : ℝ) ≤ price := by exact_mod_cast hPrice
  change (operations : ℝ) + 1 ≤ 4 * price * (2 : ℝ) ^ L ∧ _
  refine ⟨by nlinarith only [hOp, hLX, mul_nonneg (sub_nonneg.mpr hPrice') (show 0 ≤ (2 : ℝ) ^ L by positivity)], ?_⟩
  refine hState.trans (add_le_add (hCeiling.trans ?_) le_rfl)
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by norm_num)
  linarith only [hL, hE, hG, hZ]

open DSPP.Logarithmic in
theorem grouped_twoPower_le_vertices {k N b K g P U C₀ C₁ : ℕ} [NeZero k] {e R : ℝ}
    (hb : 1 ≤ b) (hbN : (b : ℝ) ≤ 4 * Real.logb 2 ((N : ℝ) + 2))
    (hK : 2 ≤ K) (hP : 1 ≤ P) (hR : 0 ≤ R)
    (hH : (K : ℝ) ^ 32 ≤ harmonicReal k) (hUpper : harmonicReal k ≤ (K : ℝ) ^ 320)
    (hg : g = 3 * K ^ 8)
    (hmass : g * P ≤ g + b * (2 * solverCrossings k + g * (2 * solverWidth k)))
    (hU : U ≤ 2 * solverCrossings k * b) (he : e ≤ R / Real.sqrt (Real.logb 2 K)) :
    (2 : ℝ) ^ groupedLogCharge K g P U C₀ C₁ e ≤
      ((N : ℝ) + 2) ^ (32 * groupedLogCoefficient R C₀ C₁ * sparseExponent k) := by
  let X := (N : ℝ) + 2
  let C := groupedLogCoefficient R C₀ C₁
  have hX : 0 < X := by unfold X; positivity
  have hC : 0 ≤ C := by unfold C groupedLogCoefficient; positivity
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hSmall : (2 : ℝ) ≤ harmonicReal k := by
    have hPow : (2 : ℝ) ≤ (K : ℝ) ^ 32 := hK'.trans
      (le_self_pow₀ (by linarith) (by decide : 32 ≠ 0))
    exact hPow.trans hH
  have hRatio : harmonicReal k / Real.sqrt (Real.logb 2 (harmonicReal k)) ≤
      8 * (Real.logb 2 ((k : ℝ) + 1) / Real.sqrt (1 + Real.logb 2 (Real.logb 2 ((k : ℝ) + 1)))) := by
    rw [harmonicReal_eq] at hSmall ⊢
    exact harmonic_ratio_with_one k hSmall
  have hRate : (k : ℝ) * harmonicReal k / Real.sqrt (Real.logb 2 (harmonicReal k)) ≤ 8 * sparseExponent k := by
    unfold sparseExponent
    rw [mul_div_assoc, mul_div_assoc]
    calc
      _ ≤ (k : ℝ) * (8 * (Real.logb 2 ((k : ℝ) + 1) /
          Real.sqrt (1 + Real.logb 2 (Real.logb 2 ((k : ℝ) + 1))))) :=
        mul_le_mul_of_nonneg_left hRatio (Nat.cast_nonneg k)
      _ = _ := by ring
  have hSparse : 0 ≤ sparseExponent k := (Nat.cast_nonneg k).trans (linear_le_sparseExponent k)
  have hNative := groupedLogCharge_le (C₀ := C₀) (C₁ := C₁) hb hK hP hR hH hUpper hg hmass hU he
  have hExp : groupedLogCharge K g P U C₀ C₁ e ≤ Real.logb 2 X * (32 * C * sparseExponent k) := by
    apply hNative.trans
    calc
      _ = C * ((b : ℝ) * ((k : ℝ) * harmonicReal k / Real.sqrt (Real.logb 2 (harmonicReal k)))) := by
        unfold C
        ring
      _ ≤ C * ((4 * Real.logb 2 X) * (8 * sparseExponent k)) := by
        have hH₀ : 0 ≤ harmonicReal k := by linarith
        have hRatio₀ : 0 ≤ (k : ℝ) * harmonicReal k / Real.sqrt (Real.logb 2 (harmonicReal k)) := by positivity
        have hbN' : (b : ℝ) ≤ 4 * Real.logb 2 X := hbN
        exact mul_le_mul_of_nonneg_left (mul_le_mul hbN' hRate hRatio₀
          ((Nat.cast_nonneg b : 0 ≤ (b : ℝ)).trans hbN')) hC
      _ = _ := by ring
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hExp).trans_eq ?_
  rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_logb (by norm_num) (by norm_num) hX]

/-- The tape operator retains the complete packed provider record. The row term
    may be much larger than the query payload and is charged at every transition. -/
def finiteTapeCharge (degree operations retained state : ℕ) : ℕ :=
  degree * (operations + 1) * (retained + state + 2) ^ degree

/-- The retained provider and the grouping input share the tape. Include the
    space for indices and the protocol fields of the provider. -/
def PreparedQueries.retainedTapeEnvelope {n k c x a g : ℕ} (Q : PreparedQueries n k c x a g)
    (dimension groupingInputLength : ℕ) : ℕ :=
  Q.sequentialFootprint dimension + groupingInputLength + 6 * (g + Q.budget) + 48

theorem finiteTapeCharge_mono {degree operations retained state operations' retained' state' : ℕ}
    (ho : operations ≤ operations') (hr : retained ≤ retained') (hs : state ≤ state') :
    finiteTapeCharge degree operations retained state ≤ finiteTapeCharge degree operations' retained' state' := by
  unfold finiteTapeCharge
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right ho 1))
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add hr hs) 2) _)

theorem finiteTapeCharge_le {base A D u v : ℝ} {degree operations retained state : ℕ}
    (hBase : 1 ≤ base) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hOps : (operations : ℝ) + 1 ≤ A * base ^ u)
    (hState : (retained : ℝ) + state + 2 ≤ D * base ^ v) :
    (finiteTapeCharge degree operations retained state : ℝ) ≤
      ((degree : ℝ) * A * D ^ degree) * base ^ (u + degree * v) := by
  unfold finiteTapeCharge
  push_cast
  calc
    _ ≤ (degree : ℝ) * (A * base ^ u) * (D * base ^ v) ^ degree := by gcongr
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast (by linarith : 0 ≤ base), mul_comm v (degree : ℝ),
        Real.rpow_add (by linarith : 0 < base)]
      ring

end DSPP.Sparse
