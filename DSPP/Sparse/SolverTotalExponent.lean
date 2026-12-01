import DSPP.Sparse.SolverSimulation

namespace DSPP.Sparse

open DSPP.Logarithmic

/-- Candidate sorting and generation, including repeated replay table builds.
    The constant term covers the stage, replay-depth and vertex scans. -/
def structuralExponent (k width : ℕ) : ℕ := 32 * k + 4 * width + 6

noncomputable def groupedExponent (R : ℝ) (k C₀ C₁ : ℕ) : ℝ :=
  32 * groupedLogCoefficient R C₀ C₁ * sparseExponent k

/-- The retained row record contributes twice the trie exponent before the
    finite-alphabet simulation. That contribution is separate from the direct
    assignment count and from the native grouped operation exponent. -/
noncomputable def totalExponent (M : CountingMachine) (R : ℝ) (k C₀ C₁ tapeDegree preparationDegree : ℕ) : ℝ :=
  let w := solverWidth k
  let grouped := groupedExponent R k C₀ C₁
  let direct := directExponent (selectedLevel M k) w (solverCrossings k)
  let payload := max preparationDegree (2 * EncodedTable.rowBitExponent k w)
  structuralExponent k w + preparationDegree + max (direct : ℝ) grouped + tapeDegree * max (payload : ℝ) grouped

noncomputable def totalExponentCoefficient (M : CountingMachine) (R : ℝ) (C₀ C₁ tapeDegree preparationDegree : ℕ) : ℝ :=
  let grouped := 32 * groupedLogCoefficient R C₀ C₁
  let direct := 64000 + 1060 * (M.level 0 : ℝ) ^ 32
  64038 + preparationDegree + direct + grouped + tapeDegree * (64014 + preparationDegree + grouped)

theorem totalExponent_le (M : CountingMachine) (hSeed : 1 ≤ M.seed) (R : ℝ) (hR : 0 ≤ R)
    (k C₀ C₁ tapeDegree preparationDegree : ℕ) [NeZero k] :
    totalExponent M R k C₀ C₁ tapeDegree preparationDegree ≤
      totalExponentCoefficient M R C₀ C₁ tapeDegree preparationDegree * sparseExponent k := by
  let q := sparseExponent k
  let w := solverWidth k
  let A := 32 * groupedLogCoefficient R C₀ C₁
  let B := 64000 + 1060 * (M.level 0 : ℝ) ^ 32
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hLin : (k : ℝ) ≤ q := linear_le_sparseExponent k
  have hQ : 1 ≤ q := hK.trans hLin
  have hW : (w : ℝ) ≤ 16000 * q := width_le_sparseExponent k
  have hA : 0 ≤ A := by unfold A groupedLogCoefficient; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hAQ : 0 ≤ A * q := mul_nonneg hA (by linarith)
  have hBQ : 0 ≤ B * q := mul_nonneg hB (by linarith)
  have hPrep : (preparationDegree : ℝ) ≤ preparationDegree * q := by
    simpa using mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg preparationDegree : 0 ≤ (preparationDegree : ℝ))
  have hStructural : (structuralExponent k w : ℝ) ≤ 64038 * q := by
    unfold structuralExponent
    push_cast
    linarith only [hLin, hW, hQ]
  have hRows : ((2 * EncodedTable.rowBitExponent k w : ℕ) : ℝ) ≤ 64014 * q := by
    unfold EncodedTable.rowBitExponent
    push_cast
    linarith only [hLin, hW, hQ]
  have hDirect : (directExponent (selectedLevel M k) w (solverCrossings k) : ℝ) ≤ B * q :=
    directExponent_le M hSeed k
  have hCandidates : max (directExponent (selectedLevel M k) w (solverCrossings k) : ℝ) (A * q) ≤ (B + A) * q := by
    apply max_le
    · rw [add_mul]
      linarith only [hDirect, hAQ]
    · rw [add_mul]
      linarith only [hBQ]
  have hPayload : max ((max preparationDegree (2 * EncodedTable.rowBitExponent k w) : ℕ) : ℝ) (A * q) ≤
      (64014 + preparationDegree + A) * q := by
    rw [Nat.cast_max]
    apply max_le
    · apply max_le
      · rw [add_mul, add_mul]
        linarith only [hPrep, hAQ, hQ]
      · rw [add_mul, add_mul]
        have hPrepQ : 0 ≤ (preparationDegree : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        linarith only [hRows, hPrepQ, hAQ]
    · rw [add_mul, add_mul]
      have hPrepQ : 0 ≤ (preparationDegree : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      linarith only [hPrepQ, hQ]
  have hSimulation := mul_le_mul_of_nonneg_left hPayload (Nat.cast_nonneg tapeDegree : 0 ≤ (tapeDegree : ℝ))
  unfold totalExponent totalExponentCoefficient groupedExponent
  dsimp only
  change (structuralExponent k w : ℝ) + preparationDegree + _ + _ ≤ _
  nlinarith only [hStructural, hPrep, hCandidates, hSimulation]

/-- Pull back a normalized vertex exponent to the original graph. The vertex
    inflation is at most a factor depending only on the demand count. -/
theorem originalVertexPower_le (n k C : ℕ) (hk : 2 ≤ k) {E : ℝ} (hE : 0 ≤ E)
    (hRate : E ≤ C * sparseExponent (DirectedInput.pairCount k)) :
    (((n + (DirectedInput.pairCount k + DirectedInput.pairCount k) + 2 : ℕ) : ℝ) ^ E) ≤
      (((k + 1) ^ (C * k ^ 2) : ℕ) : ℝ) * ((n : ℝ) + 2) ^ (2 * C * manuscriptExponent k) := by
  let : NeZero k := ⟨by omega⟩
  have hPairs : DirectedInput.pairCount k = k := by rw [DirectedInput.pairCount_eq_max, max_eq_right hk]
  rw [hPairs] at hRate ⊢
  have hBase : ((n + (k + k) + 2 : ℕ) : ℝ) ≤ ((k : ℝ) + 1) * ((n : ℝ) + 2) := by
    push_cast
    nlinarith only [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)) (Nat.cast_nonneg k : 0 ≤ (k : ℝ))]
  have hSquare : E ≤ (C : ℝ) * (k : ℝ) ^ 2 := hRate.trans
    (mul_le_mul_of_nonneg_left (sparseExponent_le_square k) (Nat.cast_nonneg C))
  have hM : E ≤ 2 * C * manuscriptExponent k := by
    calc
      _ ≤ C * sparseExponent k := hRate
      _ ≤ C * (2 * manuscriptExponent k) := mul_le_mul_of_nonneg_left
        (sparseExponent_le_manuscript k) (Nat.cast_nonneg C)
      _ = _ := by ring
  refine (Real.rpow_le_rpow (by positivity) hBase hE).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity)]
  push_cast
  refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le
    (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) hM)
    (by positivity) (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le
    (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]) (by push_cast; exact hSquare)

end DSPP.Sparse
