import DSPP.Sparse.SolverBackend

namespace DSPP.Sparse.CountingAdapter

theorem ceil_nat_ratio (n d : ℕ) (hd : 0 < d) :
    ⌈(n : ℝ) / d⌉₊ = (n + d - 1) / d := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ hdr, ← Nat.cast_mul]
    exact_mod_cast (show n ≤ (n + d - 1) / d * d by
      have h := Nat.div_add_mod (n + d - 1) d
      have hm := Nat.mod_lt (n + d - 1) hd
      rw [Nat.mul_comm d] at h
      omega)
  · have hc := (div_le_iff₀ hdr).mp (Nat.le_ceil ((n : ℝ) / d))
    rw [← Nat.cast_mul] at hc
    have hn : n ≤ ⌈(n : ℝ) / d⌉₊ * d := by exact_mod_cast hc
    apply Nat.lt_succ_iff.mp
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_comm d, Nat.succ_mul]
    omega

theorem enlargedStateBound (g P B K C : ℕ) (hg : 2 ≤ g) (hP : 1 ≤ P) (hB : 1 ≤ B) :
    (g * (P + B) + ((2 * K).size + 3)) ^ C ≤
      (g * (P + B) + (2 * K).size + 1) ^ (2 * C) := by
  let x := g * (P + B) + (2 * K).size + 1
  have hx : 2 ≤ x := by
    have h := Nat.mul_le_mul hg (show 2 ≤ P + B by omega)
    dsimp [x]
    omega
  have hxx : x + 2 ≤ x ^ 2 := by
    have hm := Nat.mul_le_mul_left x hx
    nlinarith only [hm, hx]
  have he : g * (P + B) + ((2 * K).size + 3) = x + 2 := by dsimp [x]; omega
  rw [he, pow_mul]
  exact Nat.pow_le_pow_left hxx C

def fuelExponent (K g P B lam width C₀ C₁ : ℕ) : ℕ :=
  K * g + K ^ 2 * lam + K * (lam + width) * (C₀ * K ^ 2) + 2 * g * P +
    g * (P + B) * C₁ + 1

/-- A transition budget whose binary length is polynomial in the unary
metadata. The sharper real estimate is used to bound counted work. -/
def fuel (K g P B lam width C₀ C₁ : ℕ) : ℕ :=
  2 ^ fuelExponent K g P B lam width C₀ C₁

private theorem cast_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

theorem operationBudget_le_fuel {e : ℝ} (he : e ≤ 1) (K g P B lam width C₀ C₁ : ℕ)
    (hK : 1 ≤ K) :
    ((K : ℝ) ^ g + CountingMachine.cliqueBound e K C₀ lam width *
      (2 : ℝ) ^ (2 * (g : ℝ) * P / K)) * ((g : ℝ) * (P + B)) ^ C₁ ≤
      (fuel K g P B lam width C₀ C₁ : ℝ) := by
  let A := K * g
  let D := K ^ 2 * lam
  let F := K * (lam + width) * (C₀ * K ^ 2)
  let Q := 2 * g * P
  let W := g * (P + B) * C₁
  have hSearch : (K : ℝ) ^ g ≤ (2 : ℝ) ^ A := by
    dsimp only [A]
    rw [pow_mul]
    gcongr
    exact cast_le_two_pow K
  have hExp : e * (K : ℝ) ^ 2 * lam ≤ (D : ℝ) := by
    push_cast [D]
    nlinarith only [mul_le_mul_of_nonneg_right he
      (show 0 ≤ (K : ℝ) ^ 2 * lam by positivity)]
  have hClique : CountingMachine.cliqueBound e K C₀ lam width ≤ (2 : ℝ) ^ D * (2 : ℝ) ^ F := by
    dsimp only [CountingMachine.cliqueBound, F]
    rw [pow_mul (2 : ℝ) (K * (lam + width)) (C₀ * K ^ 2), ← Real.rpow_natCast (2 : ℝ) D]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp
    · have h := cast_le_two_pow (K * (lam + width))
      push_cast at h
      gcongr
  have hQueries : (2 : ℝ) ^ (2 * (g : ℝ) * P / K) ≤ (2 : ℝ) ^ Q := by
    rw [← Real.rpow_natCast (2 : ℝ) Q]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
    push_cast [Q]
    exact div_le_self (by positivity) hKr
  have hPoly : ((g : ℝ) * (P + B)) ^ C₁ ≤ (2 : ℝ) ^ W := by
    have h := cast_le_two_pow (g * (P + B))
    push_cast at h
    dsimp only [W]
    rw [pow_mul]
    gcongr
  have hBoth : (K : ℝ) ^ g + CountingMachine.cliqueBound e K C₀ lam width *
      (2 : ℝ) ^ (2 * (g : ℝ) * P / K) ≤ (2 : ℝ) ^ (A + D + F + Q) * 2 := by
    have h₁ : (K : ℝ) ^ g ≤ (2 : ℝ) ^ (A + D + F + Q) :=
      hSearch.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have h₂ : CountingMachine.cliqueBound e K C₀ lam width *
        (2 : ℝ) ^ (2 * (g : ℝ) * P / K) ≤ (2 : ℝ) ^ (A + D + F + Q) := by
      refine (mul_le_mul hClique hQueries (by positivity) (by positivity)).trans ?_
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  calc
    _ ≤ ((2 : ℝ) ^ (A + D + F + Q) * 2) * (2 : ℝ) ^ W :=
      mul_le_mul hBoth hPoly (by positivity) (by positivity)
    _ = (fuel K g P B lam width C₀ C₁ : ℝ) := by
      simp only [fuel, fuelExponent, Nat.cast_pow, Nat.cast_ofNat]
      rw [show K * g + K ^ 2 * lam + K * (lam + width) * (C₀ * K ^ 2) + 2 * g * P +
        g * (P + B) * C₁ + 1 = A + D + F + Q + 1 + W by dsimp [A, D, F, Q, W]; omega]
      rw [pow_add _ _ W, pow_succ]

end DSPP.Sparse.CountingAdapter
