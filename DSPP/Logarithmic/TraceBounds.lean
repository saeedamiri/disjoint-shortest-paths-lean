import DSPP.Logarithmic.IndexedSolver

namespace DSPP.Logarithmic.Preprocess

open DirectedInput

private theorem digits_add (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  rw [Nat.size_le, pow_succ, pow_add]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have hpa : 0 < 2 ^ a.size := by positivity
  have hpb : 0 < 2 ^ b.size := by positivity
  have hma := Nat.le_mul_of_pos_right (2 ^ a.size) hpb
  have hmb := Nat.le_mul_of_pos_left (2 ^ b.size) hpa
  rw [Nat.mul_two]
  omega

private theorem digits_mul (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self a) (Nat.lt_size_self b).le (by positivity)

private theorem digits_pow (a e : ℕ) : (a ^ e).size ≤ e * a.size + 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.succ_mul]
    have h := (digits_mul (a ^ e) a).trans (Nat.add_le_add_right ih _)
    omega

private theorem digits_le (a : ℕ) : a.size ≤ a := by
  apply Nat.size_le.mpr
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ]
    omega

private theorem digits_factorial (a : ℕ) : a.factorial.size ≤ a ^ 2 + 1 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Nat.factorial_succ]
    have h := (digits_mul (a + 1) a.factorial).trans (Nat.add_le_add (digits_le _) ih)
    nlinarith

private theorem descriptionFactor_digits (k x : ℕ) (hk : k + 2 ≤ x) :
    (descriptionFactor k).size ≤ x ^ 2 + 10 * x + 6 := by
  have hx : 1 ≤ x := by omega
  have hpow : (2 ^ (2 * k) : ℕ).size ≤ 2 * x + 1 := by
    rw [Nat.size_pow]
    omega
  have hcube : ((k + 2) ^ 3).size ≤ 3 * x + 1 :=
    (digits_pow _ _).trans (by have := (digits_le (k + 2)).trans hk; omega)
  have hf : k.factorial.size ≤ x ^ 2 + 1 :=
    (digits_factorial _).trans (Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) _) _)
  have hs : ((2 * k + 2) ^ 2).size ≤ 4 * x + 1 :=
    (digits_pow _ _).trans (by have := digits_le (2 * k + 2); omega)
  have hm := (digits_mul _ _).trans (Nat.add_le_add hcube hf)
  have hm' := (digits_mul _ _).trans (Nat.add_le_add hm hs)
  have ha := digits_add 1 (((k + 2) ^ 3 * k.factorial) * (2 * k + 2) ^ 2)
  have h := digits_mul (2 ^ (2 * k)) (1 + (k + 2) ^ 3 * k.factorial * (2 * k + 2) ^ 2)
  unfold descriptionFactor
  norm_num at ha
  omega

private theorem slotCoefficient_digits (k x : ℕ) (hk : k + 2 ≤ x)
    (hw : solverWidth k + 1 ≤ x) : (slotCoefficient k).size ≤ 4 * x ^ 2 + 20 * x + 25 := by
  have h₀ : (5 + k + solverWidth k).size ≤ 5 + 2 * x := by
    have h := digits_le (5 + k + solverWidth k)
    omega
  have h₁ := descriptionFactor_digits k x hk
  have h₂ : ((k + 1) ^ solverWidth k).size ≤ x ^ 2 + 1 := by
    refine (digits_pow _ _).trans (Nat.add_le_add_right ?_ _)
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) ((digits_le _).trans (by omega))
  have h₃ : (arrangementFactor (solverWidth k)).size ≤ 2 * x ^ 2 + 1 := by
    unfold arrangementFactor
    refine (digits_pow _ _).trans (Nat.add_le_add_right ?_ _)
    rw [pow_two, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) ((digits_le _).trans hw))
  unfold slotCoefficient
  refine (digits_add _ _).trans ?_
  have h₄ := digits_add (5 + k + solverWidth k) (descriptionFactor k)
  have h₅ := digits_add (5 + k + solverWidth k + descriptionFactor k) ((k + 1) ^ solverWidth k)
  omega

private theorem originalSearch_digits (n k x : ℕ) (hn : n + 1 ≤ x)
    (hk : pairCount k + 2 ≤ x) (hw : solverWidth (pairCount k) + 1 ≤ x)
    (he : originalExponent k ≤ x) :
    (originalCoefficient k * (n + 1) ^ originalExponent k).size ≤ 40 * x ^ 2 + 200 * x + 250 := by
  have h₀ := slotCoefficient_digits (pairCount k) x hk hw
  have h₁ : (slotCoefficient (pairCount k) ^ 9).size ≤ 9 * (4 * x ^ 2 + 20 * x + 25) + 1 :=
    (digits_pow _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h₀) _)
  have h₂ : ((2 * pairCount k + 1) ^ originalExponent k).size ≤ 2 * x ^ 2 + 1 := by
    refine (digits_pow _ _).trans (Nat.add_le_add_right ?_ _)
    calc
      _ ≤ x * (2 * x) := Nat.mul_le_mul he ((digits_le _).trans (by omega))
      _ = _ := by ring
  have h₃ : ((n + 1) ^ originalExponent k).size ≤ x ^ 2 + 1 :=
    (digits_pow _ _).trans (Nat.add_le_add_right
      (by simpa only [pow_two] using Nat.mul_le_mul he ((digits_le _).trans hn)) _)
  unfold originalCoefficient
  have hb : (60 : ℕ).size ≤ 6 := by decide
  exact (digits_mul _ _).trans (by
    have h₄ := (digits_mul _ _).trans (Nat.add_le_add hb h₁)
    have h₅ := (digits_mul _ _).trans (Nat.add_le_add h₄ h₂)
    omega)

namespace IndexedBinaryInput

variable {n m k : ℕ} (B : IndexedBinaryInput n m k)

/-- A fixed polynomial in the lower bound on explicit input length. This
parameter bounds the dimensions, the search width and the exponent. -/
def dimensionBound : ℕ := 200000 * B.explicitInputBits ^ 2

theorem dimensions_le :
    let x := B.dimensionBound
    1 ≤ x ∧ n + 1 ≤ x ∧ m ≤ x ∧ k + 2 ≤ x ∧ pairCount k + 2 ≤ x ∧
      n + (pairCount k + pairCount k) + 1 ≤ x ∧
      solverWidth (pairCount k) + 1 ≤ x ∧ originalExponent k ≤ x := by
  let L := B.explicitInputBits
  have hL : 1 ≤ L := by unfold L explicitInputBits; omega
  have hn : n + 1 ≤ L := by unfold L explicitInputBits; omega
  have hm : m ≤ L := by unfold L explicitInputBits; omega
  have hk : k + 1 ≤ L := by unfold L explicitInputBits; omega
  have hp : pairCount k ≤ 3 * L := by have := pairCount_le k; omega
  have hlog := Nat.log2_le_self (pairCount k)
  have hw : solverWidth (pairCount k) ≤ 7560 * L ^ 2 := by
    unfold solverWidth
    calc
      _ ≤ 504 * (3 * L) * (5 * L) := by gcongr; omega
      _ = _ := by ring
  have he : originalExponent k ≤ 54540 * L ^ 2 := by
    unfold originalExponent
    have he' := Nat.log2_le_self (k + 1)
    rw [pow_two]
    gcongr <;> omega
  have hsq : L ≤ L ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  change 1 ≤ 200000 * L ^ 2 ∧ n + 1 ≤ 200000 * L ^ 2 ∧ m ≤ 200000 * L ^ 2 ∧
    k + 2 ≤ 200000 * L ^ 2 ∧ pairCount k + 2 ≤ 200000 * L ^ 2 ∧
    n + (pairCount k + pairCount k) + 1 ≤ 200000 * L ^ 2 ∧
    solverWidth (pairCount k) + 1 ≤ 200000 * L ^ 2 ∧ originalExponent k ≤ 200000 * L ^ 2
  omega

/-- The addressable number of slots can be exponential. A binary counter for
them needs only polynomially many bits. -/
theorem slotCounterBits_le : (B.slots + 1).size ≤ 1000 * B.dimensionBound ^ 5 := by
  let x := B.dimensionBound
  let N := n + (pairCount k + pairCount k)
  obtain ⟨hx, hn, hm, hk, hp, hN, hW, he⟩ := B.dimensions_le
  change 1 ≤ x at hx
  change N + 1 ≤ x at hN
  have hb : binaryPrepareVisits N k m ≤ 18 * x ^ 4 := by
    refine (binaryPrepareVisits_le N k m).trans ?_
    calc
      _ ≤ x + (x + x + x + x) + (x * x + (x + x + x + x)) +
          (x * (x + x * (x + x * x)) + x * x * x + x * (x + x + x) + x) := by gcongr <;> omega
      _ = x ^ 4 + 2 * x ^ 3 + 5 * x ^ 2 + 10 * x := by ring
      _ ≤ 18 * x ^ 4 := by
        have h₁ := Nat.pow_le_pow_right hx (show 1 ≤ 4 by decide)
        have h₂ := Nat.pow_le_pow_right hx (show 2 ≤ 4 by decide)
        have h₃ := Nat.pow_le_pow_right hx (show 3 ≤ 4 by decide)
        simp only [pow_one] at h₁
        omega
  let front := m + (1 + 5 * k ^ 2 + binaryPrepareVisits N k m +
    (N + 1) ^ 2 + pairCount k * (N + solverWidth (pairCount k) + 1))
  let search := originalCoefficient k * (n + 1) ^ originalExponent k
  have hfront : front ≤ 36 * x ^ 4 := by
    unfold front
    have h₂ := Nat.pow_le_pow_right hx (show 2 ≤ 4 by decide)
    have h₁ := Nat.pow_le_pow_right hx (show 1 ≤ 4 by decide)
    simp only [pow_one] at h₁
    calc
      _ ≤ x + (1 + 5 * x ^ 2 + 18 * x ^ 4 + x ^ 2 + x * (x + x + x)) := by gcongr <;> omega
      _ = 1 + x + 9 * x ^ 2 + 18 * x ^ 4 := by ring
      _ ≤ _ := by omega
  have hsearch : search.size ≤ 40 * x ^ 2 + 200 * x + 250 :=
    originalSearch_digits n k x hn hp hW he
  have hslots : B.slots + 1 ≤ front + search + (k + 1) := by
    have hs := B.indexedRationalDSPP.2.2
    unfold front search N
    omega
  have h₀ := (digits_le front).trans hfront
  have h₁ := (digits_add front search).trans (Nat.add_le_add_right (Nat.add_le_add h₀ hsearch) _)
  have h₂ := (digits_add (front + search) (k + 1)).trans
    (Nat.add_le_add_right (Nat.add_le_add h₁ ((digits_le _).trans (by omega : k + 1 ≤ x))) _)
  refine (Nat.size_le_size hslots).trans (h₂.trans ?_)
  change _ ≤ 1000 * x ^ 5
  have hp₁ := Nat.pow_le_pow_right hx (show 1 ≤ 5 by decide)
  have hp₂ := Nat.pow_le_pow_right hx (show 2 ≤ 5 by decide)
  have hp₄ := Nat.pow_le_pow_right hx (show 4 ≤ 5 by decide)
  have hc : 1 ≤ x ^ 5 := Nat.one_le_pow _ _ hx
  simp only [pow_one] at hp₁
  omega

end IndexedBinaryInput

end DSPP.Logarithmic.Preprocess
