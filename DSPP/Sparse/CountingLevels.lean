import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

namespace DSPP.Sparse

private def levelExponent (seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | j + 1 => 2 * levelExponent seed j + 6 * j + 2 * seed

/-- The clique levels used by the counting recursion in the application of
Nguyen, Proposition 3.1. Store the level as a power of two. -/
def countingLevel (seed j : ℕ) : ℕ := 2 ^ levelExponent seed j

private theorem levelExponent_lower (seed : ℕ) (hseed : 1 ≤ seed) (j : ℕ) :
    j + seed ≤ levelExponent seed j := by
  induction j with
  | zero => simp [levelExponent]
  | succ j ih => simp only [levelExponent]; omega

theorem countingLevel_two (seed : ℕ) (hseed : 1 ≤ seed) (j : ℕ) :
    2 ≤ countingLevel seed j := by
  calc
    2 = 2 ^ 1 := by rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (hseed.trans ((Nat.le_add_left _ _).trans
      (levelExponent_lower seed hseed j)))

theorem countingLevel_step (seed : ℕ) (hseed : 1 ≤ seed) (j : ℕ) :
    countingLevel seed j < countingLevel seed (j + 1) ∧
    countingLevel seed (j + 1) ≤ countingLevel seed j ^ 10 := by
  have hl := levelExponent_lower seed hseed j
  unfold countingLevel
  simp only [levelExponent, ← pow_mul]
  exact ⟨Nat.pow_lt_pow_right (by decide) (by omega), Nat.pow_le_pow_right (by decide) (by omega)⟩

/-- Compute the level only if it fits. The exponent is compared with the
binary logarithm of the cutoff before the power is formed. -/
def boundedCountingLevel (seed j cutoff : ℕ) : Option ℕ :=
  let e := levelExponent seed j
  if cutoff ≠ 0 ∧ e ≤ cutoff.log2 then some (2 ^ e) else none

theorem boundedCountingLevel_spec (seed j cutoff : ℕ) :
    boundedCountingLevel seed j cutoff =
      if countingLevel seed j ≤ cutoff then some (countingLevel seed j) else none := by
  have h : cutoff ≠ 0 ∧ levelExponent seed j ≤ cutoff.log2 ↔ countingLevel seed j ≤ cutoff := by
    constructor
    · rintro ⟨hc, he⟩
      exact (Nat.le_log2 hc).mp he
    · intro he
      have hcut : cutoff ≠ 0 := by
        have : 0 < countingLevel seed j := Nat.two_pow_pos _
        omega
      exact ⟨hcut, (Nat.le_log2 hcut).mpr he⟩
  change (if cutoff ≠ 0 ∧ levelExponent seed j ≤ cutoff.log2 then
    some (countingLevel seed j) else none) = _
  exact ite_cond_congr (propext h)

private def firstFailure (fits : ℕ → Bool) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel + 1, start => if fits start then firstFailure fits fuel (start + 1) else some start

private theorem firstFailure_spec (fits : ℕ → Bool) (fuel start j : ℕ) :
    firstFailure fits fuel start = some j ↔
      start ≤ j ∧ j < start + fuel ∧ fits j = false ∧
        ∀ i, start ≤ i → i < j → fits i = true := by
  induction fuel generalizing start with
  | zero => simp [firstFailure]; omega
  | succ fuel ih =>
    cases ht : fits start with
    | false =>
      simp only [firstFailure, ht, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨le_rfl, by omega, ht, fun i h₁ h₂ => False.elim (by omega)⟩
      · rintro ⟨hj, _, _, hprev⟩
        by_contra hn
        have := hprev start le_rfl (by omega)
        simp_all
    | true =>
      simp only [firstFailure, ht, ↓reduceIte, ih]
      constructor
      · rintro ⟨hstart, hbound, hj, hprev⟩
        refine ⟨by omega, by omega, hj, fun i hi hij => ?_⟩
        by_cases he : i = start
        · simpa [he] using ht
        · exact hprev i (by omega) hij
      · rintro ⟨hstart, hbound, hj, hprev⟩
        have hne : start ≠ j := by rintro rfl; simp_all
        exact ⟨by omega, by omega, hj, fun i hi hij => hprev i (by omega) hij⟩

private theorem firstFailure_none (fits : ℕ → Bool) (fuel start : ℕ) :
    firstFailure fits fuel start = none ↔
      ∀ i, start ≤ i → i < start + fuel → fits i = true := by
  induction fuel generalizing start with
  | zero => simp [firstFailure]; omega
  | succ fuel ih =>
    cases ht : fits start with
    | false =>
      simp only [firstFailure, ht, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
      intro h
      simpa [ht] using h start le_rfl (by omega)
    | true =>
      simp only [firstFailure, ht, ↓reduceIte, ih]
      constructor
      · intro h i hi hib
        by_cases he : i = start
        · simpa [he] using ht
        · exact h i (by omega) (by omega)
      · intro h i hi hib
        exact h i (by omega) (by omega)

/-- Choose the last level before the first failed comparison. The cutoff is the
floor of the rational height. The supplied evaluator only returns values up
to that cutoff, so testing a level never computes an unbounded power of two. -/
def selectCountingLevel (boundedK : ℕ → ℕ → Option ℕ) (cutoff : ℕ) : Option ℕ := do
  let first ← firstFailure (fun j => (boundedK j cutoff).any (fun K => K ^ 32 ≤ cutoff))
    (cutoff + 1) 0
  match first with
  | 0 => none
  | j + 1 => some j

/-- The recurrence used before constructing a checked counting level. -/
def countingLevelExponent := levelExponent

@[simp] theorem countingLevelExponent_zero (seed : ℕ) : countingLevelExponent seed 0 = seed := rfl

@[simp] theorem countingLevelExponent_succ (seed j : ℕ) :
    countingLevelExponent seed (j + 1) = 2 * countingLevelExponent seed j + 6 * j + 2 * seed := rfl

theorem boundedCountingLevel_eq_exponent (seed j cutoff : ℕ) :
    boundedCountingLevel seed j cutoff =
      if cutoff ≠ 0 ∧ countingLevelExponent seed j ≤ cutoff.log2 then
        some (2 ^ countingLevelExponent seed j)
      else none := rfl

def countingFirstFailure := firstFailure

@[simp] theorem countingFirstFailure_zero (fits : ℕ → Bool) (start : ℕ) :
    countingFirstFailure fits 0 start = none := rfl

@[simp] theorem countingFirstFailure_succ (fits : ℕ → Bool) (fuel start : ℕ) :
    countingFirstFailure fits (fuel + 1) start =
      if fits start then countingFirstFailure fits fuel (start + 1) else some start := rfl

theorem selectCountingLevel_eq_firstFailure (boundedK : ℕ → ℕ → Option ℕ) (cutoff : ℕ) :
    selectCountingLevel boundedK cutoff = (do
      let first ← countingFirstFailure (fun j => (boundedK j cutoff).any (fun K => K ^ 32 ≤ cutoff))
        (cutoff + 1) 0
      match first with
      | 0 => none
      | j + 1 => some j) := rfl

private theorem level_index_le (K : ℕ → ℕ) (hK : 2 ≤ K 0)
    (hstep : ∀ j, K j < K (j + 1)) (j : ℕ) : j + 2 ≤ K j := by
  induction j with
  | zero => exact hK
  | succ j ih => have := hstep j; omega

/-- A returned level fits exactly, and the next level exceeds the cutoff.
Returning no level is equivalent to failure at the first level. -/
theorem selectCountingLevel_spec (boundedK : ℕ → ℕ → Option ℕ) (K : ℕ → ℕ)
    (hK : 2 ≤ K 0) (hstep : ∀ j, K j < K (j + 1))
    (hbounded : ∀ j c, boundedK j c = if K j ≤ c then some (K j) else none) (c : ℕ) :
    (selectCountingLevel boundedK c = none ↔ c < K 0 ^ 32) ∧
    (∀ j, selectCountingLevel boundedK c = some j → K j ^ 32 ≤ c ∧ c < K (j + 1) ^ 32) := by
  let fits : ℕ → Bool := fun j => (boundedK j c).any (fun t => t ^ 32 ≤ c)
  have hs : ∀ j, fits j = true ↔ K j ^ 32 ≤ c := by
    intro j
    have hpow : K j ≤ K j ^ 32 := le_self_pow (by have := level_index_le K hK hstep j; omega) (by decide)
    by_cases h : K j ≤ c
    · simp [fits, hbounded, h]
    · have hnot : ¬ K j ^ 32 ≤ c := fun hc => h (hpow.trans hc)
      simp [fits, hbounded, h, hnot]
  have hfail : fits c = false := by
    rw [← Bool.not_eq_true, hs]
    have hpow : K c ≤ K c ^ 32 := le_self_pow (by have := level_index_le K hK hstep c; omega) (by decide)
    have := level_index_le K hK hstep c
    omega
  have hsome : ∃ t, firstFailure fits (c + 1) 0 = some t := by
    cases he : firstFailure fits (c + 1) 0 with
    | some t => exact ⟨t, rfl⟩
    | none =>
      have h := (firstFailure_none fits (c + 1) 0).1 he c (by omega) (by omega)
      simp_all
  obtain ⟨t, ht⟩ := hsome
  have ht' := (firstFailure_spec fits (c + 1) 0 t).1 ht
  change ((firstFailure fits (c + 1) 0).bind _ = none ↔ _) ∧
    (∀ j, (firstFailure fits (c + 1) 0).bind _ = some j → _)
  rw [ht]
  cases t with
  | zero =>
    have hneg : c < K 0 ^ 32 := by
      apply Nat.lt_of_not_ge
      intro h
      have := (hs 0).2 h
      simp_all
    simp [hneg]
  | succ t =>
    have hfit : K t ^ 32 ≤ c := (hs t).1 (ht'.2.2.2 t (by omega) (by omega))
    have hfit₀ : K 0 ^ 32 ≤ c := (hs 0).1 (ht'.2.2.2 0 (by omega) (by omega))
    have hnext : c < K (t + 1) ^ 32 := by
      apply Nat.lt_of_not_ge
      intro h
      have := (hs (t + 1)).2 h
      simp_all
    constructor
    · simp [Nat.not_lt.mpr hfit₀]
    · intro j hj
      have hj' : t = j := by simpa using hj
      subst j
      exact ⟨hfit, hnext⟩

theorem select_countingLevel_spec (seed : ℕ) (hseed : 1 ≤ seed) (c : ℕ) :
    (selectCountingLevel (boundedCountingLevel seed) c = none ↔ c < countingLevel seed 0 ^ 32) ∧
    (∀ j, selectCountingLevel (boundedCountingLevel seed) c = some j →
      countingLevel seed j ^ 32 ≤ c ∧ c < countingLevel seed (j + 1) ^ 32) :=
  selectCountingLevel_spec _ _ (countingLevel_two seed hseed 0)
    (fun j => (countingLevel_step seed hseed j).1) (boundedCountingLevel_spec seed) c

set_option exponentiation.threshold 320 in
/-- The gap between consecutive available levels changes the exponent 32 by
at most a fixed factor of ten. Both comparisons use the same exact height. -/
theorem selectedCountingLevel_window {F : Type*} [Semiring F] [LinearOrder F]
    [IsStrictOrderedRing F] [FloorSemiring F] (H : F) (hH : 0 ≤ H)
    {K Knext : ℕ} (hfit : K ^ 32 ≤ ⌊H⌋₊) (hfail : ⌊H⌋₊ < Knext ^ 32)
    (hgap : Knext ≤ K ^ 10) :
    (K : F) ^ 32 ≤ H ∧ H < (K : F) ^ 320 := by
  have hnot : ¬ (Knext : F) ^ 32 ≤ H := by
    intro h
    exact (Nat.not_le_of_lt hfail) ((Nat.le_floor_iff hH).2 (by exact_mod_cast h))
  refine ⟨by exact_mod_cast (Nat.le_floor_iff hH).1 hfit, (lt_of_not_ge hnot).trans_le ?_⟩
  have h : Knext ^ 32 ≤ K ^ 320 := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left hgap 32
  exact_mod_cast h

end DSPP.Sparse
