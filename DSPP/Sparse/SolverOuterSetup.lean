import DSPP.Logarithmic.PreparedBitScan
import DSPP.Sparse.SolverInput

namespace DSPP.Sparse

open Logarithmic.Preprocess

/-- Instructions operate on binary registers. In addition to arithmetic,
charge copies of input and output registers, the operation tag, dispatch,
and the local stack index, padded by the supplied natural-valued context. -/
private def setupStep (ctx : ℕ) (op : ArithmeticStep) : ℕ :=
  op.bitWork + 8 * (op.width + ctx.size + 1)

private def setupAdd (ctx a b : ℕ) : PreparedBitRun ℕ :=
  (a + b, setupStep ctx (.add a b (a + b)))

private def setupMul (ctx a b : ℕ) : PreparedBitRun ℕ :=
  (a * b, setupStep ctx (.multiply a b (a * b)))

private def setupDiv (ctx a b : ℕ) : PreparedBitRun ℕ :=
  (a / b, setupStep ctx (.divide a b (a / b)))

private def setupPow (ctx a : ℕ) : ℕ → PreparedBitRun ℕ
  | 0 => (1, 8 * (ctx.size + 1))
  | j + 1 =>
    let tail := setupPow ctx a j
    let r := setupMul ctx tail.1 a
    (r.1, tail.2 + r.2 + setupStep ctx (.subtract (j + 1 : ℕ) 1 j))

private theorem setupPow_result (ctx a j : ℕ) : (setupPow ctx a j).1 = a ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [setupPow, setupMul, pow_succ, ih]

/-- The value is an unreduced numerator and denominator for the harmonic sum.
Each iteration adds one reciprocal by two multiplies and one addition. -/
private def harmonicFraction (ctx : ℕ) : ℕ → PreparedBitRun (ℕ × ℕ)
  | 0 => ((0, 1), 8 * (ctx.size + 1))
  | j + 1 =>
    let old := harmonicFraction ctx j
    let i := setupAdd ctx j 1
    let num := setupMul ctx old.1.1 i.1
    let den := setupMul ctx old.1.2 i.1
    let sum := setupAdd ctx num.1 old.1.2
    ((sum.1, den.1), old.2 + i.2 + num.2 + den.2 + sum.2)

private theorem harmonicFraction_pos (ctx j : ℕ) : 0 < (harmonicFraction ctx j).1.2 := by
  induction j with
  | zero => simp [harmonicFraction]
  | succ j ih =>
    change 0 < (harmonicFraction ctx j).1.2 * (j + 1)
    exact Nat.mul_pos ih (Nat.succ_pos j)

private theorem harmonicFraction_upper (ctx j : ℕ) :
    (harmonicFraction ctx j).1.1 ≤ j * (harmonicFraction ctx j).1.2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let a := (harmonicFraction ctx j).1.1
    let b := (harmonicFraction ctx j).1.2
    change a * (j + 1) + b ≤ (j + 1) * (b * (j + 1))
    have h := Nat.mul_le_mul_right (j + 1) ih
    have hDen := Nat.le_mul_of_pos_right b (Nat.succ_pos j)
    calc
      _ ≤ j * b * (j + 1) + b * (j + 1) := Nat.add_le_add h hDen
      _ = _ := by ring

private theorem harmonicFraction_result (ctx j : ℕ) :
    ((harmonicFraction ctx j).1.1 : ℚ) / (harmonicFraction ctx j).1.2 = harmonic j := by
  induction j with
  | zero => simp [harmonicFraction]
  | succ j ih =>
    let a := (harmonicFraction ctx j).1.1
    let b := (harmonicFraction ctx j).1.2
    have hb : (b : ℚ) ≠ 0 := by exact_mod_cast (harmonicFraction_pos ctx j).ne'
    have hj : (j : ℚ) + 1 ≠ 0 := by positivity
    change ((a * (j + 1) + b : ℕ) : ℚ) / (b * (j + 1) : ℕ) = harmonic (j + 1)
    rw [harmonic_succ, ← ih]
    push_cast
    change ((a : ℚ) * ((j : ℚ) + 1) + b) / ((b : ℚ) * ((j : ℚ) + 1)) =
      (a : ℚ) / b + ((j : ℚ) + 1)⁻¹
    field_simp

private def setupHeight (ctx k : ℕ) : PreparedBitRun ℕ :=
  let r := harmonicFraction ctx k
  let h := setupDiv ctx r.1.1 r.1.2
  (h.1, r.2 + h.2)

private theorem setupHeight_result (ctx k : ℕ) : (setupHeight ctx k).1 = heightFloor k := by
  let r := harmonicFraction ctx k
  change r.1.1 / r.1.2 = ⌊harmonic k⌋₊
  rw [← harmonicFraction_result ctx k, ← Int.floor_toNat, Rat.floor_natCast_div_natCast,
    Int.ofNat_ediv_ofNat] <;> rfl

theorem heightFloor_le_roles (k : ℕ) : heightFloor k ≤ k := by
  rw [← setupHeight_result (k + 1) k]
  unfold setupHeight setupDiv
  exact Nat.div_le_of_le_mul ((harmonicFraction_upper (k + 1) k).trans_eq (Nat.mul_comm _ _))

/-- Search the candidates below the height from largest to smallest. Every
tested square and comparison is charged, including the first accepted one. -/
private def setupSqrtPrefix (ctx height : ℕ) : ℕ → PreparedBitRun ℕ
  | 0 => (0, 8 * (ctx.size + 1))
  | i + 1 =>
    let square := setupMul ctx (i + 1) (i + 1)
    let test := setupStep ctx (.compare square.1 height)
    if square.1 ≤ height then (i + 1, square.2 + test)
    else
      let r := setupSqrtPrefix ctx height i
      (r.1, square.2 + test + r.2 + setupStep ctx (.subtract (i + 1 : ℕ) 1 i))

private theorem setupSqrtPrefix_result (ctx height i : ℕ) :
    (setupSqrtPrefix ctx height i).1 = min i height.sqrt := by
  induction i with
  | zero => simp [setupSqrtPrefix]
  | succ i ih =>
    unfold setupSqrtPrefix
    dsimp only [setupMul]
    split
    · rename_i h
      rw [min_eq_left (Nat.le_sqrt.mpr h)]
    · rename_i h
      have hI : height.sqrt ≤ i := by
        have := Nat.sqrt_lt.mpr (Nat.lt_of_not_ge h)
        omega
      rw [ih, min_eq_right hI, min_eq_right (hI.trans (Nat.le_succ i))]

private def setupLog (ctx : ℕ) (a : ℕ) : PreparedBitRun ℕ :=
  let test := setupStep ctx (.compare a 2)
  if h : 2 ≤ a then
    let half := setupDiv ctx a 2
    let old := setupLog ctx (a / 2)
    let next := setupAdd ctx old.1 1
    (next.1, test + half.2 + old.2 + next.2)
  else (0, test)
termination_by a
decreasing_by apply Nat.log2_terminates; assumption

private theorem setupLog_result (ctx a : ℕ) : (setupLog ctx a).1 = a.log2 := by
  rw [setupLog, Nat.log2_def a]
  split
  · rename_i h
    exact congrArg (· + 1) (setupLog_result ctx (a / 2))
  · rfl
termination_by a
decreasing_by apply Nat.log2_terminates; assumption

private def setupLevelExponent (ctx seed : ℕ) : ℕ → PreparedBitRun ℕ
  | 0 => (seed, 8 * (ctx.size + seed.size + 1))
  | j + 1 =>
    let old := setupLevelExponent ctx seed j
    let first := setupMul ctx 2 old.1
    let second := setupMul ctx 6 j
    let third := setupMul ctx 2 seed
    let partialSum := setupAdd ctx first.1 second.1
    let sum := setupAdd ctx partialSum.1 third.1
    (sum.1, old.2 + first.2 + second.2 + third.2 + partialSum.2 + sum.2)

private theorem setupLevelExponent_result (ctx seed j : ℕ) :
    (setupLevelExponent ctx seed j).1 = countingLevelExponent seed j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [setupLevelExponent, setupMul, setupAdd, countingLevelExponent_succ, ih]

private def setupLevelTest (ctx seed cutoff j log : ℕ) : PreparedBitRun Bool :=
  let e := setupLevelExponent ctx seed j
  let check := setupStep ctx (.compare cutoff 0) + setupStep ctx (.compare e.1 log)
  if cutoff ≠ 0 ∧ e.1 ≤ log then
    let base := setupPow ctx 2 e.1
    let power := setupPow ctx base.1 32
    (decide (power.1 ≤ cutoff), e.2 + check + base.2 + power.2 +
      setupStep ctx (.compare power.1 cutoff))
  else (false, e.2 + check)

private theorem setupLevelTest_result (ctx seed cutoff j : ℕ) :
    (setupLevelTest ctx seed cutoff j cutoff.log2).1 =
      (boundedCountingLevel seed j cutoff).any (fun base => base ^ 32 ≤ cutoff) := by
  unfold setupLevelTest
  simp only [setupLevelExponent_result, setupPow_result, boundedCountingLevel_eq_exponent]
  split <;> simp_all

private def setupFirstFailure (ctx : ℕ) (fits : ℕ → PreparedBitRun Bool) :
    ℕ → ℕ → PreparedBitRun (Option ℕ)
  | 0, _ => (none, 8 * (ctx.size + 1))
  | fuel + 1, j =>
    let test := fits j
    if test.1 then
      let next := setupAdd ctx j 1
      let rest := setupFirstFailure ctx fits fuel next.1
      (rest.1, test.2 + next.2 + rest.2 + setupStep ctx (.subtract (fuel + 1 : ℕ) 1 fuel))
    else (some j, test.2 + 8 * (ctx.size + j.size + 1))

private theorem setupFirstFailure_result (ctx : ℕ) (fits : ℕ → PreparedBitRun Bool) (fuel j : ℕ) :
    (setupFirstFailure ctx fits fuel j).1 = countingFirstFailure (fun i => (fits i).1) fuel j := by
  induction fuel generalizing j with
  | zero => rfl
  | succ fuel ih =>
    cases h : (fits j).1 <;> simp [setupFirstFailure, setupAdd, h, ih]

private def setupLevel (ctx seed cutoff : ℕ) : PreparedBitRun (Option ℕ) :=
  let lg := setupLog ctx cutoff
  let fuel := setupAdd ctx cutoff 1
  let search := setupFirstFailure ctx (fun j => setupLevelTest ctx seed cutoff j lg.1) fuel.1 0
  let work := lg.2 + fuel.2 + search.2 + 8 * (ctx.size + cutoff.size + 1)
  match search.1 with
  | none | some 0 => (none, work)
  | some (j + 1) => (some j, work + setupStep ctx (.subtract (j + 1 : ℕ) 1 j))

private theorem setupLevel_result (ctx Mseed k : ℕ) :
    (setupLevel ctx Mseed (heightFloor k)).1 =
      selectCountingLevel (boundedCountingLevel Mseed) (heightFloor k) := by
  unfold setupLevel
  rw [selectCountingLevel_eq_firstFailure]
  dsimp only [setupAdd]
  simp only [setupFirstFailure_result, setupLog_result, setupLevelTest_result]
  set chosen := countingFirstFailure
    (fun j => (boundedCountingLevel Mseed j (heightFloor k)).any (fun base => base ^ 32 ≤ heightFloor k))
    (heightFloor k + 1) 0
  cases chosen with
  | none => rfl
  | some j => cases j <;> rfl

/-- The joint parameter setup evaluates the harmonic floor once, then
computes the width, crossing cap and selected level. The local stack context
also covers the search inside a test. Heights are at most the number of
demands, exponentiation by two is guarded by the logarithm of the height,
and the final power inside a test has fixed exponent. -/
def solverSetupWithWork (M : CountingMachine) (k : ℕ) :
    PreparedBitRun (Option ℕ × ℕ × ℕ) :=
  let ctx := 4 * k + M.seed + 64
  let h := setupHeight ctx k
  let root := setupSqrtPrefix ctx h.1 h.1
  let level := setupLevel ctx M.seed h.1
  let w := setupMul ctx 2000 k
  let w' := setupAdd ctx root.1 3
  let width := setupMul ctx w.1 w'.1
  let c := setupMul ctx 265 k
  let c' := setupAdd ctx h.1 1
  let cap := setupMul ctx c.1 c'.1
  ((level.1, width.1, cap.1), h.2 + root.2 + level.2 + w.2 + w'.2 + width.2 + c.2 + c'.2 +
    cap.2 + setupStep ctx (.multiply 4 k (4 * k : ℕ)) +
    setupStep ctx (.add (4 * k : ℕ) M.seed (4 * k + M.seed : ℕ)) +
    setupStep ctx (.add (4 * k + M.seed : ℕ) 64 ctx))

theorem solverSetupWithWork_result (M : CountingMachine) (k : ℕ) :
    (solverSetupWithWork M k).1 = (selectedLevel M k, solverWidth k, solverCrossings k) := by
  unfold solverSetupWithWork selectedLevel solverWidth solverCrossings
  dsimp only [setupMul, setupAdd]
  rw [setupSqrtPrefix_result, setupHeight_result, setupLevel_result, min_eq_right (Nat.sqrt_le_self _)]

#guard (setupHeight 7 4).1 == 2
#guard (setupSqrtPrefix 7 15 15).1 == 3

end DSPP.Sparse
