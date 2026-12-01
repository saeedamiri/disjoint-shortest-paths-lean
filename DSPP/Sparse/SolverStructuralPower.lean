import DSPP.Sparse.SolverStructuralTrace

namespace DSPP.Sparse.Structural

open EncodedTable

private structure VertexPower (base amount : ℕ) where
  coefficient : ℕ
  degree : ℕ
  work : amount ≤ coefficient * base ^ degree

private def VertexPower.scalar (base amount : ℕ) : VertexPower base amount :=
  ⟨amount, 0, by simp⟩

private def VertexPower.add {base a b : ℕ} (h : 0 < base)
    (L : VertexPower base a) (R : VertexPower base b) : VertexPower base (a + b) :=
  ⟨L.coefficient + R.coefficient, max L.degree R.degree, by
    rw [Nat.add_mul]
    exact Nat.add_le_add (L.work.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (le_max_left _ _))))
      (R.work.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (le_max_right _ _))))⟩

private def VertexPower.mul {base a b : ℕ} (L : VertexPower base a)
    (R : VertexPower base b) : VertexPower base (a * b) :=
  ⟨L.coefficient * R.coefficient, L.degree + R.degree, by
    refine (Nat.mul_le_mul L.work R.work).trans_eq ?_
    rw [pow_add]
    ring⟩

private def VertexPower.pow {base a : ℕ} (L : VertexPower base a) (d : ℕ) : VertexPower base (a ^ d) :=
  ⟨L.coefficient ^ d, L.degree * d, by
    refine (Nat.pow_le_pow_left L.work d).trans_eq ?_
    rw [mul_pow, pow_mul]⟩

-- Expansion leaves the five size parameters intact. Each one has its own
-- checked vertex bound, including the eager candidates before deduplication.
local macro "expandStageBudgets" : tactic => `(tactic|
  simp only [stagesBudget, stageBudget, stageRowsBudget, cellRowBudget, orderedCellsBudget,
    cellsBudget, cellDescriptionsBudget, cellMembershipBudget, maskCmpBudget, maskKeyBudget,
    orderedSplitsBudget, inputSplitsBudget, splitCandidatesBudget, splitDescriptionsBudget,
    splitFamilyBudget, fibersBudget, fiberBudget, maskBudget, regularCellsBudget,
    legalSplitBudget, splitKeyBudget, splitCmpBudget, partitionBudget, vertexPairBudget,
    maskEqualityBudget, vertexMemBudget, childFamilyEqualityBudget, splitChildBound,
    demandListsBudget, keyBudget, alphabetWork])

private theorem rowBase_le (N k : ℕ) : k * N ^ 2 + 1 ≤ (k + 1) * (N + 2) ^ 2 := by
  rw [Nat.add_mul, Nat.one_mul]
  refine Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) ?_
  exact Nat.one_le_pow _ _ (by omega)

private def baseVertexPower (N : ℕ) : VertexPower (N + 2) N :=
  ⟨1, 1, by simp only [Nat.one_mul, pow_one]; omega⟩

private def boxVertexPower (N k : ℕ) : VertexPower (N + 2) (((N + 2) ^ k) ^ 2) :=
  ⟨1, 2 * k, by rw [Nat.one_mul, ← pow_mul, Nat.mul_comm k 2]⟩

private def cellVertexPower (N k : ℕ) : VertexPower (N + 2) (rowSlots N k 0) :=
  ⟨2, 4 * k, by simpa only [pow_zero, Nat.mul_zero, add_zero, Nat.mul_one] using rowSlots_le N k 0⟩

private def splitVertexPower (N k : ℕ) : VertexPower (N + 2) (splitSlots N k) :=
  ⟨4 + k.factorial, 8 * k, splitSlots_le N k⟩

private def rowVertexPower (N k width : ℕ) : VertexPower (N + 2) (rowsPerCell N k width) :=
  ⟨(k + 1) ^ width, 2 * width, by
    unfold rowsPerCell
    refine (Nat.pow_le_pow_left (rowBase_le N k) width).trans_eq ?_
    rw [mul_pow, ← pow_mul]⟩

open Lean in
private partial def vertexPowerTerm (base positive : Expr) (atoms : Array (Expr × Expr))
    (amount : Expr) : Expr := Id.run do
  let amount := amount.consumeMData
  for (size, bound) in atoms do
    if amount == size then return bound
  let op := amount.getAppFn.constName?
  let args := amount.getAppArgs
  if op == some ``HAdd.hAdd || op == some ``Nat.add then
    let a := args[args.size - 2]!
    let b := args[args.size - 1]!
    return mkAppN (mkConst ``VertexPower.add) #[base, a, b, positive,
      vertexPowerTerm base positive atoms a, vertexPowerTerm base positive atoms b]
  if op == some ``HMul.hMul || op == some ``Nat.mul then
    let a := args[args.size - 2]!
    let b := args[args.size - 1]!
    return mkAppN (mkConst ``VertexPower.mul) #[base, a, b,
      vertexPowerTerm base positive atoms a, vertexPowerTerm base positive atoms b]
  if op == some ``HPow.hPow || op == some ``Nat.pow then
    let a := args[args.size - 2]!
    let d := args[args.size - 1]!
    return mkAppN (mkConst ``VertexPower.pow) #[base, a, vertexPowerTerm base positive atoms a, d]
  return mkAppN (mkConst ``VertexPower.scalar) #[base, amount]

open Lean Meta Elab Tactic in
local elab "composeVertexPower " positive:ident atoms:ident* : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← whnf (← goal.getType)
    unless target.isAppOfArity ``VertexPower 2 do throwError "expected a vertex power goal, got {target}"
    let args := target.getAppArgs
    let positive := mkFVar (← getFVarId positive)
    let atoms ← atoms.mapM fun atom => do
      let a := mkFVar (← getFVarId atom)
      let target ← whnf (← inferType a)
      unless target.isAppOfArity ``VertexPower 2 do throwError "expected a vertex power bound, got {target}"
      return (target.getAppArgs.back!, a)
    goal.assign (vertexPowerTerm args[0]! positive atoms args[1]!)
  replaceMainGoal []

set_option maxHeartbeats 1000000 in
/-- Compose the bounds by addition, multiplication and fixed-size powers.
    Both projections used for the final estimate are independent of `N`. -/
private def stageVertexPower (N k width : ℕ) : VertexPower (N + 2) (stagesBudget 1 N k width (N + 1) 0) := by
  let vertex := baseVertexPower N
  let boxes := boxVertexPower N k
  let cells := cellVertexPower N k
  let splits := splitVertexPower N k
  let rows := rowVertexPower N k width
  have positive : 0 < N + 2 := by omega
  expandStageBudgets
  composeVertexPower positive rows splits cells boxes vertex

def stagesVertexCoefficient (k width : ℕ) : ℕ := (stageVertexPower 0 k width).coefficient

set_option maxHeartbeats 6000000 in
private theorem stageVertexPower_coefficient (N k width : ℕ) :
    (stageVertexPower N k width).coefficient = stagesVertexCoefficient k width := by
  simp only [stagesVertexCoefficient, stageVertexPower, id, VertexPower.add, VertexPower.mul,
    VertexPower.pow, VertexPower.scalar, baseVertexPower, boxVertexPower, cellVertexPower,
    splitVertexPower, rowVertexPower]

set_option maxHeartbeats 1500000 in
private theorem stageVertexPower_degree (N k width : ℕ) :
    (stageVertexPower N k width).degree ≤ 32 * k + 4 * width + 6 := by
  simp (disch := omega) only [stageVertexPower, id, VertexPower.add, VertexPower.mul, VertexPower.pow,
    VertexPower.scalar, baseVertexPower, boxVertexPower, cellVertexPower, splitVertexPower,
    rowVertexPower, Nat.max_eq_left, Nat.max_eq_right, Nat.zero_mul, Nat.mul_zero,
    Nat.one_mul, Nat.mul_one, Nat.zero_add, Nat.add_zero] <;> omega

private theorem stagesBudget_factor (field N k width : ℕ) :
    stagesBudget field N k width (N + 1) 0 = field * stagesBudget 1 N k width (N + 1) 0 := by
  expandStageBudgets
  ring

/-- Ordered cells, split filtering and ordering, demand lists, keys, and
    persistent trie inserts fit the structural exponent of the rational solver. -/
theorem stagesBudget_vertex (field N k width : ℕ) :
    stagesBudget field N k width (N + 1) 0 ≤
      stagesVertexCoefficient k width * (field * (N + 2) ^ (32 * k + 4 * width + 6)) := by
  rw [stagesBudget_factor]
  have h := (stageVertexPower N k width).work
  rw [stageVertexPower_coefficient] at h
  calc
    _ ≤ field * (stagesVertexCoefficient k width * (N + 2) ^ (stageVertexPower N k width).degree) :=
      Nat.mul_le_mul_left field h
    _ ≤ field * (stagesVertexCoefficient k width * (N + 2) ^ (32 * k + 4 * width + 6)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (stageVertexPower_degree N k width)))
    _ = _ := by ring

theorem stagesBudget_prefix_vertex (field N k width m cap : ℕ) (hm : m ≤ N + 1) :
    stagesBudget field N k width m cap ≤
      stagesVertexCoefficient k width * (field * (N + 2) ^ (32 * k + 4 * width + 6)) +
        m * rowSlots N k 0 * rowsPerCell N k width * cap := by
  rw [stagesBudget_entry]
  apply Nat.add_le_add_right
  refine le_trans ?_ (stagesBudget_vertex field N k width)
  unfold stagesBudget
  gcongr

end DSPP.Sparse.Structural
