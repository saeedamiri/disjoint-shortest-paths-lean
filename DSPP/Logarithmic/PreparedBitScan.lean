import DSPP.Logarithmic.WeightTrace
import DSPP.Logarithmic.RelaxationTrace
import DSPP.Logarithmic.IndexedSolver

namespace DSPP.Logarithmic.Preprocess

open DirectedInput

/-! A trace's second component is a mathematical accounting, with no runtime
maintained copy of the cost. The bit machine charges arithmetic by
`ArithmeticStep.bitWork`. A bounded field operation (read, write, copy, or
tag inspection) pays for a padded address and its padded field. Arrays have
addressed reads and writes in this model, and a list visit reads a node's tag
and fields. Vectors nested by row are addressed by separate reads. -/

abbrev PreparedBitRun (α : Type*) := α × Nat

def preparedArithmeticWork (ops : List ArithmeticStep) : Nat :=
  (ops.map ArithmeticStep.bitWork).sum

def preparedRunFold {α β : Type*} (visit : β → α → PreparedBitRun β) :
    List α → β → PreparedBitRun β
  | [], b => (b, 0)
  | a :: as, b =>
    let step := visit b a
    let rest := preparedRunFold visit as step.1
    (rest.1, step.2 + rest.2)

theorem preparedRunFold_result {α β : Type*} (visit : β → α → PreparedBitRun β)
    (as : List α) (b : β) :
    (preparedRunFold visit as b).1 = as.foldl (fun c a => (visit c a).1) b := by
  induction as generalizing b with
  | nil => rfl
  | cons a as ih => simp only [preparedRunFold, List.foldl_cons, ih]

theorem preparedRunFold_work {α β : Type*} (visit : β → α → PreparedBitRun β)
    (as : List α) (b : β) (cap : Nat) (h : ∀ c a, (visit c a).2 ≤ cap) :
    (preparedRunFold visit as b).2 ≤ as.length * cap := by
  induction as generalizing b with
  | nil => simp [preparedRunFold]
  | cons a as ih =>
    simpa only [preparedRunFold, List.length_cons, Nat.succ_mul, Nat.add_comm] using
      Nat.add_le_add (h b a) (ih (visit b a).1)

def preparedRunVector {α : Type*} {n : Nat} (visit : Fin n → PreparedBitRun α) :
    PreparedBitRun (Vector α n) :=
  let runs := Vector.ofFn visit
  (runs.map Prod.fst, ∑ i : Fin n, (runs.get i).2)

@[simp] theorem preparedRunVector_result {α : Type*} {n : Nat}
    (visit : Fin n → PreparedBitRun α) :
    (preparedRunVector visit).1 = Vector.ofFn (fun i => (visit i).1) := by
  ext i
  simp [preparedRunVector]

theorem preparedRunVector_work {α : Type*} {n : Nat} (visit : Fin n → PreparedBitRun α)
    (cap : Nat) (h : ∀ i, (visit i).2 ≤ cap) :
    (preparedRunVector visit).2 ≤ n * cap := by
  unfold preparedRunVector
  simp only [Vector.get_ofFn]
  calc
    _ ≤ ∑ _ : Fin n, cap := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp

/-- All natural fields and all unsigned addresses in this stage can use the
same encoding as integers with a leading sign bit. The loose bound by the
value is convenient for dimensions and dense-array offsets. -/
theorem preparedSize_le (a : Nat) : a.size ≤ a := by
  apply Nat.size_le.mpr
  induction a with
  | zero => decide
  | succ a ih =>
    have hp : 0 < 2 ^ a := by positivity
    rw [pow_succ]
    omega

theorem preparedCompare_le (a b bound : Nat) (ha : a ≤ bound) (hb : b ≤ bound) :
    (ArithmeticStep.compare a b).bitWork ≤ bound.size + 1 := by
  have ha' := Nat.size_le_size ha
  have hb' := Nat.size_le_size hb
  simp only [ArithmeticStep.bitWork, ArithmeticStep.width, ArithmeticStep.wordSize,
    Int.natAbs_natCast, sup_le_iff]
  omega

namespace IndexedBinaryInput

variable {N m k : Nat} (I : IndexedBinaryInput N m k)

abbrev preparedDimension (N k : Nat) : Nat := N + (pairCount k + pairCount k)

abbrev preparedLabelTable (N m k : Nat) :=
  ArcScan.Table (Arc (Fin m) k) (preparedDimension N k)

/-- A preparation-local bound that is linear in the explicit input length.
Table-stage dimensions and addresses have a separate bound. -/
def preparedSizeBound : Nat := 32 * I.explicitInputBits

theorem preparationDimensions_le :
    let x := I.preparedSizeBound
    1 ≤ x ∧ N + 1 ≤ x ∧ m ≤ x ∧ k + 2 ≤ x ∧ pairCount k + 2 ≤ x ∧
      preparedDimension N k + 1 ≤ x := by
  have h := pairCount_le k
  unfold preparedSizeBound explicitInputBits preparedDimension
  omega

private theorem size_mul_le (a b : Nat) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self a) (Nat.lt_size_self b).le (by positivity)

theorem preparedPrecision_le :
    coordinateBits I.weights (preparedDimension N k) k + 2 ≤ I.preparedSizeBound := by
  have hsize := size_mul_le (pairCount k) (2 * (preparedDimension N k - 1))
  have hpair := preparedSize_le (pairCount k)
  have hn := preparedSize_le (2 * (preparedDimension N k - 1))
  have h := pairCount_le k
  unfold coordinateBits preparedSizeBound explicitInputBits
  unfold preparedDimension at *
  omega

/-- Each primitive field operation includes one address and one payload. The
padding also covers bounded index increments, tag tests, and copies of the
constant number of fields in an indexed vertex, label, list node, or row handle. -/
def preparedAccess : Nat := 32 * I.preparedSizeBound ^ 2

private theorem size_pow_le (a e : Nat) : (a ^ e).size ≤ e * a.size + 1 := by
  induction e with
  | zero =>
    simpa only [pow_zero, Nat.zero_mul, Nat.zero_add] using (show (1 : Nat).size ≤ 1 by decide)
  | succ e ih =>
    rw [pow_succ]
    have h := (size_mul_le (a ^ e) a).trans (Nat.add_le_add_right ih a.size)
    rw [show (e + 1) * a.size + 1 = e * a.size + 1 + a.size by ring]
    exact h

/-- A preparation field has room for a padded address, a tagged payload
and dispatch. The address bound allows a distinct address for every
allocation charged by the full graph-interface preparation. -/
theorem preparedAccess_fits (address payloadBits : Nat)
    (hAddress : address ≤ 33000 * I.preparedSizeBound ^ 8)
    (hPayload : payloadBits ≤ 2 * I.preparedSizeBound ^ 2) :
    address.size + payloadBits + 4 ≤ I.preparedAccess := by
  let x := I.preparedSizeBound
  have hx : 2 ≤ x := by unfold x preparedSizeBound explicitInputBits; omega
  have h2 : x ≤ x ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hProd := (Nat.size_le_size hAddress).trans (size_mul_le 33000 (x ^ 8))
  have hPow := size_pow_le x 8
  have hSize := preparedSize_le x
  have h33000 : (33000 : Nat).size = 16 := by decide
  change payloadBits ≤ 2 * x ^ 2 at hPayload
  change address.size + payloadBits + 4 ≤ 32 * x ^ 2
  omega

theorem preparedInputBits_le : I.explicitInputBits ≤ I.preparedSizeBound := by
  unfold preparedSizeBound
  omega

theorem preparedWeightBits_le :
    I.weights.numeratorBits + I.weights.denominatorBits + 1 ≤ I.preparedSizeBound := by
  apply le_trans _ I.preparedInputBits_le
  unfold explicitInputBits
  omega

/-- The additions and tests when constructing the two normalized endpoint
indices are covered by the fixed field charge. A base label loads two vector
entries. The entrance and exit labels load one terminal and offset the other
endpoint. A dummy label offsets its pair and then its two endpoints. -/
def preparedArcAddress (e : Arc (Fin m) k) :
    PreparedBitRun (Fin (preparedDimension N k * preparedDimension N k)) :=
  let ends := augmentedEnds I.tails.get I.heads.get I.sources.get I.targets.get e
  let index := normalizedIndex N k
  let u := index ends.1
  let v := index ends.2
  let address := arcIndexArithmetic u v
  let fields := match e with
    | .inl _ => 6
    | .inr (.inl _) => 8
    | .inr (.inr (.inl _)) => 9
    | .inr (.inr (.inr _)) => 10
  (⟨address.1, by rw [arcIndexArithmetic_result]; exact (finProdFinEquiv (u, v)).isLt⟩,
    preparedArithmeticWork address.2 + fields * I.preparedAccess)

theorem preparedArcAddress_result (e : Arc (Fin m) k) :
    (I.preparedArcAddress e).1 =
      ArcScan.key
        (fun a => normalizedIndex N k (augmentedEnds I.tails.get I.heads.get I.sources.get I.targets.get a).1)
        (fun a => normalizedIndex N k (augmentedEnds I.tails.get I.heads.get I.sources.get I.targets.get a).2) e := by
  apply Fin.ext
  exact arcIndexArithmetic_result _ _

theorem preparedArcAddress_work (e : Arc (Fin m) k) :
    (I.preparedArcAddress e).2 ≤
      2 * ((preparedDimension N k * preparedDimension N k).size + 1) ^ 2 +
        10 * I.preparedAccess := by
  have h := arcIndexArithmetic_bitWork
    (normalizedIndex N k (augmentedEnds I.tails.get I.heads.get I.sources.get I.targets.get e).1)
    (normalizedIndex N k (augmentedEnds I.tails.get I.heads.get I.sources.get I.targets.get e).2)
  rcases e with e | (i | i | i) <;>
    simp only [preparedArcAddress, preparedArithmeticWork, preparedDimension] <;> omega

/-- Run one insertion of the dense label scan. The second scaling and the
weight comparison occur only for a collision. As in the scan, a tie keeps
the label already installed. Recompute the address on the write branch
to cover both key calls. Charge a complete read and copy of the label
buffer when writing so the bound also applies to a shared array. -/
def preparedScanStep (denom : Nat) (table : preparedLabelTable N m k) (e : Arc (Fin m) k) :
    PreparedBitRun (preparedLabelTable N m k) :=
  let q := I.preparedArcAddress e
  let front := q.2 + 5 * I.preparedAccess
  let write := q.2 + 2 * I.preparedAccess +
    4 * (preparedDimension N k * preparedDimension N k) * I.preparedAccess
  match ArcScan.get table q.1 with
  | none => (ArcScan.set table q.1 e, front + write)
  | some d =>
    let ew := scaleArithmetic I.weights denom e
    let dw := scaleArithmetic I.weights denom d
    let cw := preparedArithmeticWork ew.2 + preparedArithmeticWork dw.2 +
      (ArithmeticStep.compare ew.1 dw.1).bitWork + 6 * I.preparedAccess
    if ew.1 < dw.1 then (ArcScan.set table q.1 e, front + cw + write)
    else (table, front + cw)

theorem preparedScanStep_result (denom : Nat) (table : preparedLabelTable N m k)
    (e : Arc (Fin m) k) :
    (I.preparedScanStep denom table e).1 =
      ArcScan.insert
        (ArcScan.key
          (fun a => normalizedIndex N k (augmentedEnds I.tails.get I.heads.get I.sources.get I.targets.get a).1)
          (fun a => normalizedIndex N k (augmentedEnds I.tails.get I.heads.get I.sources.get I.targets.get a).2))
        (augmentedNatWeight I.weights denom) table e := by
  unfold preparedScanStep ArcScan.insert
  simp only [preparedArcAddress_result, scaleArithmetic_result]
  split <;> simp_all
  split <;> rfl

theorem preparedScaleSize (e : Arc (Fin m) k) :
    (augmentedNatWeight I.weights I.weights.denominatorProduct e).size ≤
      I.weights.numeratorBits + I.weights.denominatorBits + 1 := by
  cases e with
  | inl e =>
    exact (I.weights.scaledWeight_size_le e).trans (by omega)
  | inr e => simp [augmentedNatWeight]

theorem preparedScanStep_work (table : preparedLabelTable N m k) (e : Arc (Fin m) k) :
    (I.preparedScanStep I.weights.denominatorProduct table e).2 ≤
      4 * ((preparedDimension N k * preparedDimension N k).size + 1) ^ 2 +
        4 * (I.weights.numeratorBits + I.weights.denominatorBits + 2) ^ 2 +
        (I.weights.numeratorBits + I.weights.denominatorBits + 2) + 33 * I.preparedAccess +
        4 * (preparedDimension N k * preparedDimension N k) * I.preparedAccess := by
  have hq := I.preparedArcAddress_work e
  have he := scaleArithmetic_bitWork I.weights e
  unfold preparedScanStep
  dsimp only
  split
  · omega
  · rename_i d hd
    have hs := scaleArithmetic_bitWork I.weights d
    have hc : (ArithmeticStep.compare (scaleArithmetic I.weights I.weights.denominatorProduct e).1
      (scaleArithmetic I.weights I.weights.denominatorProduct d).1).bitWork ≤
      I.weights.numeratorBits + I.weights.denominatorBits + 2 := by
      rw [scaleArithmetic_result, scaleArithmetic_result]
      have h₁ := I.preparedScaleSize e
      have h₂ := I.preparedScaleSize d
      simp only [ArithmeticStep.bitWork, ArithmeticStep.width, ArithmeticStep.wordSize,
        Int.natAbs_natCast, max_le_iff]
      omega
    dsimp only [preparedArithmeticWork]
    split <;> omega

/-- An empty indexed label array is filled once, then consumed by the
left-to-right insertion replay. Charge the supplemental ranges, injections and
spine copies by field operations before scanning their concatenation. -/
def preparedScanAt (denom : Nat) (base : List (Fin m)) : PreparedBitRun (preparedLabelTable N m k) :=
  let arcs := augmentedArcList (k := k) base
  let run := preparedRunFold (I.preparedScanStep denom) arcs ArcScan.empty
  (run.1, run.2 + (8 * arcs.length + preparedDimension N k * preparedDimension N k + 12) *
    I.preparedAccess)

def preparedScan (denom : Nat) : PreparedBitRun (preparedLabelTable N m k) :=
  I.preparedScanAt denom (List.finRange m)

theorem preparedScan_result (denom : Nat) :
    (I.preparedScan denom).1 =
      ArcScan.scan
        (ArcScan.key
          (fun a => normalizedIndex N k (augmentedEnds I.tails.get I.heads.get I.sources.get I.targets.get a).1)
          (fun a => normalizedIndex N k (augmentedEnds I.tails.get I.heads.get I.sources.get I.targets.get a).2))
        (augmentedNatWeight I.weights denom) (augmentedArcList (List.finRange m)) := by
  simp only [preparedScan, preparedScanAt, ArcScan.scan, preparedRunFold_result, preparedScanStep_result]

def preparedDenominator : PreparedBitRun Nat :=
  let run := denominatorArithmetic I.weights
  (run.1, preparedArithmeticWork run.2 + (4 * m + 2) * I.preparedAccess)

theorem preparedDenominator_result : I.preparedDenominator.1 = I.weights.denominatorProduct :=
  denominatorArithmetic_result I.weights

end IndexedBinaryInput
end DSPP.Logarithmic.Preprocess
