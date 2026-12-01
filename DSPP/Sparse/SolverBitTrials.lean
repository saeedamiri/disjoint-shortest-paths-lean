import DSPP.Sparse.SolverTapeBounds
import DSPP.Sparse.SolverDirectEnumeration

namespace DSPP.Sparse

namespace EncodedFactors

variable {n k c x a : ℕ}

def directPrepared (F : EncodedFactors n k c x a) (b : ℕ) : PreparedQueries n k c x a 1 :=
  PreparedQueries.ofFactors F (Vector.ofFn fun _ => 0) b

/-- Visit the explicit assignment product with a sequential scan allowance for
    all data retained by a direct query. No grouped counting call is made. -/
def directBitCharge (F : EncodedFactors n k c x a) (b degree : ℕ) : ℕ :=
  let Q := F.directPrepared b
  let d := F.queryEnvelope 1 b
  let I := CountingMachineInput.ofNetwork 0 Q.budget 1 (Q.plan.countingJoin b F).network
  finiteTapeCharge degree F.directAssignmentWork
    (Q.retainedTapeEnvelope d (40 * (I.bits + 1))) ((d + 1) ^ 4)

def directRetainedCoefficient (A rows : ℕ) : ℕ :=
  PreparedQueries.retainedCoefficient 0 1 A rows + A ^ 4

theorem directAccumulator_le (F : EncodedFactors n k c x a) (b : ℕ) :
    F.endpointQuery.directCount.size ≤ (F.queryEnvelope 1 b + 1) ^ 4 := by
  let d := F.queryEnvelope 1 b
  have ha : a ≤ d := by unfold d queryEnvelope; omega
  have hx : x ≤ d := by unfold d queryEnvelope; omega
  calc
    _ ≤ a * x + 1 := F.endpointQuery.directCount_size_le
    _ ≤ d * d + 1 := Nat.add_le_add_right (Nat.mul_le_mul ha hx) _
    _ ≤ (d + 1) ^ 2 := by nlinarith
    _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos d) (by decide)

def observeBitCount (M : CountingMachine) (degree : ℕ) (level : Option ℕ) (b : ℕ)
    (base F : EncodedFactors n k c x a) : ℕ × ℕ :=
  match level with
  | none => (F.endpointQuery.directCount, F.directBitCharge b (degree + 2))
  | some j =>
    let f := groupAssignment (M.groups_pos j) base.childLoads
    let Q := PreparedQueries.ofFactors F f b
    let d := F.queryEnvelope (M.groups j) b
    ((Q.run M j d).value.toNat, preparedBitCharge M j d degree Q)

theorem observeBitCount_result (M : CountingMachine) (degree : ℕ) (level : Option ℕ) (b : ℕ)
    (base F : EncodedFactors n k c x a) : (base.observeBitCount M degree level b F).1 =
      EncodedTable.patternCounter M level b base F := by
  cases level with
  | none => exact F.endpointQuery.directCount_exact
  | some _ => rfl

theorem directBitCharge_le {b N A rows r nativeCoefficient nativeExponent degree : ℕ}
    (F : EncodedFactors n k c x a) (hDim : F.queryEnvelope 1 b + 1 ≤ A * (N + 2) ^ 2)
    (hRows : F.rows.bits + 1 ≤ rows * (N + 2) ^ r)
    (hOps : F.directAssignmentWork ≤ nativeCoefficient * (N + 2) ^ nativeExponent) :
    F.directBitCharge b degree ≤ (degree * (nativeCoefficient + 1) *
      directRetainedCoefficient A rows ^ degree) *
        (N + 2) ^ (nativeExponent + degree * max 8 (2 * r)) := by
  let Q := F.directPrepared b
  let I := CountingMachineInput.ofNetwork 0 Q.budget 1 (Q.plan.countingJoin b F).network
  let d := F.queryEnvelope 1 b
  let X := N + 2
  have hFit : Q.plan.Fits F d := F.queryEnvelope_fits (Vector.ofFn fun _ => 0) b
  have hb : Q.width ≤ d := by
    change b ≤ F.queryEnvelope 1 b
    unfold queryEnvelope
    omega
  have hQ : Q.factors.rows.bits + 1 ≤ rows * X ^ r := hRows
  have hBit := Q.retainedTapeEnvelope_le 0 hFit hb hDim hQ
  have hScratch : (d + 1) ^ 4 ≤ A ^ 4 * X ^ max 8 (2 * r) := by
    refine (Nat.pow_le_pow_left hDim 4).trans ?_
    rw [Nat.mul_pow, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hCombined : Q.retainedTapeEnvelope d (40 * (I.bits + 1)) + (d + 1) ^ 4 + 2 ≤
      directRetainedCoefficient A rows * X ^ max 8 (2 * r) := by
    unfold directRetainedCoefficient
    rw [Nat.add_mul, Nat.add_right_comm]
    exact Nat.add_le_add hBit hScratch
  have hOne : 1 ≤ X ^ nativeExponent := Nat.one_le_pow _ _ (by unfold X; omega)
  have hNative : F.directAssignmentWork + 1 ≤ (nativeCoefficient + 1) * X ^ nativeExponent := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hOps hOne
  unfold directBitCharge finiteTapeCharge
  change degree * (F.directAssignmentWork + 1) *
    (Q.retainedTapeEnvelope d (40 * (I.bits + 1)) + (d + 1) ^ 4 + 2) ^ degree ≤ _
  calc
    _ ≤ degree * ((nativeCoefficient + 1) * X ^ nativeExponent) *
        (directRetainedCoefficient A rows * X ^ max 8 (2 * r)) ^ degree :=
      Nat.mul_le_mul (Nat.mul_le_mul_left degree hNative) (Nat.pow_le_pow_left hCombined _)
    _ = _ := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm (max 8 (2 * r)) degree, pow_add]
      simp only [Nat.mul_assoc]
      rw [Nat.mul_left_comm (X ^ nativeExponent) (directRetainedCoefficient A rows ^ degree)]

end EncodedFactors

namespace EncodedTable

open Instance Logarithmic CrossingPattern

variable {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} {G : Instance V k}

/-- Sizes used in a pattern trial are the binary indices and the explicitly
    enumerated piece records. Charge the row export even when a cached record
    could be reused by the next conditioned call. -/
def bitPatternSetup (width maxCrossings groups : ℕ) (trie : EncodedRowTrie) : ℕ :=
  let recordBound := (n + 2) ^ 2 + 2 * k + 1 + width + maxCrossings + groups + 1
  2000 * (recordBound + 1) ^ 9 + 3 * (trie.bits + 1) ^ 2

/-- Price a visited pattern, with its graph setup and the actual grouped or
    direct computation. A failed syntactic check cannot issue a query. -/
def bitTrial (M : CountingMachine) (degree : ℕ) (level : Option ℕ) (input : TableInput G)
    (index : V ≃ Fin n) (width sparseLimit : ℕ) (trie : EncodedRowTrie) (_ : Finset V)
    (ds : List (Demand V k)) (children : Finset (Finset V)) (p : CrossingPattern V k) : ℕ :=
  let selected := joinLevel level children.card
  let groups := (selected.map M.groups).getD 1
  let cs := listedChildren input children
  bitPatternSetup (n := n) (k := k) width (max (2 * width) sparseLimit) groups trie +
    if p.check ds cs width then
      let E := encode input index trie p ds cs
      (E.observeBitCount M degree selected (arcIdentifierBits input) E).2
    else 0

/-- Include the graph and endpoint construction and the positive row export in
    the same per-pattern allowance. The record dimensions dominate the scans
    used to construct the endpoints, child lists and membership tests. -/
theorem graphWork_le_setup (trie : EncodedRowTrie) {width maxCrossings groups c x parents exportWork : ℕ}
    (hc : c ≤ 2 * k + 1) (hx : x ≤ maxCrossings) (hd : parents ≤ width)
    (hExport : exportWork ≤ 3 * (trie.bits + 1) ^ 2) :
    graphPreparationWork n c x (n ^ 2) parents 1 (n * n + 1) + groups * c +
        PreparedQueries.planWork c x groups x +
        exportWork ≤
      bitPatternSetup (n := n) (k := k) width maxCrossings groups trie := by
  let bound := (n + 2) ^ 2 + 2 * k + 1 + width + maxCrossings + groups + 1
  have hv : n * n + 1 ≤ (n + 2) ^ 2 := by nlinarith
  have hGraph : graphPreparationWork n c x (n ^ 2) parents 1 (n * n + 1) ≤
      1000 * (bound + 1) ^ 7 := by
    apply graphPreparationWork_le_power <;> unfold bound
    · nlinarith
    · omega
    · omega
    · rw [pow_two]; omega
    · omega
    · omega
    · omega
  have hPlan : groups * c + PreparedQueries.planWork c x groups x ≤ 1000 * (bound + 1) ^ 7 := by
    let D := bound + 1
    have hD : 0 < D := Nat.succ_pos bound
    have hg : groups ≤ D := by unfold D bound; omega
    have hc' : c ≤ D := by unfold D bound; omega
    have hx' : x ≤ D := by unfold D bound; omega
    have hp (i : ℕ) (hi : i ≤ 7) : D ^ i ≤ D ^ 7 := Nat.pow_le_pow_right hD hi
    have h₀ : 1 ≤ D ^ 7 := Nat.one_le_pow _ _ hD
    have h₁ : D ≤ D ^ 7 := by simpa only [pow_one] using hp 1 (by decide)
    have h₂ := hp 2 (by decide)
    have h₃ := hp 3 (by decide)
    have h₄ := hp 4 (by decide)
    calc
      _ ≤ D * D + PreparedQueries.planWork D D D D := by
        unfold PreparedQueries.planWork
        gcongr
      _ ≤ _ := by
        change D * D + PreparedQueries.planWork D D D D ≤ 1000 * D ^ 7
        unfold PreparedQueries.planWork
        nlinarith only [h₀, h₁, h₂, h₃, h₄]
  change _ ≤ 2000 * (bound + 1) ^ 9 + _
  apply Nat.add_le_add _ hExport
  have hTotal := Nat.add_le_add hGraph hPlan
  rw [← Nat.add_assoc] at hTotal
  exact hTotal.trans (by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos bound) (by decide)))

def setupCoefficient (k width limit groups rows : ℕ) : ℕ :=
  2000 * (2 * k + width + limit + groups + 4) ^ 9 + 3 * rows ^ 2

set_option maxHeartbeats 180000 in
theorem bitPatternSetup_le {width limit groups G rows r : ℕ} (trie : EncodedRowTrie)
    (hGroup : groups ≤ G) (hRows : trie.bits + 1 ≤ rows * (n + 2) ^ r) :
    bitPatternSetup (n := n) (k := k) width limit groups trie ≤
      setupCoefficient k width limit G rows * (n + 2) ^ max 18 (2 * r) := by
  let X := n + 2
  let q := 2 * k + width + limit + G + 4
  let e := max 18 (2 * r)
  have hX : 0 < X := by unfold X; omega
  have hX2 : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ hX
  have hEnvelope : X ^ 2 + 2 * k + 1 + width + limit + groups + 1 + 1 ≤ q * X ^ 2 := by
    have h : q - 1 ≤ (q - 1) * X ^ 2 := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (q - 1) hX2
    have hCoef : 2 * k + 1 + width + limit + groups + 1 + 1 ≤ q - 1 := by unfold q; omega
    calc
      _ ≤ X ^ 2 + (q - 1) := by omega
      _ ≤ X ^ 2 + (q - 1) * X ^ 2 := Nat.add_le_add_left h _
      _ = (1 + (q - 1)) * X ^ 2 := by rw [Nat.add_mul, Nat.one_mul]
      _ = q * X ^ 2 := congrArg (· * X ^ 2) (by unfold q; omega)
  have hFirst : X ^ 18 ≤ X ^ e := Nat.pow_le_pow_right hX (le_max_left _ _)
  have hSecond : X ^ (2 * r) ≤ X ^ e := Nat.pow_le_pow_right hX (le_max_right _ _)
  change 2000 * (X ^ 2 + 2 * k + 1 + width + limit + groups + 1 + 1) ^ 9 + 3 * (trie.bits + 1) ^ 2 ≤
    (2000 * q ^ 9 + 3 * rows ^ 2) * X ^ e
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · calc
      _ ≤ 2000 * (q * X ^ 2) ^ 9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hEnvelope _)
      _ = 2000 * q ^ 9 * X ^ 18 := by rw [Nat.mul_pow, ← pow_mul, ← Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ hFirst
  · calc
      _ ≤ 3 * (rows * X ^ r) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hRows _)
      _ = 3 * rows ^ 2 * X ^ (2 * r) := by rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm r 2, ← Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ hSecond

end EncodedTable
end DSPP.Sparse
