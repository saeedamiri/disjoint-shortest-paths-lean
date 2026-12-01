import DSPP.Sparse.SolverJoinProtocol
import DSPP.Sparse.SolverDirectRecords

namespace DSPP.Sparse

open scoped BigOperators

namespace EncodedFactors

variable {n k c x a : ℕ}

def directPrepared (F : EncodedFactors n k c x a) (b : ℕ) : PreparedQueries n k c x a 1 :=
  PreparedQueries.ofFactors F (Vector.ofFn fun _ => 0) b

/-- Ceiling for the prefix traversal, including scans of the retained factor
    records and the working stack. The grouping fields supply spare room in
    the bound on storage. -/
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

def scanAssignment (F : EncodedFactors n k c x a) (z : EndpointQuery.Assignment x a) : Bool × ℕ :=
  let out := DirectRecords.all (fun i => F.scanChild i z) (List.finRange c)
  (out.1, 1 + out.2)

@[simp] theorem scanAssignment_value (F : EncodedFactors n k c x a) (z : EndpointQuery.Assignment x a) :
    (F.scanAssignment z).1 = F.endpointQuery.accepts z := by
  simp [scanAssignment, EndpointQuery.accepts, endpointQuery]

theorem scanAssignment_work (F : EncodedFactors n k c x a) (z : EndpointQuery.Assignment x a) :
    (F.scanAssignment z).2 ≤ 1 + ∑ i : Fin c,
      (F.childAnswer i (F.endpointQuery.localSetting i z) (F.children.get i).ports.length).2 := by
  have hr : (List.finRange c).toFinset = Finset.univ := by ext i; simp
  refine Nat.add_le_add_left ((DirectRecords.all_work _ _).trans ?_) _
  rw [← List.sum_toFinset _ (List.nodup_finRange _), hr]
  exact Finset.sum_le_sum fun i _ => F.scanChild_work i z

/-- A frame carries the remaining alphabet, its cursor and depth, the partial
    count, and tags. Indices use `d + 1` bits and the count uses `a * x + 1`.
    Assignments are read from the active frames. The reusable local workspace
    includes the nested demand alphabet, templates materialized at one child,
    endpoint list, row key and trie cursor. -/
def directWorkingBits (F : EncodedFactors n k c x a) (b : ℕ) : ℕ :=
  let d := F.queryEnvelope 1 b
  let w := d + 1
  (F.directPrepared b).encodingBits d +
    (x + 1) * (a * w + 2 * w + (a * x + 1) + 5) + 12 * w ^ 4

def directScanEnvelope (F : EncodedFactors n k c x a) (b : ℕ) : ℕ :=
  let Q := F.directPrepared b
  let d := F.queryEnvelope 1 b
  let I := CountingMachineInput.ofNetwork 0 Q.budget 1 (Q.plan.countingJoin b F).network
  Q.retainedTapeEnvelope d (40 * (I.bits + 1)) + (d + 1) ^ 4 + 2

private theorem directWorkingBits_quarter (F : EncodedFactors n k c x a) (b : ℕ) :
    4 * F.directWorkingBits b ≤ F.directScanEnvelope b := by
  let Q := F.directPrepared b
  let d := F.queryEnvelope 1 b
  let D := d + 1
  have hFit : Q.plan.Fits F d := F.queryEnvelope_fits (Vector.ofFn fun _ => 0) b
  have hX : x + 1 ≤ D := Nat.add_le_add_right hFit.crossings 1
  have hA : a ≤ D := hFit.alphabet.trans (Nat.le_succ _)
  have hOne : 1 ≤ D := Nat.succ_pos _
  have hd : d ≤ D := Nat.le_succ _
  have hp (i : ℕ) (hi : i ≤ 4) : D ^ i ≤ D ^ 4 := Nat.pow_le_pow_right hOne hi
  have h0 : 1 ≤ D ^ 4 := hp 0 (by decide)
  have h1 : D ≤ D ^ 4 := by simpa only [pow_one] using hp 1 (by decide)
  have h2 := hp 2 (by decide)
  have h3 := hp 3 (by decide)
  have hRecord : Q.encodingBits d ≤ F.rows.bits + 32 * D ^ 4 := by
    refine (Q.encodingBits_le hFit).trans ?_
    change F.rows.bits +
      (7 * D + 2 * d * D + d * d + d * (1 + d + D * D + D * (3 * D + 2)) +
        D * (2 * D + 1) + d * ((d + d + 2) * D) + d * (d * (D * D))) ≤ _
    calc
      _ ≤ F.rows.bits +
        (7 * D + 2 * D * D + D * D + D * (1 + D + D * D + D * (3 * D + 2)) +
          D * (2 * D + 1) + D * ((D + D + 2) * D) + D * (D * (D * D))) := by gcongr
      _ ≤ _ := by nlinarith only [h1, h2, h3]
  have hStack : (x + 1) * (a * D + 2 * D + (a * x + 1) + 5) ≤ 10 * D ^ 4 := by
    have hx : x ≤ D := by omega
    calc
      _ ≤ D * (D * D + 2 * D + (D * D + 1) + 5) := by gcongr
      _ ≤ _ := by nlinarith only [h1, h2, h3]
  have hRows : 4 * F.rows.bits ≤ 27 * (F.rows.bits + 1) ^ 2 := by
    nlinarith only [Nat.zero_le F.rows.bits, Nat.zero_le (F.rows.bits * F.rows.bits)]
  have hWork : F.directWorkingBits b ≤ F.rows.bits + 54 * D ^ 4 := by
    change Q.encodingBits d + (x + 1) * (a * D + 2 * D + (a * x + 1) + 5) + 12 * D ^ 4 ≤ _
    omega
  have hRetained : 468 * D ^ 4 + 27 * (F.rows.bits + 1) ^ 2 ≤ F.directScanEnvelope b := by
    unfold directScanEnvelope PreparedQueries.retainedTapeEnvelope PreparedQueries.sequentialFootprint
      PreparedQueries.sequentialRowBits
    change 468 * D ^ 4 + 27 * (F.rows.bits + 1) ^ 2 ≤
      468 * D ^ 4 + 3 * (9 * (F.rows.bits + 1) ^ 2) + _ + _ + _ + _ + _
    omega
  exact (Nat.mul_le_mul_left 4 hWork).trans (by omega)

/-- The record scan machine works on binary fields and list constructors.
    A local visit can read two fields, compare or update them, and write a
    result. Four quadratic scans of the working record allow sequential
    indexing, bit arithmetic and copied fields. Entering a prefix frame
    initializes its alphabet cursor and subtotal; leaving it advances the
    parent cursor and adds the subtotal. These four bounded word operations
    at each entry use the linear envelope. -/
def directScan (F : EncodedFactors n k c x a) (b : ℕ) : ℕ × ℕ :=
  let out := EndpointQuery.sumPrefixes a x fun z =>
    let leaf := F.scanAssignment z
    ((if leaf.1 then 1 else 0 : ℕ), leaf.2)
  let steps := out.2 * (4 * (F.directWorkingBits b) ^ 2) +
    4 * EndpointQuery.prefixNodes a x * F.directScanEnvelope b
  (out.1, steps)

theorem directScan_value (F : EncodedFactors n k c x a) (b : ℕ) :
    (F.directScan b).1 = F.endpointQuery.directCount := by
  simp [directScan, EndpointQuery.sumPrefixes_fst, EndpointQuery.directCount, EndpointQuery.countPrefixes]

theorem directScan_work (F : EncodedFactors n k c x a) (b degree : ℕ) :
    (F.directScan b).2 ≤ F.directBitCharge b (degree + 2) := by
  let S := F.directScanEnvelope b
  let W := F.directAssignmentWork
  have hSB : 4 * (x + 1) ≤ S := by
    have hX : x ≤ F.queryEnvelope 1 b := by unfold queryEnvelope; omega
    have hD : 0 < F.queryEnvelope 1 b + 1 := Nat.succ_pos _
    have hPower : F.queryEnvelope 1 b + 1 ≤ (F.queryEnvelope 1 b + 1) ^ 4 := by
      simpa only [pow_one] using Nat.pow_le_pow_right hD (by decide : 1 ≤ 4)
    change 4 * (x + 1) ≤ 468 * (F.queryEnvelope 1 b + 1) ^ 4 + _ + _ + _ + _ + _ + _
    omega
  have hS : 1 ≤ S := by omega
  have hVisit : (EndpointQuery.sumPrefixes a x fun z => (F.scanAssignment z).2) ≤ W := by
    unfold W
    rw [EndpointQuery.sumPrefixes_eq_sum, directAssignmentWork_eq_sum]
    exact Finset.sum_le_sum fun z _ => F.scanAssignment_work z
  have hLocal : 4 * (F.directWorkingBits b) ^ 2 ≤ S ^ 2 := by
    have h := Nat.pow_le_pow_left (directWorkingBits_quarter F b) 2
    rw [Nat.mul_pow] at h
    exact (Nat.mul_le_mul_right _ (by decide : 4 ≤ 4 ^ 2)).trans h
  have hNodes : EndpointQuery.prefixNodes a x ≤ (x + 1) * (W + 1) :=
    (EndpointQuery.prefixNodes_le a x).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right F.assignments_le_directAssignmentWork _))
  have hFrames : 4 * EndpointQuery.prefixNodes a x * S ≤ (W + 1) * S ^ 2 := by
    calc
      _ ≤ 4 * ((x + 1) * (W + 1)) * S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hNodes)
      _ = (W + 1) * (4 * (x + 1) * S) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by rw [pow_two]; exact Nat.mul_le_mul_right _ hSB)
  simp only [directScan, EndpointQuery.sumPrefixes_snd]
  change _ ≤ (degree + 2) * (W + 1) * S ^ (degree + 2)
  calc
    _ ≤ W * S ^ 2 + (W + 1) * S ^ 2 := Nat.add_le_add (Nat.mul_le_mul hVisit hLocal) hFrames
    _ ≤ 2 * (W + 1) * S ^ 2 := by rw [← Nat.add_mul, Nat.two_mul]; gcongr; omega
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega))
      (Nat.pow_le_pow_right hS (by omega))

def observeBitCount (M : CountingMachine) (degree : ℕ) (level : Option ℕ) (b : ℕ)
    (base F : EncodedFactors n k c x a) : ℕ × ℕ :=
  match level with
  | none => F.directScan b
  | some j =>
    let f := groupAssignment (M.groups_pos j) base.childLoads
    let Q := PreparedQueries.ofFactors F f b
    let d := F.queryEnvelope (M.groups j) b
    ((Q.run M j d).value.toNat, Q.protocolBitSteps M j d + preparedBitCharge M j d degree Q)

theorem observeBitCount_result (M : CountingMachine) (degree : ℕ) (level : Option ℕ) (b : ℕ)
    (base F : EncodedFactors n k c x a) : (base.observeBitCount M degree level b F).1 =
      EncodedTable.patternCounter M level b base F := by
  cases level with
  | none => exact F.directScan_value b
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

/-- A pattern scan reads the eager vertex-pair alphabet, indexed masks and
    crossing templates. The syntactic check uses the same template, owner
    and child-membership scans as factor construction. Allow one pass for
    each of these two phases, with a square in the binary field width for
    copying, equality and indexed reads of the cached adjacency bits. -/
def patternGraphBitSteps (width maxCrossings groups children crossings parents : ℕ) : ℕ :=
  let word := (n + 2) ^ 2 + 2 * k + 1 + width + maxCrossings + groups + 2
  2 * graphPreparationWork n children crossings (n ^ 2) parents 1 (n * n + 1) * word ^ 2

theorem patternGraphBitSteps_le (trie : EncodedRowTrie) {width maxCrossings groups c x parents : ℕ}
    (hc : c ≤ 2 * k + 1) (hx : x ≤ maxCrossings) (hd : parents ≤ width) :
    patternGraphBitSteps (n := n) (k := k) width maxCrossings groups c x parents ≤
      bitPatternSetup (n := n) (k := k) width maxCrossings groups trie := by
  let bound := (n + 2) ^ 2 + 2 * k + 1 + width + maxCrossings + groups + 1
  have hGraph : graphPreparationWork n c x (n ^ 2) parents 1 (n * n + 1) ≤
      1000 * (bound + 1) ^ 7 := by
    apply graphPreparationWork_le_power <;> unfold bound
    · nlinarith
    · omega
    · omega
    · exact (Nat.pow_le_pow_left (by omega : n ≤ n + 2) 2).trans (by omega)
    · omega
    · omega
    · exact (show n * n + 1 ≤ (n + 2) ^ 2 by nlinarith).trans (by omega)
  unfold patternGraphBitSteps bitPatternSetup
  change 2 * graphPreparationWork n c x (n ^ 2) parents 1 (n * n + 1) * (bound + 1) ^ 2 ≤
    2000 * (bound + 1) ^ 9 + 3 * (trie.bits + 1) ^ 2
  calc
    _ ≤ 2 * (1000 * (bound + 1) ^ 7) * (bound + 1) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hGraph)
    _ = (2 * 1000) * ((bound + 1) ^ 7 * (bound + 1) ^ 2) := by ac_rfl
    _ = 2000 * (bound + 1) ^ 9 := by rw [← pow_add]
    _ ≤ _ := Nat.le_add_right _ _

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
