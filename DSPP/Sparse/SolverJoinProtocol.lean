import DSPP.Sparse.SolverTapeBounds
import DSPP.Sparse.CountingAdapterInput
import DSPP.Sparse.CountingProviderBounds

namespace DSPP.Sparse.PreparedQueries

open Groundwork Groundwork.TM CountingProvider CountingAdapter

variable {n k c x a : ℕ} (M : CountingMachine) (j : ℕ)
  (Q : PreparedQueries n k c x a (M.groups j))

def networkInput : CountingMachineInput :=
  .ofNetwork j Q.budget 1 (Q.plan.countingJoin Q.width Q.factors).network

def preparedInput : CountingProvider.Record × ExplicitCost.GroupingInput :=
  (CountingProvider.encode Q, groupingInputOn (M.level j) (Q.networkInput M j))

/-- Write the input tree with a stack of unvisited right branches and closing
    brackets. The continuation here is the word already following the tree.
    Each visited constructor emits at most two symbols, with no subtree copy. -/
def putTree : V → List Sym → List Sym
  | .nil, rest => .L :: .R :: rest
  | .bit b, rest => .bit b :: rest
  | .cons left right, rest => .L :: putTree left (putTree right (.R :: rest))

theorem putTree_eq (tree : V) (rest : List Sym) : putTree tree rest = TM.code tree ++ rest := by
  induction tree generalizing rest with
  | nil => rfl
  | bit b => rfl
  | cons left right hl hr => simp [putTree, TM.code, hl, hr, List.append_assoc]

def writeRequest : List Sym := putTree (Enc.toV (Q.preparedInput M j)) []

theorem writeRequest_eq : Q.writeRequest M j = wd (Q.preparedInput M j) := by
  exact (putTree_eq (Enc.toV (Q.preparedInput M j)) []).trans (List.append_nil _)

theorem writeRequest_length : (Q.writeRequest M j).length = len (Q.preparedInput M j) := by
  exact congrArg List.length (Q.writeRequest_eq M j)

/-- Read the little-endian magnitude in the machine's signed output field.
    The returned tail begins immediately after the magnitude's end marker. -/
private def readMagnitude : List Sym → Option (ℕ × List Sym) × ℕ
  | .L :: .R :: rest => (some (0, rest), 2)
  | .L :: .bit b :: xs =>
    let tail := readMagnitude xs
    match tail.1 with
    | some (n, .R :: rest) => (some (Nat.bit b n, rest), tail.2 + n.size + 4)
    | _ => (none, tail.2 + 3)
  | _ => (none, 3)

private theorem foldedMagnitude_size (bits : List Bool) :
    (bits.foldr Nat.bit 0).size ≤ bits.length := by
  apply Nat.size_le.mpr
  induction bits with
  | nil => decide
  | cons b bits ih =>
    rw [List.foldr_cons, List.length_cons, Nat.bit_val, pow_succ]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem readMagnitude_bits (bits : List Bool) (rest : List Sym) :
    (readMagnitude (wd bits ++ rest)).1 = some (bits.foldr Nat.bit 0, rest) ∧
      (readMagnitude (wd bits ++ rest)).2 ≤ 2 * (bits.length + 1) ^ 2 := by
  induction bits generalizing rest with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons b bits ih =>
    obtain ⟨hValue, hWork⟩ := ih (.R :: rest)
    have hSize := foldedMagnitude_size bits
    have shape : wd (b :: bits) ++ rest = .L :: .bit b :: (wd bits ++ .R :: rest) := by
      rw [wd_cons, wd_bool]
      simp [List.append_assoc]
    rw [shape]
    simp only [readMagnitude, hValue, List.length_cons, List.foldr_cons]
    exact ⟨True.intro, by nlinarith⟩

private theorem magnitude_bits (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih => rw [Nat.bits_append_bit n b h, List.foldr_cons, ih]

/-- Consume the option tag, the two fields of the signed integer, and the
    closing brackets. Callers need the same nonnegative count as the native
    driver, including its convention for negative values. -/
def readCountTrace : List Sym → Option ℕ × ℕ
  | .L :: .L :: .bit neg :: rest =>
    let out := readMagnitude rest
    (match out.1 with
      | some (n, [.R, .L, .R, .R]) => some (if neg then 0 else n)
      | _ => none, out.2 + 8)
  | _ => (none, 3)

def readCount (word : List Sym) : Option ℕ := (readCountTrace word).1

private theorem countWordShape (z : ℤ) :
    wd (some z) = .L :: .L :: .bit (decide (z < 0)) :: (wd z.natAbs.bits ++ [.R, .L, .R, .R]) := by
  have hNat : wd z.natAbs = wd z.natAbs.bits := rfl
  rw [wd_some, wd_int, wd_pair, wd_bool, hNat]
  simp [List.append_assoc]

@[simp] theorem readCount_word (z : ℤ) : readCount (wd (some z)) = some z.toNat := by
  rw [countWordShape]
  simp only [readCount, readCountTrace, (readMagnitude_bits _ _).1, magnitude_bits]
  cases z <;> simp

theorem readCount_work (z : ℤ) : (readCountTrace (wd (some z))).2 ≤ 8 * (len (some z) + 1) ^ 2 := by
  have hBits : z.natAbs.bits.length + 1 ≤ len (some z) := by
    rw [len_some, len_int, ← Nat.size_eq_bits_len]
    omega
  have h := (readMagnitude_bits z.natAbs.bits [.R, .L, .R, .R]).2
  rw [countWordShape]
  change (readMagnitude (wd z.natAbs.bits ++ [.R, .L, .R, .R])).2 + 8 ≤ _
  have hPower := Nat.pow_le_pow_left hBits 2
  have hSq : (len (some z)) ^ 2 ≤ (len (some z) + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) _
  have hOne : 1 ≤ (len (some z)) ^ 2 := by rw [len_some]; exact Nat.one_le_pow _ _ (by omega)
  nlinarith only [h, hPower, hSq, hOne]

/-- Count the setup scans on the records used by the grouped call. The
    right-to-left scheduler tests each group for each child, with at most
    `c` recorded load updates per load read. Plan scans follow its member,
    scope and shared-slot filters. The extra dimension term pays for reading
    the child port lengths, scope lengths and separator lengths and finding
    the budget by a maximum. The unary payload counts allocation and the copies made when clearing
    the diagonal. Provider field extraction reads the finite metadata and
    exports the positive keys by the trie traversal. -/
def preparationScans (d : ℕ) : ℕ :=
  (groupAssignmentScans (M.groups_pos j) Q.factors.childLoads).2 +
    planWork c x (M.groups j) x + 8 * (d + 1) ^ 4 +
    3 * (Q.networkInput M j).bits + size (withoutRows (CountingProvider.encode Q)) +
    positiveKeysPreparation Q.factors.rows

def callEnvelope (d : ℕ) : ℕ :=
  Q.sequentialFootprint d + 40 * ((Q.networkInput M j).bits + 1) +
    6 * (M.groups j + Q.budget) + 48 + (Q.run M j d).stateSize + 2

private theorem preparationScans_quarter {d : ℕ} (h : Q.plan.Fits Q.factors d) (hb : Q.width ≤ d) :
    4 * Q.preparationScans M j d ≤ Q.callEnvelope M j d := by
  let D := d + 1
  have hc : c + 1 ≤ D := Nat.add_le_add_right h.children 1
  have hg : M.groups j + 1 ≤ D := Nat.add_le_add_right h.groups 1
  have hx : x + 1 ≤ D := Nat.add_le_add_right h.crossings 1
  have hX : 0 < D := Nat.succ_pos _
  have hp (i : ℕ) (hi : i ≤ 4) : D ^ i ≤ D ^ 4 := Nat.pow_le_pow_right hX hi
  have h0 : 1 ≤ D ^ 4 := hp 0 (by decide)
  have h2 := hp 2 (by decide)
  have h3 := hp 3 (by decide)
  have hSchedule : (groupAssignmentScans (M.groups_pos j) Q.factors.childLoads).2 ≤ 12 * D ^ 4 := by
    calc
      _ ≤ (c + 1) * (M.groups j + 1) * (4 * c + 12) := groupAssignmentScans_work _ _
      _ ≤ D * D * (12 * D) := Nat.mul_le_mul (Nat.mul_le_mul hc hg) (by omega)
      _ = 12 * D ^ 3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h3
  have hPlan : planWork c x (M.groups j) x ≤ 14 * D ^ 4 := by
    have hPorts : x + 4 ≤ 4 * D := by omega
    have hShared : 2 * x + 5 ≤ 5 * D := by omega
    unfold planWork
    calc
      _ ≤ 1 + D * D * 4 + D * D * D * (4 * D) + D ^ 2 * D * (5 * D) := by gcongr
      _ ≤ _ := by nlinarith only [h0, h2]
  have hFields : size (withoutRows (CountingProvider.encode Q)) ≤ 52 * D ^ 4 :=
    metadata_size_le Q h hb
  have hRows : positiveKeysPreparation Q.factors.rows ≤ 3 * (Q.factors.rows.bits + 1) ^ 2 :=
    (positiveKeysPreparation_le Q.factors.rows).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _))
  unfold preparationScans callEnvelope sequentialFootprint sequentialRowBits
  change 4 * (_ + _ + 8 * D ^ 4 + 3 * (Q.networkInput M j).bits + _ + _) ≤
    468 * D ^ 4 + 3 * (9 * (Q.factors.rows.bits + 1) ^ 2) +
      40 * ((Q.networkInput M j).bits + 1) + _ + _ + _ + _
  omega

theorem preparedInput_len_le {d : ℕ} (h : Q.plan.Fits Q.factors d) (hb : Q.width ≤ d) :
    len (Q.preparedInput M j) ≤ Q.callEnvelope M j d := by
  have hGroup (K : ℕ) : K ≤ 3 * K ^ 8 := by
    have h := Nat.le_self_pow (by decide : 8 ≠ 0) K
    omega
  have hLevel : M.level j ≤ (Q.networkInput M j).lengths.length := by
    change M.level j ≤ (List.ofFn fun i : Fin (M.groups j) =>
      List.replicate ((Q.plan.countingJoin Q.width Q.factors).network.length i) ()).length
    rw [List.length_ofFn]
    exact hGroup _
  have hMetadata := groupingInputOn_len_le (Q.networkInput M j) (M.level j) hLevel
  have hProvider := record_le_sequentialFootprint Q h hb
  unfold preparedInput callEnvelope
  rw [len_pair]
  omega

/-- Layout scans read or copy fields from the prepared records. Each RAM
    field visit pays the full retained width for its bit addresses and word
    arithmetic. The input writer emits two bits per symbol. The decoder
    visits the sign, the magnitude and the trailing markers on the output. -/
def protocolBitSteps (d : ℕ) : ℕ :=
  Q.preparationScans M j d * Q.callEnvelope M j d +
    2 * (Q.writeRequest M j).length + (readCountTrace (wd (some (Q.run M j d).value))).2

theorem protocolBitSteps_le {d : ℕ} (h : Q.plan.Fits Q.factors d) (hb : Q.width ≤ d)
    (hValue : (Q.run M j d).value = Q.factors.endpointQuery.exactValue) :
    Q.protocolBitSteps M j d ≤ (Q.callEnvelope M j d) ^ 2 := by
  let S := Q.callEnvelope M j d
  let D := d + 1
  have hBase : 468 * D ^ 4 ≤ S := by
    unfold S callEnvelope sequentialFootprint D
    omega
  have hMin : 64 ≤ S := by
    have hOne : 1 ≤ D ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    omega
  have hInput := Q.preparedInput_len_le M j h hb
  have hPreparation := Q.preparationScans_quarter M j h hb
  have hCount : (Q.factors.endpointQuery.exactValue).size ≤ a * x + 1 := by
    rw [← EndpointQuery.directCount_exact]
    exact Q.factors.endpointQuery.directCount_size_le
  have hWidth : a * x + 1 ≤ D ^ 2 := by
    have hProd := Nat.mul_le_mul h.alphabet h.crossings
    unfold D
    nlinarith
  have hOutput : len (some (Q.run M j d).value) + 1 ≤ 13 * D ^ 2 := by
    rw [hValue, len_some, len_int, Int.natAbs_natCast]
    have hOne : 1 ≤ D ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    omega
  have hDecode : 8 * (len (some (Q.run M j d).value) + 1) ^ 2 ≤ 3 * S := by
    calc
      _ ≤ 8 * (13 * D ^ 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hOutput _)
      _ ≤ 3 * (468 * D ^ 4) := by ring_nf; omega
      _ ≤ _ := Nat.mul_le_mul_left _ hBase
  have hRead := (readCount_work (Q.run M j d).value).trans hDecode
  have hBuild : 4 * (Q.preparationScans M j d * S) ≤ S ^ 2 := by
    rw [← Nat.mul_assoc, pow_two]
    exact Nat.mul_le_mul_right _ hPreparation
  have hSmall : 20 * S ≤ S ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold protocolBitSteps
  rw [writeRequest_length]
  change Q.preparationScans M j d * S + 2 * len (Q.preparedInput M j) +
    (readCountTrace (wd (some (Q.run M j d).value))).2 ≤ S ^ 2
  change len (Q.preparedInput M j) ≤ S at hInput
  omega

theorem protocol_and_tape_le {d : ℕ} (degree : ℕ) (h : Q.plan.Fits Q.factors d) (hb : Q.width ≤ d)
    (hValue : (Q.run M j d).value = Q.factors.endpointQuery.exactValue) :
    Q.protocolBitSteps M j d + preparedBitCharge M j d degree Q ≤ preparedBitCharge M j d (degree + 2) Q := by
  let S := Q.callEnvelope M j d
  let o := (Q.run M j d).operations + 1
  have hS : 0 < S := by unfold S callEnvelope; omega
  have h₁ : S ^ degree ≤ S ^ (degree + 2) := Nat.pow_le_pow_right hS (by omega)
  have h₂ : Q.protocolBitSteps M j d ≤ o * S ^ (degree + 2) := by
    refine (Q.protocolBitSteps_le M j h hb hValue).trans ?_
    exact (Nat.pow_le_pow_right hS (by omega : 2 ≤ degree + 2)).trans (Nat.le_mul_of_pos_left _ (by unfold o; omega))
  change _ + degree * o * S ^ degree ≤ (degree + 2) * o * S ^ (degree + 2)
  calc
    _ ≤ o * S ^ (degree + 2) + degree * o * S ^ (degree + 2) :=
      Nat.add_le_add h₂ (Nat.mul_le_mul_left _ h₁)
    _ = (degree + 1) * o * S ^ (degree + 2) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

end DSPP.Sparse.PreparedQueries
