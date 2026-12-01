import DSPP.Sparse.CountingProviderRecord
import DSPP.Sparse.SolverBitWork

namespace DSPP.Sparse.CountingProvider

open Groundwork Instance Logarithmic

theorem positiveKeys_length_le (t : EncodedRowTrie) : (positiveKeys t).length ≤ t.bits := by
  induction t with
  | empty => simp [positiveKeys, EncodedRowTrie.bits]
  | branch present left right ihL ihR =>
    cases present <;> simp [positiveKeys, EncodedRowTrie.bits] <;> omega

/-- Charge the visits and list cells used to collect positive keys before the
records are placed on the tape. A map adds one bit and one spine cell per key,
and the final concatenation can copy the left spine. -/
def positiveKeysPreparation : EncodedRowTrie → ℕ
  | .empty => 1
  | .branch _ left right => positiveKeysPreparation left + positiveKeysPreparation right +
    6 + 3 * ((positiveKeys left).length + (positiveKeys right).length)

theorem positiveKeysPreparation_le (t : EncodedRowTrie) : positiveKeysPreparation t ≤ 3 * t.bits ^ 2 := by
  induction t with
  | empty => decide
  | branch present left right ihL ihR =>
    have hL := positiveKeys_length_le left
    have hR := positiveKeys_length_le right
    simp only [positiveKeysPreparation, EncodedRowTrie.bits]
    nlinarith only [ihL, ihR, hL, hR, Nat.zero_le left.bits, Nat.zero_le right.bits,
      Nat.zero_le (left.bits * right.bits)]

theorem positiveKeys_wordLength_le (t : EncodedRowTrie) :
    ∀ key ∈ positiveKeys t, key.length ≤ t.bits := by
  induction t with
  | empty => simp [positiveKeys]
  | branch present left right ihL ihR =>
    intro key h
    simp only [positiveKeys, List.mem_append, List.mem_map] at h
    rcases h with (hPresent | ⟨suffix, hSuffix, rfl⟩) | ⟨suffix, hSuffix, rfl⟩
    · cases present <;> simp_all [EncodedRowTrie.bits]
    · have hL := ihL suffix hSuffix
      simp [EncodedRowTrie.bits]
      omega
    · have hR := ihR suffix hSuffix
      simp [EncodedRowTrie.bits]
      omega

theorem len_positiveKeys (t : EncodedRowTrie) (width : ℕ)
    (hWidth : ∀ key ∈ positiveKeys t, key.length ≤ width) :
    len (positiveKeys t) ≤ t.bits * (3 * width + 4) + 2 := by
  have hSum (keys : List (List Bool)) (h : ∀ w ∈ keys, w.length ≤ width) :
      (keys.map fun w => len w + 2).sum ≤ keys.length * (3 * width + 4) := by
    induction keys with
    | nil => simp
    | cons w keys ih =>
      have hW := h w (by simp)
      have hTail := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, len_bools]
      omega
  rw [len_list]
  exact Nat.add_le_add_right ((hSum _ hWidth).trans (Nat.mul_le_mul_right _ (positiveKeys_length_le t))) _

def rowExponent (k width : ℕ) : ℕ := 4 * k + 2 * width + 3

def rowCoefficient (k width : ℕ) : ℕ := 1 + 6 * (k + 1) ^ width * (k + 2)

theorem stages_trie_size_le {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} {G : Instance V k}
    (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (T : Comparisons V k) (width sparseLimit m : ℕ) (hm : m ≤ Fintype.card V) :
    (EncodedTable.stages M level input index T width sparseLimit m).bits ≤
      rowCoefficient k width * (Fintype.card V + 2) ^ rowExponent k width := by
  let N := Fintype.card V
  let B := N + 2
  let A := (k + 1) ^ width
  let e := 4 * k + 2 * width
  have hbase : 1 ≤ B := by dsimp [B]; omega
  have hM : m ≤ B := by dsimp [N, B] at *; omega
  have hSlots := EncodedTable.rowSlots_le N k width
  have hKey : N + k * N * N + 1 ≤ (k + 2) * B ^ 2 := by
    have h1 : N * N ≤ B * B := Nat.mul_le_mul (by dsimp [B]; omega) (by dsimp [B]; omega)
    have h2 := Nat.mul_le_mul_left k h1
    dsimp [B] at *
    nlinarith only [h2]
  apply (EncodedTable.stages_bits_le M level input index T width sparseLimit m).trans
  calc
    _ ≤ 1 + B * (2 * A * B ^ e) * (3 * ((k + 2) * B ^ 2)) := by gcongr
    _ = 1 + 6 * A * (k + 2) * B ^ (e + 3) := by rw [pow_add, pow_succ _ 2]; ring
    _ ≤ (1 + 6 * A * (k + 2)) * B ^ (e + 3) := by
      have h := Nat.one_le_pow _ _ (by omega : 0 < B)
      rw [Nat.add_mul, Nat.one_mul]
      omega
    _ = _ := rfl

theorem encoded_rows_le {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} {G : Instance V k}
    (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (T : Comparisons V k) (width sparseLimit m : ℕ) (hm : m ≤ Fintype.card V) :
    len (positiveKeys (EncodedTable.stages M level input index T width sparseLimit m)) ≤
      9 * (rowCoefficient k width + 1) ^ 2 * (Fintype.card V + 2) ^ (2 * rowExponent k width) := by
  let data := EncodedTable.stages M level input index T width sparseLimit m
  let B := Fintype.card V + 2
  let e := rowExponent k width
  let A := rowCoefficient k width
  have hData : data.bits ≤ A * B ^ e := stages_trie_size_le M level input index T width sparseLimit m hm
  have hPos : 1 ≤ B ^ e := Nat.one_le_pow _ _ (by dsimp [B]; omega)
  have hPlus : data.bits + 1 ≤ (A + 1) * B ^ e := by rw [Nat.add_mul, Nat.one_mul]; omega
  calc
    _ ≤ data.bits * (3 * data.bits + 4) + 2 := len_positiveKeys data data.bits (positiveKeys_wordLength_le data)
    _ ≤ 9 * (data.bits + 1) ^ 2 := by nlinarith
    _ ≤ 9 * ((A + 1) * B ^ e) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hPlus _)
    _ = _ := by rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm e 2]

/-- Charging a sequential scan to each tape transition adds the record-size
exponent times the fixed simulation degree, including any larger state term. -/
theorem scan_budget_le {N ops payload rows A B T a s r degree : ℕ}
    (hOps : ops + 1 ≤ T * (N + 2) ^ a) (hPayload : payload ≤ A * (N + 2) ^ s)
    (hRows : rows ≤ B * (N + 2) ^ r) :
    degree * (ops + 1) * (payload + rows) ^ degree ≤
      (degree * T * (A + B) ^ degree) * (N + 2) ^ (a + degree * max s r) := by
  let e := max s r
  let X := N + 2
  have hP : payload ≤ A * X ^ e := hPayload.trans
    (Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by dsimp [X]; omega) (le_max_left _ _)))
  have hR : rows ≤ B * X ^ e := hRows.trans
    (Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by dsimp [X]; omega) (le_max_right _ _)))
  have hBoth : payload + rows ≤ (A + B) * X ^ e := by
    rw [Nat.add_mul]
    exact Nat.add_le_add hP hR
  calc
    _ ≤ (degree * (T * X ^ a)) * ((A + B) * X ^ e) ^ degree :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hOps) (Nat.pow_le_pow_left hBoth _)
    _ = _ := by rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm degree e, pow_add]; ring

theorem row_scan_exponent_le (k degree : ℕ) [NeZero k] (hH : 2 ≤ harmonicReal k) :
    ((degree * (2 * rowExponent k (solverWidth k)) : ℕ) : ℝ) ≤
      64028 * degree * ((k : ℝ) * harmonicReal k / Real.sqrt (Real.logb 2 (harmonicReal k))) := by
  let H := harmonicReal k
  let L := Real.sqrt (Real.logb 2 H)
  have hH₀ : 0 < H := by change 2 ≤ H at hH; linarith
  have hH₁ : 1 ≤ H := by change 2 ≤ H at hH; linarith
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hS : 1 ≤ Real.sqrt H := by simpa using Real.sqrt_le_sqrt hH₁
  have hKL : 1 ≤ (k : ℝ) * Real.sqrt H := by nlinarith only [hk, hS, mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hS)]
  have hK : (k : ℝ) ≤ (k : ℝ) * Real.sqrt H := by
    simpa using mul_le_mul_of_nonneg_left hS (show 0 ≤ (k : ℝ) by positivity)
  have hWidths := (solverWidth_bounds k).2
  have hExp : ((2 * rowExponent k (solverWidth k) : ℕ) : ℝ) ≤ 32014 * (k : ℝ) * Real.sqrt H := by
    unfold rowExponent
    push_cast
    change (↑(solverWidth k) : ℝ) ≤ 8000 * k * Real.sqrt H at hWidths
    nlinarith only [hWidths, hK, hKL]
  have hLog : Real.logb 2 H ≤ 2 * H := by
    rw [Real.logb, div_le_iff₀ (by positivity : 0 < Real.log 2)]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith only [Real.log_le_sub_one_of_pos hH₀, mul_nonneg hH₀.le (sub_nonneg.mpr hlog2)]
  have hL₀ : 0 < L := Real.sqrt_pos.mpr (Real.logb_pos (by norm_num) (by change 2 ≤ H at hH; linarith))
  have hL : L ≤ 2 * Real.sqrt H := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hH₀.le]
    nlinarith only [hH₀, hLog]
  have hMedium : (k : ℝ) * Real.sqrt H ≤ 2 * ((k : ℝ) * H / L) := by
    rw [← mul_div_assoc, le_div_iff₀ hL₀]
    calc
      (k : ℝ) * Real.sqrt H * L ≤ (k : ℝ) * Real.sqrt H * (2 * Real.sqrt H) := by gcongr
      _ = 2 * ((k : ℝ) * H) := by rw [show (k : ℝ) * Real.sqrt H * (2 * Real.sqrt H) =
        2 * (k : ℝ) * (Real.sqrt H) ^ 2 by ring, Real.sq_sqrt hH₀.le]; ring
  change ((degree * (2 * rowExponent k (solverWidth k)) : ℕ) : ℝ) ≤ 64028 * degree * ((k : ℝ) * H / L)
  push_cast
  have hh := mul_le_mul_of_nonneg_left (hExp.trans (by nlinarith only [hMedium])) (Nat.cast_nonneg degree : 0 ≤ (degree : ℝ))
  nlinarith only [hh]

end DSPP.Sparse.CountingProvider
