import DSPP.Sparse.SolverInput
import DSPP.Sparse.SolverSlots

namespace DSPP.Sparse.EncodedRowTrie

/-- Prefix coding uses one tag for each constructor and one present bit for a branch. -/
def bits : EncodedRowTrie → ℕ
  | .empty => 1
  | .branch _ zero one => 2 + bits zero + bits one

theorem bits_insert (t : EncodedRowTrie) (key : List Bool) :
    (t.insert key).bits ≤ t.bits + 3 * (key.length + 1) := by
  induction key generalizing t with
  | nil => cases t <;> simp [insert, bits]
  | cons bit ks ih =>
    cases bit <;> cases t with
    | empty =>
      have h := ih .empty
      simp only [insert, bits, List.length_cons] at h ⊢
      omega
    | branch p zero one =>
      have h₀ := ih zero
      have h₁ := ih one
      simp only [insert, bits, List.length_cons] at h₀ h₁ ⊢
      omega

end DSPP.Sparse.EncodedRowTrie

namespace DSPP.Sparse.EncodedTable

open Instance Logarithmic

variable {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} {G : Instance V k}

theorem bits_insertRows (index : V ≃ Fin n) (trie : EncodedRowTrie)
    (rows : List (Finset V × List (Demand V k))) :
    (insertRows index trie rows).bits ≤ trie.bits + rows.length * (3 * (n + k * n * n + 1)) := by
  induction rows with
  | nil => simp [insertRows]
  | cons row rest ih =>
    obtain ⟨A, ds⟩ := row
    have h := EncodedRowTrie.bits_insert (insertRows index trie rest) (key index A ds)
    have hLength : (key index A ds).length = n + k * n * n := by simp [key]
    rw [hLength] at h
    calc
      _ ≤ (insertRows index trie rest).bits + 3 * (n + k * n * n + 1) := h
      _ ≤ (trie.bits + rest.length * (3 * (n + k * n * n + 1))) + 3 * (n + k * n * n + 1) :=
        Nat.add_le_add_right ih _
      _ = _ := by simp only [List.length_cons]; ring

theorem stageRows_le (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (T : Comparisons V k) (width sparseLimit : ℕ) (trie : EncodedRowTrie) (m : ℕ) :
    (stageRows M level input index T width sparseLimit (orderedCells input T) trie m).length ≤
      rowSlots (Fintype.card V) k width := by
  apply Nat.le_trans _ (candidateRows_le input T width)
  have h (cells : List (Finset V)) :
      (stageRows M level input index T width sparseLimit cells trie m).length ≤
        (cells.flatMap fun U => (demandLists input width U).map fun ds => (U, ds)).length := by
    induction cells with
    | nil => simp [stageRows]
    | cons U cells ih =>
      unfold stageRows at ih ⊢
      by_cases hCard : U.card = m
      · simp only [List.filter_cons, hCard, decide_true, ite_true, List.flatMap_cons,
          List.length_append, List.length_map]
        exact Nat.add_le_add (List.length_filter_le _ _) ih
      · simp only [List.filter_cons, hCard, decide_false, Bool.false_eq_true, ite_false, List.flatMap_cons,
          List.length_append, List.length_map]
        exact ih.trans (Nat.le_add_left _ _)
  exact h _

theorem stages_bits_le (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (T : Comparisons V k) (width sparseLimit m : ℕ) :
    (stages M level input index T width sparseLimit m).bits ≤
      1 + m * rowSlots (Fintype.card V) k width * (3 * (n + k * n * n + 1)) := by
  induction m with
  | zero => simp [stages, stagesOn, EncodedRowTrie.bits]
  | succ m ih =>
    let trie := stages M level input index T width sparseLimit m
    let fresh := stageRows M level input index T width sparseLimit (orderedCells input T) trie m
    have h₁ := bits_insertRows index trie fresh
    have h₂ := Nat.mul_le_mul_right (3 * (n + k * n * n + 1))
      (stageRows_le M level input index T width sparseLimit trie m)
    change (insertRows index trie fresh).bits ≤ _
    have h := h₁.trans (Nat.add_le_add ih h₂)
    simpa only [Nat.succ_mul, Nat.add_mul, Nat.add_assoc] using h

def rowBitExponent (k width : ℕ) : ℕ := 4 * k + 2 * width + 3

def rowBitCoefficient (k width : ℕ) : ℕ := 2 + 6 * (k + 1) ^ width * (k + 2)

theorem stages_bits_le_power (M : CountingMachine) (level : Option ℕ) (input : TableInput G)
    (index : V ≃ Fin n) (T : Comparisons V k) (width sparseLimit m : ℕ)
    (hm : m ≤ Fintype.card V) :
    (stages M level input index T width sparseLimit m).bits + 1 ≤
      rowBitCoefficient k width * (Fintype.card V + 2) ^ rowBitExponent k width := by
  let N := Fintype.card V
  let base := N + 2
  let coefficient := (k + 1) ^ width
  let degree := 4 * k + 2 * width
  have hN : m ≤ base := by unfold base N; omega
  have hn : n = N := (Fintype.card_fin n).symm.trans (Fintype.card_congr index.symm)
  have hKey : n + k * n * n + 1 ≤ (k + 2) * base ^ 2 := by
    rw [hn]
    have h₀ : N * N ≤ base ^ 2 := by unfold base; nlinarith
    have h₁ := Nat.mul_le_mul_left k h₀
    have h₂ : N + 1 ≤ 2 * base ^ 2 := by unfold base; nlinarith
    nlinarith only [h₁, h₂]
  have hPower : 1 ≤ base ^ (degree + 3) := Nat.one_le_pow _ _ (by unfold base; omega)
  have hSlots := rowSlots_le N k width
  calc
    _ ≤ 1 + m * rowSlots N k width * (3 * (n + k * n * n + 1)) + 1 :=
      Nat.add_le_add_right (stages_bits_le M level input index T width sparseLimit m) 1
    _ ≤ 1 + base * (2 * coefficient * base ^ degree) * (3 * ((k + 2) * base ^ 2)) + 1 := by
      gcongr
    _ = 2 + 6 * coefficient * (k + 2) * base ^ (degree + 3) := by
      rw [show base ^ (degree + 3) = base ^ degree * (base ^ 2 * base) by rw [pow_add, pow_succ _ 2]]
      ring
    _ ≤ _ := by
      change 2 + 6 * coefficient * (k + 2) * base ^ (degree + 3) ≤
        (2 + 6 * coefficient * (k + 2)) * base ^ (degree + 3)
      rw [Nat.add_mul]
      exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left 2 hPower) _

end DSPP.Sparse.EncodedTable

namespace DSPP.Logarithmic.Preprocess

open DirectedInput

variable {V E : Type*} {n k : ℕ} [Fintype V] [DecidableEq V] [Fintype E]

theorem binaryCappedSize (B : BinaryWeights E) (src tgt : E → V) (s t : Fin k → V)
    (index : Vertex V k ≃ Fin n) (arcs : List E) (complete : ∀ e, e ∈ arcs)
    (i : Fin (pairCount k)) (v : Vertex V k) :
    let p := (prepareBinary B src tgt s t index arcs).data
    (cappedDistance p.table (index (source i)) (index (sink i)) (index v)).size ≤
      (n - 1).size + (B.numeratorBits + B.denominatorBits) := by
  let prep := prepareBinary B src tgt s t index arcs
  let d := getDistance prep.data.table (index (source i)) (index (sink i))
  have hSize : (d.getD 0).size ≤ (n - 1).size + (B.numeratorBits + B.denominatorBits) := by
    cases hd : d with
    | none => simp
    | some a =>
      have hRound : (toTarget prep.weight (index (sink i)) (n - 1)).get (index (source i)) = some a := by
        simpa only [d, prep, prepareBinary, prepare, getDistance, distances, Vector.get_ofFn] using hd
      simpa only [Option.getD_some] using
        prepareBinary_round_bits B src tgt s t index arcs complete (source i) (sink i) hRound
  apply Nat.size_le.mpr
  apply lt_of_le_of_lt (min_le_right _ (d.getD 0))
  exact Nat.size_le.mp hSize

namespace IndexedBinaryInput

variable {n m k : ℕ} (B : IndexedBinaryInput n m k)

private theorem normalizedSize_le : n + (pairCount k + pairCount k) ≤ 7 * B.explicitInputBits := by
  have h := pairCount_le k
  unfold explicitInputBits
  omega

theorem sparsePositionBits_le (i : Fin (pairCount k)) (v : Vertex (Fin n) k) :
    let b := prepareBinary B.weights B.tails.get B.heads.get B.sources.get B.targets.get
      (normalizedIndex n k) (List.finRange m)
    (cappedDistance b.data.table (normalizedIndex n k (source i)) (normalizedIndex n k (sink i))
      (normalizedIndex n k v)).size ≤ 8 * B.explicitInputBits := by
  apply (binaryCappedSize B.weights B.tails.get B.heads.get B.sources.get B.targets.get
    (normalizedIndex n k) (List.finRange m) List.mem_finRange i v).trans
  have hSize (q : ℕ) : q.size ≤ q := Nat.size_le.mpr Nat.lt_two_pow_self
  have hN := B.normalizedSize_le
  have hBits : B.weights.numeratorBits + B.weights.denominatorBits ≤ B.explicitInputBits := by
    unfold explicitInputBits
    omega
  have hLength := hSize (n + (pairCount k + pairCount k) - 1)
  omega

def sparsePreparationVisits (_input : IndexedBinaryInput n m k) : ℕ :=
  let N := n + (pairCount k + pairCount k)
  binaryPrepareVisits N k m + pairCount k * N

theorem sparsePreparationVisits_le : B.sparsePreparationVisits ≤ 5000 * B.explicitInputBits ^ 4 := by
  let L := B.explicitInputBits
  let N := n + (pairCount k + pairCount k)
  have hPos : 1 ≤ L := by unfold L explicitInputBits; omega
  have hN : N ≤ 7 * L := B.normalizedSize_le
  have hk : k ≤ L := by unfold L explicitInputBits; omega
  have hm : m ≤ L := by unfold L explicitInputBits; omega
  have hPred : k + 2 ≤ 3 * L := by omega
  have hPairs := (pairCount_le k).trans hPred
  have h₂ : L ^ 2 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₃ : L ^ 3 ≤ L ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₁ : L ≤ L ^ 4 := by simpa using Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 1 ≤ 4)
  unfold sparsePreparationVisits
  dsimp only
  refine (Nat.add_le_add (binaryPrepareVisits_le N k m) (Nat.mul_le_mul hPairs hN)).trans ?_
  calc
    _ ≤ L + (L + L + L + 2 * L) + ((7 * L) * (7 * L) + (L + L + L + 2 * L)) +
        (7 * L * (7 * L + 7 * L * (7 * L + (7 * L) * (7 * L))) +
        (3 * L) * (7 * L) * (7 * L) + 7 * L * ((3 * L) + (3 * L) + (3 * L)) + 3 * L) +
        (3 * L) * (7 * L) := by gcongr <;> omega
    _ ≤ _ := by nlinarith only [h₁, h₂, h₃]

end IndexedBinaryInput
end DSPP.Logarithmic.Preprocess
