import DSPP.Sparse.SolverStructuralScans
import DSPP.Sparse.SolverTable
import DSPP.Sparse.EncodedLocalWork

namespace DSPP.Sparse.Structural

open Logarithmic

variable {α : Type*}

/-- Compare two finite-set keys by bilateral membership scans over their
    original records. No separate set allocation is needed in this replay. -/
def sameListSetRun [DecidableEq α] (field cost : ℕ) (as bs : List α) : Run Bool :=
  let ab := allRun field (fun a => memRun field cost a bs) as
  if ab.1 then
    let ba := allRun field (fun b => memRun field cost b as) bs
    (ba.1, ab.2 + ba.2 + field)
  else (false, ab.2 + field)

theorem sameListSetRun_result [DecidableEq α] (field cost : ℕ) (as bs : List α) :
    (sameListSetRun field cost as bs).1 = decide (as.toFinset = bs.toFinset) := by
  have hr : (sameListSetRun field cost as bs).1 =
      (as.all (fun a => decide (a ∈ bs)) && bs.all (fun b => decide (b ∈ as))) := by
    unfold sameListSetRun
    dsimp only
    cases h : (allRun field (fun a => memRun field cost a bs) as).1 <;>
      simp_all only [allRun_result, memRun_result, Bool.false_eq_true, Bool.false_and, Bool.true_and,
        ↓reduceIte]
  apply Bool.eq_iff_iff.mpr
  simp only [hr, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    ext a
    simp only [List.mem_toFinset]
    exact ⟨h.1 a, h.2 a⟩
  · intro h
    refine ⟨fun a ha => List.mem_toFinset.mp ?_, fun b hb => List.mem_toFinset.mp ?_⟩
    · rw [← h]
      exact List.mem_toFinset.mpr ha
    · rw [h]
      exact List.mem_toFinset.mpr hb

theorem sameListSetRun_work [DecidableEq α] (field cost : ℕ) (as bs : List α) {W : ℕ}
    (ha : as.length ≤ W) (hb : bs.length ≤ W) :
    (sameListSetRun field cost as bs).2 ≤
      2 * W * (W * (cost + 3 * field) + 5 * field) + 3 * field := by
  have scan (xs ys : List α) (hx : xs.length ≤ W) (hy : ys.length ≤ W) :
      (allRun field (fun a => memRun field cost a ys) xs).2 ≤
        W * (W * (cost + 3 * field) + 5 * field) + field := by
    refine (allRun_work field (ys.length * (cost + 3 * field) + 2 * field) _ xs
      (fun a _ => memRun_work field cost a ys)).trans ?_
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul hx
    calc
      _ = ys.length * (cost + 3 * field) + 5 * field := by ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ hy) _
  have h₁ := scan as bs ha hb
  have h₂ := scan bs as hb ha
  unfold sameListSetRun
  dsimp only
  rw [show 2 * W * (W * (cost + 3 * field) + 5 * field) =
    W * (W * (cost + 3 * field) + 5 * field) +
      W * (W * (cost + 3 * field) + 5 * field) by ring]
  split <;> omega

def nodupRun [DecidableEq α] (field cost : ℕ) : List α → Run Bool
  | [] => (true, field)
  | d :: ds =>
    let seen := memRun field cost d ds
    if seen.1 then (false, seen.2 + field)
    else
      let out := nodupRun field cost ds
      (out.1, seen.2 + out.2 + field)

theorem nodupRun_result [DecidableEq α] (field cost : ℕ) (xs : List α) :
    (nodupRun field cost xs).1 = decide xs.Nodup := by
  induction xs with
  | nil => simp [nodupRun]
  | cons a xs ih =>
    by_cases h : a ∈ xs <;> simp [nodupRun, h, ih]

theorem nodupRun_work [DecidableEq α] (field cost : ℕ) (xs : List α) :
    (nodupRun field cost xs).2 ≤ (xs.length + 1) ^ 2 * (cost + 6 * field) := by
  induction xs with
  | nil => simp [nodupRun]; omega
  | cons a xs ih =>
    have hs := memRun_work field cost a xs
    have h₁ : xs.length * (cost + 3 * field) + 3 * field ≤
        (xs.length + 1) * (cost + 6 * field) := by
      rw [Nat.add_mul, Nat.one_mul]
      have := Nat.mul_le_mul_left xs.length (show cost + 3 * field ≤ cost + 6 * field by omega)
      omega
    have h₂ : (xs.length + 1) ^ 2 * (cost + 6 * field) +
        (xs.length + 1) * (cost + 6 * field) ≤ (xs.length + 1 + 1) ^ 2 * (cost + 6 * field) := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by nlinarith)
    simp only [nodupRun, List.length_cons]
    split <;> omega

def tupleRun (field : ℕ) (as : List α) : ℕ → Run (List (List α))
  | 0 => ([[]], 8 * field)
  | w + 1 =>
    let prev := tupleRun field as w
    let batch := as.flatMap fun a => prev.1.map (a :: ·)
    -- One outer scan and three list spines per output: the tuple prefix,
    -- the mapped batch and the append used by `flatMap`.
    ([] :: batch, prev.2 + 16 * field * (as.length + batch.length + 1))

@[simp] theorem tupleRun_result (field : ℕ) (as : List α) (w : ℕ) :
    (tupleRun field as w).1 = boundedTuples as w := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [tupleRun, boundedTuples, ih]

theorem tupleRun_work (field : ℕ) (as : List α) (w : ℕ) :
    (tupleRun field as w).2 ≤
      16 * field * (tupleRecords as w + w * as.length) := by
  induction w with
  | zero => simp [tupleRun, tupleRecords]; omega
  | succ w ih =>
    simp only [tupleRun, tupleRecords, tupleRun_result, boundedTuples, List.length_cons]
    refine (Nat.add_le_add_right ih _).trans_eq ?_
    rw [Nat.succ_mul]
    ring

open Instance

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {G : Instance V k}

private def rowAllowedRun (field : ℕ) (U : Finset V) (ds : List (Demand V k)) : Run Bool :=
  let distinct := nodupRun field (8 * field) ds
  if distinct.1 then
    let allowed := allRun field (fun d =>
      let s := memFinsetRun field field d.2.1 U
      let t := memFinsetRun field field d.2.2 U
      (s.1 && t.1, s.2 + t.2 + 5 * field)) ds
    (allowed.1, distinct.2 + allowed.2 + field)
  else (false, distinct.2 + field)

omit [Fintype V] in
private theorem rowAllowedRun_result (field : ℕ) (U : Finset V) (ds : List (Demand V k)) :
    (rowAllowedRun field U ds).1 =
      (decide ds.Nodup && ds.all fun d => decide (d.2.1 ∈ U ∧ d.2.2 ∈ U)) := by
  have hMem (d : Demand V k) : (decide (d.2.1 ∈ U) && decide (d.2.2 ∈ U)) =
      decide (d.2.1 ∈ U ∧ d.2.2 ∈ U) := Bool.eq_iff_iff.mpr (by simp)
  unfold rowAllowedRun
  dsimp only
  rw [nodupRun_result]
  by_cases h : ds.Nodup
  · rw [decide_eq_true h]
    simp only [↓reduceIte, Bool.true_and, allRun_result, memFinsetRun_result, hMem]
  · rw [decide_eq_false h]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]

omit [Fintype V] in
private theorem rowAllowedRun_work (field : ℕ) (U : Finset V) (ds : List (Demand V k)) {W : ℕ}
    (h : ds.length ≤ W) :
    (rowAllowedRun field U ds).2 ≤
      14 * field * (W + 1) ^ 2 + W * (8 * field * U.card + 12 * field) + 2 * field := by
  have h₁ := (nodupRun_work field (8 * field) ds).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _))
  let allowed (d : Demand V k) :=
    let s := memFinsetRun field field d.2.1 U
    let t := memFinsetRun field field d.2.2 U
    (s.1 && t.1, s.2 + t.2 + 5 * field)
  have h₂ : (allRun field allowed ds).2 ≤ W * (8 * field * U.card + 12 * field) + field := by
    refine (allRun_work field (8 * field * U.card + 9 * field) allowed ds ?_).trans ?_
    · intro d _
      simp only [allowed, memFinsetRun]
      exact le_of_eq (by ring)
    · rw [show 8 * field * U.card + 9 * field + 3 * field =
         8 * field * U.card + 12 * field by omega]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _
  simp only [rowAllowedRun]
  change (if (nodupRun field (8 * field) ds).1 then
    ((allRun field allowed ds).1, (nodupRun field (8 * field) ds).2 + (allRun field allowed ds).2 + field)
    else (false, (nodupRun field (8 * field) ds).2 + field)).2 ≤ _
  have h₃ : (W + 1) ^ 2 * (8 * field + 6 * field) = 14 * field * (W + 1) ^ 2 := by ring
  rw [h₃] at h₁
  split <;> omega

def alphabetWork (field vertices roles : ℕ) : ℕ :=
  32 * field * ((roles + 1) * (vertices + 1) ^ 2)

/-- The two nested alphabet scans allocate their tuple and list fields.
    Rejected tuples pay for the tests that reach them. Deduplication compares
    retained suffixes by extensional equality of their demand keys. -/
def demandListsRun (field width : ℕ) (input : TableInput G) (U : Finset V) :
    Run (List (List (Demand V k))) :=
  let tuples := tupleRun field input.alphabet width
  let good := filterRun field (rowAllowedRun field U) tuples.1
  let rows := dedupRun field (sameListSetRun field (8 * field)) good.1
  (rows.1, alphabetWork field input.vertices.length k + tuples.2 + good.2 + rows.2)

theorem demandListsRun_result (field width : ℕ) (input : TableInput G) (U : Finset V) :
    (demandListsRun field width input U).1 = demandLists input width U := by
  simp only [demandListsRun, demandLists, dedupRun_result field _ List.toFinset
    (sameListSetRun_result field _), filterRun_result, tupleRun_result, rowAllowedRun_result]

def demandListsBudget (field vertices roles width : ℕ) : ℕ :=
  let A := roles * vertices ^ 2
  let R := (A + 1) ^ width
  alphabetWork field vertices roles +
    16 * field * ((width + 1) * R + width * A) +
    (R * (14 * field * (width + 1) ^ 2 + width * (8 * field * vertices + 12 * field) + 8 * field) + field) +
    (R + 1) ^ 2 * (2 * width * (width * (8 * field + 3 * field) + 5 * field) + 9 * field)

theorem demandListsRun_work (field width : ℕ) (input : TableInput G) (U : Finset V) :
    (demandListsRun field width input U).2 ≤ demandListsBudget field (Fintype.card V) k width := by
  let tuples := tupleRun field input.alphabet width
  let good := filterRun field (rowAllowedRun field U) tuples.1
  have hm (ds) (hd : ds ∈ tuples.1) : ds.length ≤ width := by
    rw [tupleRun_result] at hd
    exact (mem_boundedTuples.mp hd).1
  have hg (ds) (hd : ds ∈ good.1) : ds.length ≤ width := by
    rw [filterRun_result] at hd
    exact hm ds (List.mem_filter.mp hd).1
  have hL : tuples.1.length ≤ (input.alphabet.length + 1) ^ width := by
    simpa only [tuples, tupleRun_result] using length_boundedTuples input.alphabet width
  have hG : good.1.length ≤ (input.alphabet.length + 1) ^ width := by
    have h : good.1.length ≤ tuples.1.length := by
      simp only [good, filterRun_result]
      exact List.length_filter_le _ _
    exact h.trans hL
  have hU : U.card ≤ Fintype.card V := Finset.card_le_univ U
  have hTuple := (tupleRun_work field input.alphabet width).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (tupleRecords_le input.alphabet width) _))
  have hGood := filterRun_work field _ (rowAllowedRun field U) tuples.1
    (fun ds h => rowAllowedRun_work field U ds (hm ds h))
  have hRows := dedupRun_work field _ (sameListSetRun field (8 * field)) List.toFinset
    (sameListSetRun_result field _) good.1
    (fun a ha b hb => sameListSetRun_work field (8 * field) a b (hg a ha) (hg b hb))
  unfold demandListsRun demandListsBudget
  rw [← input.length_alphabet, input.length_vertices]
  change alphabetWork field (Fintype.card V) k + tuples.2 + good.2 + _ ≤ _
  have hfg := hGood.trans (Nat.add_le_add_right (Nat.mul_le_mul hL
    (show 14 * field * (width + 1) ^ 2 + width * (8 * field * U.card + 12 * field) +
      2 * field + 6 * field ≤ 14 * field * (width + 1) ^ 2 +
        width * (8 * field * Fintype.card V + 12 * field) + 8 * field by
        calc
          _ = 14 * field * (width + 1) ^ 2 + width * (8 * field * U.card + 12 * field) +
            8 * field := by ring
          _ ≤ _ := by gcongr)) _)
  have hd := hRows.trans (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.add_le_add_right hG 1) _)
    (show 2 * width * (width * (8 * field + 3 * field) + 5 * field) + 3 * field + 6 * field ≤
      2 * width * (width * (8 * field + 3 * field) + 5 * field) + 9 * field by omega))
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl hTuple) hfg) hd

variable {n : ℕ}

/-- Materialize the characteristic key by the underlying vertex and demand
    scans. The full demand alphabet is created even for an empty row. -/
def keyRun (field : ℕ) (index : V ≃ Fin n) (U : Finset V) (ds : List (Demand V k)) :
    Run (List Bool) :=
  let vertices := List.finRange n
  let mask := mapRun field (fun i => memFinsetRun field field (index.symm i) U) vertices
  let encoded := mapRun field (fun d => (EncodedTable.demand index d, 8 * field)) ds
  let demands := mapRun field (fun d => memRun field (8 * field) d encoded.1)
    (EncodedFactors.demandAlphabet n k)
  (mask.1 ++ demands.1, 8 * field * (n + 1) + alphabetWork field n k +
    mask.2 + encoded.2 + demands.2 + 5 * field * (n + 1))

omit [Fintype V] in
@[simp] theorem keyRun_result (field : ℕ) (index : V ≃ Fin n) (U : Finset V)
    (ds : List (Demand V k)) : (keyRun field index U ds).1 = EncodedTable.key index U ds := by
  simp [keyRun, EncodedTable.key, EncodedFactors.rowKey, EncodedTable.mask,
    Vector.toList_ofFn, List.ofFn_eq_map]

def keyBudget (field vertices roles width : ℕ) : ℕ :=
  13 * field * (vertices + 1) + alphabetWork field vertices roles +
    (vertices * (vertices * (field + 3 * field) + 2 * field + 5 * field) + field) +
    (width * (8 * field + 5 * field) + field) +
    (roles * vertices * vertices * (width * (8 * field + 3 * field) + 2 * field + 5 * field) + field)

theorem keyRun_work (field : ℕ) (index : V ≃ Fin n) (U : Finset V) (ds : List (Demand V k))
    {width : ℕ} (h : ds.length ≤ width) : (keyRun field index U ds).2 ≤ keyBudget field n k width := by
  have hU : U.card ≤ n := by
    rw [← Fintype.card_fin n, ← Fintype.card_congr index]
    exact Finset.card_le_univ U
  have hMask := mapRun_work field (n * (field + 3 * field) + 2 * field)
    (fun i => memFinsetRun field field (index.symm i) U) (List.finRange n) fun i _ =>
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hU) _
  let encoded := mapRun field (fun d => (EncodedTable.demand index d, 8 * field)) ds
  have hEncoded := (mapRun_work field (8 * field)
    (fun d => (EncodedTable.demand index d, 8 * field)) ds (fun _ _ => le_rfl)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _)
  have he : encoded.1.length ≤ width := by simpa [encoded] using h
  have hDemands := mapRun_work field (width * (8 * field + 3 * field) + 2 * field)
    (fun d => memRun field (8 * field) d encoded.1) (EncodedFactors.demandAlphabet n k) fun d _ =>
      (memRun_work field (8 * field) d encoded.1).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ he) _)
  simp only [List.length_finRange] at hMask
  simp only [EncodedFactors.length_demandAlphabet] at hDemands
  refine (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (le_rfl : 8 * field * (n + 1) + alphabetWork field n k ≤ _) hMask) hEncoded) hDemands)
      (5 * field * (n + 1))).trans_eq ?_
  unfold keyBudget
  ring

/-- Count each newly allocated trie node along the persistent insertion path.
    The untouched branch stays shared. -/
def insertRun (field : ℕ) : EncodedRowTrie → List Bool → Run EncodedRowTrie
  | .empty, [] => (.branch true .empty .empty, 8 * field)
  | .branch _ l r, [] => (.branch true l r, 8 * field)
  | .empty, false :: tail =>
      let out := insertRun field .empty tail
      (.branch false out.1 .empty, out.2 + 8 * field)
  | .empty, true :: tail =>
      let out := insertRun field .empty tail
      (.branch false .empty out.1, out.2 + 8 * field)
  | .branch hit l r, false :: tail =>
      let out := insertRun field l tail
      (.branch hit out.1 r, out.2 + 8 * field)
  | .branch hit l r, true :: tail =>
      let out := insertRun field r tail
      (.branch hit l out.1, out.2 + 8 * field)

@[simp] theorem insertRun_result (field : ℕ) (trie : EncodedRowTrie) (key : List Bool) :
    (insertRun field trie key).1 = trie.insert key := by
  induction key generalizing trie with
  | nil => cases trie <;> rfl
  | cons bit tail ih => cases trie <;> cases bit <;> simp [insertRun, EncodedRowTrie.insert, ih]

theorem insertRun_work (field : ℕ) (trie : EncodedRowTrie) (key : List Bool) :
    (insertRun field trie key).2 = (key.length + 1) * (8 * field) := by
  induction key generalizing trie with
  | nil => cases trie <;> simp [insertRun]
  | cons bit tail ih =>
    cases trie <;> cases bit <;> simp [insertRun, ih, Nat.succ_mul, Nat.add_assoc]

omit [Fintype V] in
def insertRowsRun (field : ℕ) (index : V ≃ Fin n) (trie : EncodedRowTrie) :
    List (Finset V × List (Demand V k)) → Run EncodedRowTrie
  | [] => (trie, field)
  | (U, ds) :: rows =>
    let tail := insertRowsRun field index trie rows
    let key := keyRun field index U ds
    let out := insertRun field tail.1 key.1
    (out.1, tail.2 + key.2 + out.2 + 6 * field)

omit [Fintype V] in
@[simp] theorem insertRowsRun_result (field : ℕ) (index : V ≃ Fin n) (trie : EncodedRowTrie)
    (rows : List (Finset V × List (Demand V k))) :
    (insertRowsRun field index trie rows).1 = EncodedTable.insertRows index trie rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih => rcases row with ⟨U, ds⟩; simp [insertRowsRun, EncodedTable.insertRows, ih, keyRun_result]

theorem insertRowsRun_work (field : ℕ) (index : V ≃ Fin n) (trie : EncodedRowTrie)
    (rows : List (Finset V × List (Demand V k))) {width : ℕ}
    (h : ∀ row ∈ rows, row.2.length ≤ width) :
    (insertRowsRun field index trie rows).2 ≤ rows.length *
      (keyBudget field n k width + (n + k * n * n + 1) * (8 * field) + 6 * field) + field := by
  induction rows with
  | nil => simp [insertRowsRun]
  | cons row rows ih =>
    rcases row with ⟨U, ds⟩
    have hRow := keyRun_work field index U ds (h (U, ds) (by simp))
    have hTail := ih (fun row hm => h row (by simp [hm]))
    simp only [insertRowsRun, insertRun_work, keyRun_result, EncodedTable.key,
      EncodedFactors.length_rowKey, List.length_cons]
    rw [Nat.succ_mul rows.length (keyBudget field n k width + (n + k * n * n + 1) * (8 * field) + 6 * field)]
    omega

end DSPP.Sparse.Structural
