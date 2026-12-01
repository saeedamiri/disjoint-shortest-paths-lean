import DSPP.Sparse.SolverStructuralSplits

namespace DSPP.Sparse.Structural

open Instance Logarithmic EncodedTable

variable {α : Type*}

def flattenRun (field : ℕ) : List (List α) → Run (List α)
  | [] => ([], field)
  | a :: as =>
    let tail := flattenRun field as
    (a ++ tail.1, tail.2 + 5 * field * (a.length + 1))

@[simp] theorem flattenRun_result (field : ℕ) (as : List (List α)) :
    (flattenRun field as).1 = as.flatten := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [flattenRun, ih, List.flatten_cons]

theorem flattenRun_work (field len : ℕ) (as : List (List α)) (h : ∀ a ∈ as, a.length ≤ len) :
    (flattenRun field as).2 ≤ as.length * (5 * field * (len + 1)) + field := by
  induction as with
  | nil => simp [flattenRun]
  | cons a as ih =>
    have ht := ih (fun xs hs => h xs (by simp [hs]))
    have ha := Nat.mul_le_mul_left (5 * field) (Nat.add_le_add_right (h a (by simp)) 1)
    simp only [flattenRun, List.length_cons]
    rw [Nat.succ_mul as.length (5 * field * (len + 1))]
    omega

variable {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} {G : Instance V k}

abbrev EntryRun (V : Type*) (k : ℕ) :=
  EncodedRowTrie → Finset V → List (Finset (Finset V)) → List (Demand V k) → Run Bool

private def rowsForCellRun (field : ℕ) (input : TableInput G) (T : Comparisons V k)
    (width : ℕ) (entry : EntryRun V k) (trie : EncodedRowTrie) (U : Finset V) :
    Run (List (Finset V × List (Demand V k))) :=
  let splits := orderedSplitsRun field input T U
  let rows := demandListsRun field width input U
  let hits := filterRun field (entry trie U splits.1) rows.1
  let keyed := mapRun field (fun ds => ((U, ds), 4 * field)) hits.1
  (keyed.1, splits.2 + rows.2 + hits.2 + keyed.2)

private theorem rowsForCellRun_result (field : ℕ) (input : TableInput G) (T : Comparisons V k)
    (width : ℕ) (entry : EntryRun V k) (trie : EncodedRowTrie) (U : Finset V) :
    (rowsForCellRun field input T width entry trie U).1 =
      ((demandLists input width U).filter fun ds => (entry trie U (orderedSplits input T U) ds).1).map
        (fun ds => (U, ds)) := by
  simp only [rowsForCellRun, mapRun_result, filterRun_result, orderedSplitsRun_result, demandListsRun_result]

/-- Allocate the selected cell list, enumerate ordered splits and row keys
    for each cell, and copy accepted row references into stage order. -/
def stageRowsRun (field : ℕ) (input : TableInput G) (T : Comparisons V k) (width : ℕ)
    (entry : EntryRun V k) (cells : List (Finset V)) (trie : EncodedRowTrie) (m : ℕ) :
    Run (List (Finset V × List (Demand V k))) :=
  let selected := filterRun field (fun U => (decide (U.card = m), 8 * field * (U.card + 1))) cells
  let rows := mapRun field (rowsForCellRun field input T width entry trie) selected.1
  let out := flattenRun field rows.1
  (out.1, selected.2 + rows.2 + out.2)

theorem stageRowsRun_result_ordered (M : CountingMachine) (level : Option ℕ) (field : ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k) (width sparseLimit : ℕ)
    (entry : EntryRun V k) (h : ∀ trie U ds,
      (entry trie U (orderedSplits input T U) ds).1 =
        entryOn M level input index width sparseLimit trie U (orderedSplits input T U) ds)
    (cells : List (Finset V)) (trie : EncodedRowTrie) (m : ℕ) :
    (stageRowsRun field input T width entry cells trie m).1 =
      stageRows M level input index T width sparseLimit cells trie m := by
  simp only [stageRowsRun, flattenRun_result, filterRun_result, mapRun_result, rowsForCellRun_result,
    h, stageRows, List.flatMap_def]

/-- Replay exactly the stage construction and persistent key insertion. The
    row-entry evaluator is supplied with its own operation measure. -/
def stagesOnRun (field : ℕ) (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k)
    (width : ℕ) (entry : EntryRun V k) (cells : List (Finset V)) : ℕ → Run EncodedRowTrie
  | 0 => (.empty, field)
  | m + 1 =>
    let prev := stagesOnRun field input index T width entry cells m
    let rows := stageRowsRun field input T width entry cells prev.1 m
    let out := insertRowsRun field index prev.1 rows.1
    (out.1, prev.2 + rows.2 + out.2 + 8 * field)

theorem stagesOnRun_result_ordered (M : CountingMachine) (level : Option ℕ) (field : ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k) (width sparseLimit : ℕ)
    (entry : EntryRun V k) (h : ∀ trie U ds,
      (entry trie U (orderedSplits input T U) ds).1 =
        entryOn M level input index width sparseLimit trie U (orderedSplits input T U) ds)
    (cells : List (Finset V)) (m : ℕ) :
    (stagesOnRun field input index T width entry cells m).1 =
      stagesOn M level input index T width sparseLimit cells m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [stagesOnRun, stagesOn, ih, insertRowsRun_result,
      stageRowsRun_result_ordered M level field input index T width sparseLimit entry h]

def stagesRun (field : ℕ) (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k)
    (width : ℕ) (entry : EntryRun V k) (m : ℕ) : Run EncodedRowTrie :=
  let cells := orderedCellsRun field input T
  let out := stagesOnRun field input index T width entry cells.1 m
  (out.1, cells.2 + out.2 + 3 * field)

theorem stagesRun_result_ordered (M : CountingMachine) (level : Option ℕ) (field : ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k) (width sparseLimit : ℕ)
    (entry : EntryRun V k) (h : ∀ trie U ds,
      (entry trie U (orderedSplits input T U) ds).1 =
        entryOn M level input index width sparseLimit trie U (orderedSplits input T U) ds)
    (m : ℕ) : (stagesRun field input index T width entry m).1 =
      stages M level input index T width sparseLimit m := by
  simp only [stagesRun, stagesOnRun_result_ordered M level field input index T width sparseLimit entry h,
    orderedCellsRun_result, stages]

theorem stagesRun_result (M : CountingMachine) (level : Option ℕ) (field : ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k) (width sparseLimit : ℕ)
    (entry : EntryRun V k) (h : ∀ trie U splits ds,
      (entry trie U splits ds).1 = entryOn M level input index width sparseLimit trie U splits ds)
    (m : ℕ) : (stagesRun field input index T width entry m).1 =
      stages M level input index T width sparseLimit m :=
  stagesRun_result_ordered M level field input index T width sparseLimit entry
    (fun trie U ds => h trie U (orderedSplits input T U) ds) m

def rowsPerCell (N k width : ℕ) : ℕ := (k * N ^ 2 + 1) ^ width

private theorem rowsForCellRun_length (field : ℕ) (input : TableInput G) (T : Comparisons V k)
    (width : ℕ) (entry : EntryRun V k) (trie : EncodedRowTrie) (U : Finset V) :
    (rowsForCellRun field input T width entry trie U).1.length ≤ rowsPerCell (Fintype.card V) k width := by
  rw [rowsForCellRun_result, List.length_map]
  exact (List.length_filter_le _ _).trans (entry_slots input width U)

def cellRowBudget (field N k width cap : ℕ) : ℕ :=
  let r := rowsPerCell N k width
  orderedSplitsBudget field N k + demandListsBudget field N k width +
    (r * (cap + 6 * field) + field) + (r * (4 * field + 5 * field) + field)

private theorem rowsForCellRun_work (field : ℕ) (input : TableInput G) (T : Comparisons V k)
    (width cap : ℕ) (entry : EntryRun V k) (trie : EncodedRowTrie) (U : Finset V)
    (h : ∀ ds ∈ demandLists input width U,
      (entry trie U (orderedSplits input T U) ds).2 ≤ cap) :
    (rowsForCellRun field input T width entry trie U).2 ≤ cellRowBudget field (Fintype.card V) k width cap := by
  let splits := orderedSplitsRun field input T U
  let rows := demandListsRun field width input U
  let hits := filterRun field (entry trie U splits.1) rows.1
  have hRows : rows.1.length ≤ rowsPerCell (Fintype.card V) k width := by
    rw [demandListsRun_result]
    exact entry_slots input width U
  have hHits : hits.1.length ≤ rowsPerCell (Fintype.card V) k width := by
    simp only [hits, filterRun_result]
    exact (List.length_filter_le _ _).trans hRows
  have hf := (filterRun_work field cap (entry trie U splits.1) rows.1 (fun ds hm => by
    rw [orderedSplitsRun_result]
    exact h ds (demandListsRun_result field width input U ▸ hm))).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hRows) _)
  have hm := (mapRun_work field (4 * field) (fun ds => ((U, ds), 4 * field)) hits.1
    (fun _ _ => le_rfl)).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hHits) _)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (orderedSplitsRun_work field input T U)
    (demandListsRun_work field width input U)) hf) hm

private theorem flatten_length_bound (xs : List (List α)) (len : ℕ) (h : ∀ a ∈ xs, a.length ≤ len) :
    xs.flatten.length ≤ xs.length * len := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ht := ih (fun as ha => h as (by simp [ha]))
    have ha := h a (by simp)
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [Nat.succ_mul xs.length len]
    omega

private theorem stageRowsRun_length (field : ℕ) (input : TableInput G) (T : Comparisons V k) (width : ℕ)
    (entry : EntryRun V k) (cells : List (Finset V)) (trie : EncodedRowTrie) (m : ℕ) :
    (stageRowsRun field input T width entry cells trie m).1.length ≤ cells.length * rowsPerCell (Fintype.card V) k width := by
  simp only [stageRowsRun, flattenRun_result, mapRun_result, filterRun_result]
  refine (flatten_length_bound _ (rowsPerCell (Fintype.card V) k width) ?_).trans ?_
  · intro rows h
    obtain ⟨U, _, rfl⟩ := List.mem_map.mp h
    exact rowsForCellRun_length field input T width entry trie U
  · rw [List.length_map]
    exact Nat.mul_le_mul_right _ (List.length_filter_le _ _)

private theorem stageRowsRun_width (field : ℕ) (input : TableInput G) (T : Comparisons V k) (width : ℕ)
    (entry : EntryRun V k) (cells : List (Finset V)) (trie : EncodedRowTrie) (m : ℕ)
    (row : Finset V × List (Demand V k)) (h : row ∈ (stageRowsRun field input T width entry cells trie m).1) :
    row.2.length ≤ width := by
  simp only [stageRowsRun, flattenRun_result, List.mem_flatten, mapRun_result, filterRun_result] at h
  obtain ⟨rows, hrows, hrow⟩ := h
  obtain ⟨U, _, rfl⟩ := List.mem_map.mp hrows
  rw [rowsForCellRun_result] at hrow
  obtain ⟨ds, hds, rfl⟩ := List.mem_map.mp hrow
  exact (demandLists_spec input (List.mem_filter.mp hds).1).2.1

def stageRowsBudget (field N k width count cap : ℕ) : ℕ :=
  (count * (8 * field * (N + 1) + 6 * field) + field) +
    (count * (cellRowBudget field N k width cap + 5 * field) + field) +
    (count * (5 * field * (rowsPerCell N k width + 1)) + field)

theorem stageRowsRun_work (field : ℕ) (input : TableInput G) (T : Comparisons V k) (width : ℕ)
    (entry : EntryRun V k) (cells : List (Finset V)) (trie : EncodedRowTrie) (m cap : ℕ)
    (h : ∀ U ∈ cells, U.card = m → ∀ ds ∈ demandLists input width U,
      (entry trie U (orderedSplits input T U) ds).2 ≤ cap) :
    (stageRowsRun field input T width entry cells trie m).2 ≤
      stageRowsBudget field (Fintype.card V) k width cells.length cap := by
  let pred (U : Finset V) := (decide (U.card = m), 8 * field * (U.card + 1))
  let selected := filterRun field pred cells
  let rows := mapRun field (rowsForCellRun field input T width entry trie) selected.1
  have hs : selected.1.length ≤ cells.length := by
    simp only [selected, filterRun_result]
    exact List.length_filter_le _ _
  have hr : rows.1.length ≤ cells.length := by simpa only [rows, mapRun_result, List.length_map] using hs
  have h₁ := filterRun_work field (8 * field * (Fintype.card V + 1)) pred cells
    (fun U _ => Nat.mul_le_mul_left _ (Nat.add_le_add_right (Finset.card_le_univ U) 1))
  have h₂ := (mapRun_work field _ (rowsForCellRun field input T width entry trie) selected.1 (fun U hU => by
    rw [filterRun_result] at hU
    obtain ⟨hm, hj⟩ := List.mem_filter.mp hU
    exact rowsForCellRun_work field input T width cap entry trie U (h U hm (of_decide_eq_true hj)))).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _)
  have h₃ := (flattenRun_work field (rowsPerCell (Fintype.card V) k width) rows.1 (fun rr hm => by
    simp only [rows, mapRun_result, List.mem_map] at hm
    obtain ⟨U, _, rfl⟩ := hm
    exact rowsForCellRun_length field input T width entry trie U)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hr) _)
  exact Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃

def stageBudget (field N k width count cap : ℕ) : ℕ :=
  stageRowsBudget field N k width count cap + count * rowsPerCell N k width *
    (keyBudget field N k width + (N + k * N * N + 1) * (8 * field) + 6 * field) + field + 8 * field

theorem stagesOnRun_work_prefix (field : ℕ) (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k)
    (width : ℕ) (entry : EntryRun V k) (cells : List (Finset V)) (m cap : ℕ)
    (h : ∀ j < m, ∀ U ∈ cells, U.card = j → ∀ ds ∈ demandLists input width U,
      (entry (stagesOnRun field input index T width entry cells j).1
        U (orderedSplits input T U) ds).2 ≤ cap) :
    (stagesOnRun field input index T width entry cells m).2 ≤
      m * stageBudget field n k width cells.length cap + field := by
  have hn : Fintype.card V = n := (Fintype.card_congr index).trans (Fintype.card_fin n)
  induction m with
  | zero => simp [stagesOnRun]
  | succ m ih =>
    let trie := (stagesOnRun field input index T width entry cells m).1
    let rows := stageRowsRun field input T width entry cells trie m
    have hPrev := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hRows := stageRowsRun_work field input T width entry cells trie m cap (h m (Nat.lt_succ_self m))
    have hLen := stageRowsRun_length field input T width entry cells trie m
    rw [hn] at hRows hLen
    have hInsert := (insertRowsRun_work field index trie rows.1
      (stageRowsRun_width field input T width entry cells trie m)).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hLen) _)
    simp only [stagesOnRun]
    rw [Nat.succ_mul m (stageBudget field n k width cells.length cap)]
    change (stagesOnRun field input index T width entry cells m).2 + rows.2 +
      (insertRowsRun field index trie rows.1).2 + 8 * field ≤ _
    change rows.2 ≤ stageRowsBudget field n k width cells.length cap at hRows
    have hStep : rows.2 + (insertRowsRun field index trie rows.1).2 + 8 * field ≤
        stageBudget field n k width cells.length cap := by
      unfold stageBudget
      omega
    calc
      _ = (stagesOnRun field input index T width entry cells m).2 +
          (rows.2 + (insertRowsRun field index trie rows.1).2 + 8 * field) := by ac_rfl
      _ ≤ _ := (Nat.add_le_add hPrev hStep).trans_eq (by ac_rfl)

def stagesBudget (field N k width m cap : ℕ) : ℕ :=
  orderedCellsBudget field N k +
    (m * stageBudget field N k width (rowSlots N k 0) cap + field) + 3 * field

theorem stagesBudget_entry (field N k width m cap : ℕ) :
    stagesBudget field N k width m cap = stagesBudget field N k width m 0 +
      m * rowSlots N k 0 * rowsPerCell N k width * cap := by
  simp only [stagesBudget, stageBudget, stageRowsBudget, cellRowBudget]
  ring

theorem stagesRun_work_prefix (field : ℕ) (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k)
    (width : ℕ) (entry : EntryRun V k) (m cap : ℕ)
    (h : ∀ j < m, ∀ U ∈ orderedCells input T, U.card = j → ∀ ds ∈ demandLists input width U,
      (entry (stagesRun field input index T width entry j).1 U (orderedSplits input T U) ds).2 ≤ cap) :
    (stagesRun field input index T width entry m).2 ≤ stagesBudget field n k width m cap := by
  let cells := orderedCellsRun field input T
  have hn : Fintype.card V = n := (Fintype.card_congr index).trans (Fintype.card_fin n)
  have hCells : cells.1.length ≤ rowSlots n k 0 := by
    rw [orderedCellsRun_result, orderedCells_length]
    have hc := cells_bound T
    rwa [cellDescription_card, hn, ← show rowSlots n k 0 =
      ((n + 2) ^ k) ^ 2 * (((n + 2) ^ k) ^ 2 + 1) by simp [rowSlots]] at hc
  have hStage : stageBudget field n k width cells.1.length cap ≤ stageBudget field n k width (rowSlots n k 0) cap := by
    unfold stageBudget stageRowsBudget
    gcongr
  have hBuild := (stagesOnRun_work_prefix field input index T width entry cells.1 m cap
    (fun j hj U hU => h j hj U (orderedCellsRun_result field input T ▸ hU))).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hStage) _)
  have hOrder := orderedCellsRun_work field input T
  rw [hn] at hOrder
  exact Nat.add_le_add_right (Nat.add_le_add hOrder hBuild) _

theorem stagesRun_work (field : ℕ) (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k)
    (width : ℕ) (entry : EntryRun V k) (m cap : ℕ)
    (h : ∀ trie U, U ∈ orderedCells input T → ∀ ds ∈ demandLists input width U,
      (entry trie U (orderedSplits input T U) ds).2 ≤ cap) :
    (stagesRun field input index T width entry m).2 ≤ stagesBudget field n k width m cap :=
  stagesRun_work_prefix field input index T width entry m cap (fun j _ U hU _ =>
    h (stagesRun field input index T width entry j).1 U hU)

theorem stagesRun_work_native (M : CountingMachine) (level : Option ℕ) (field : ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k) (width sparseLimit : ℕ)
    (entry : EntryRun V k) (hEntry : ∀ trie U ds,
      (entry trie U (orderedSplits input T U) ds).1 =
        entryOn M level input index width sparseLimit trie U (orderedSplits input T U) ds)
    (m cap : ℕ) (h : ∀ j < m, ∀ U ∈ orderedCells input T, U.card = j → ∀ ds ∈ demandLists input width U,
      (entry (stages M level input index T width sparseLimit j) U (orderedSplits input T U) ds).2 ≤ cap) :
    (stagesRun field input index T width entry m).2 ≤ stagesBudget field n k width m cap := by
  apply stagesRun_work_prefix
  intro j hj U hU hCard ds hds
  rw [stagesRun_result_ordered M level field input index T width sparseLimit entry hEntry]
  exact h j hj U hU hCard ds hds

section Checks

/-- Both witnesses for a repeated key are visited and the later witness wins. -/
private def repeatedKeys : List (Nat × Bool) := [(0, true), (1, true), (0, false)]

private def runRepeatedKeys (field : ℕ) : Run (List (Nat × Bool)) :=
  dedupRun field (fun a b => (decide (a.1 = b.1), field)) repeatedKeys

#guard (runRepeatedKeys 1).1 == [(1, true), (0, false)]
#guard (runRepeatedKeys 8).2 > 8 * repeatedKeys.length
#guard (tupleRun 8 ([0, 1] : List Nat) 2).1 == [[], [0], [0, 0], [0, 1], [1], [1, 0], [1, 1]]

end Checks

end DSPP.Sparse.Structural
