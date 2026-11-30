import DSPP.Logarithmic.RecordTrace

namespace DSPP.Logarithmic

namespace Sweep

variable {V : Type*} [DecidableEq V] {p : Nat}
variable (E : Fin p → V → V → Bool) (a b : Fin p → V)

/-- Replay the scan with the same live histories. Each stage charges its proposed
moves and the deduplication scans on the batch produced at that stage. -/
def trace (scan : List V) (states : List (History p V)) : List (History p V) × Nat :=
  match scan with
  | [] => (states, states.length * p)
  | v :: vs =>
    let batch := states.flatMap (moves E a b v)
    let kept := dedupTrace key batch
    let rest := trace vs kept.1
    (rest.1, 1 + states.length * (p + 1) + kept.2 + rest.2)

theorem trace_result (scan : List V) (states : List (History p V)) :
    (trace E a b scan states).1 = sweepFrom E a b scan states := by
  induction scan generalizing states with
  | nil => rfl
  | cons v vs ih =>
    simpa only [trace, sweepFrom, step, dedupTrace_result] using ih (step E a b v states)

theorem trace_visits (scan : List V) (states : List (History p V)) :
    (trace E a b scan states).2 ≤ iterationsFrom E a b scan states := by
  induction scan generalizing states with
  | nil => exact le_rfl
  | cons v vs ih =>
    simp only [trace, iterationsFrom, dedupTrace_result, step]
    exact Nat.add_le_add (Nat.add_le_add_left (dedupTrace_visits _ _) _) (ih _)

end Sweep

namespace TableInput

variable {V : Type*} [Fintype V] [DecidableEq V] {k : Nat} {G : Instance V k}

/-- The class test and ordered scan are those used by `leaf`. Replays include
the class check on rejection and the final test on the retained histories. -/
def leafTrace (input : TableInput G) (U : Finset V) :
    List (Demand V k) → Option (TableWitness V k) × Nat
  | [] => (some (fun _ => []), 0)
  | d :: ds =>
    let demands := d :: ds
    let atIndex : Fin demands.length → Demand V k := fun i => demands[i]
    if demands.all (fun r => input.same d.2.1 r.2.1 && input.same d.2.1 r.2.2) then
      let sweep := Sweep.trace (fun j => input.edge (atIndex j).1)
        (fun j => (atIndex j).2.1) (fun j => (atIndex j).2.2)
        (input.classScan U d.2.1) [fun _ => []]
      let finished := (sweep.1.find? (Sweep.finished (fun j => (atIndex j).2.2))).map
        (fun h j => (h j).reverse)
      (finished.map (pathsByDemand demands), Fintype.card V + sweep.2)
    else (none, 1)

theorem leafTrace_result (input : TableInput G) (U : Finset V) (ds : List (Demand V k)) :
    (input.leafTrace U ds).1 = input.leaf U ds := by
  cases ds with
  | nil => rfl
  | cons d ds =>
    simp only [leafTrace, leaf]
    split <;> simp [Sweep.trace_result, Sweep.solve]

theorem leafTrace_visits [NeZero k] (input : TableInput G) (U : Finset V) {W : Nat}
    {ds : List (Demand V k)} (hds : ds.length ≤ W) :
    let n := Fintype.card V
    let S := endpointBudget k n W
    (input.leafTrace U ds).2 ≤
      n + (n * (1 + S * (W + 1) + (S * (W + 1)) ^ 2) + S * W) := by
  cases ds with
  | nil => exact Nat.zero_le _
  | cons d ds =>
    simp only [leafTrace]
    split
    · apply Nat.add_le_add_left
      exact (Sweep.trace_visits _ _ _ _ _).trans
        (leaf_scan_iterations input hds U d.2.1 _ _ _)
    · have hV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨d.2.1⟩
      exact hV.trans (Nat.le_add_right _ _)

end TableInput

variable {V : Type*} [Fintype V] [DecidableEq V] {k : Nat} {G : Instance V k}

def entryTrace (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (rows : List (TableRow V k)) (U : Finset V) (ds : List (Demand V k)) :
    Option (TableWitness V k) × Nat :=
  let leaf := input.leafTrace U ds
  match leaf.1 with
  | some R => (some R, leaf.2)
  | none =>
    let split := countedSplits input W cells rows U ds
    (split.1, leaf.2 + tupleRecords (taggedAlphabet input ds) (2 * W) + split.2)

theorem entryTrace_result (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (rows : List (TableRow V k)) (U : Finset V) (ds : List (Demand V k)) :
    (entryTrace input W cells rows U ds).1 = evaluateEntry input W cells (readRows rows) U ds := by
  unfold entryTrace
  dsimp only
  rw [TableInput.leafTrace_result]
  split
  · simp [evaluateEntry, *]
  · exact countedSplits_result input W cells rows U ds (by assumption)

theorem entryTrace_visits [NeZero k] (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (rows : List (TableRow V k)) (U : Finset V) {ds : List (Demand V k)}
    (hds : ds.length ≤ W) (hr : rows.length ≤ cells.length * endpointBudget k (Fintype.card V) W) :
    (entryTrace input W cells rows U ds).2 ≤ entrySlots input W cells ds := by
  have hleaf := input.leafTrace_visits U hds
  unfold entryTrace entrySlots
  dsimp only
  split
  · exact hleaf.trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))
  · apply Nat.add_le_add (Nat.add_le_add_right hleaf _)
    refine (countedSplits_work input W cells rows U ds).trans ?_
    unfold splitSlots
    gcongr

private def filterTrace {α β : Type*} (run : α → Option β × Nat) :
    List α → List β × Nat
  | [] => ([], 0)
  | x :: xs =>
    let here := run x
    let rest := filterTrace run xs
    ((here.1.toList) ++ rest.1, here.2 + rest.2)

private theorem filterTrace_result {α β : Type*} (run : α → Option β × Nat) (xs : List α) :
    (filterTrace run xs).1 = xs.filterMap (fun x => (run x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases he : (run x).1 <;> simp [filterTrace, ih, he]

private theorem filterTrace_visits {α β : Type*} (run : α → Option β × Nat) (xs : List α)
    (budget : α → Nat) (h : ∀ x ∈ xs, (run x).2 ≤ budget x) :
    (filterTrace run xs).2 ≤ (xs.map budget).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa only [filterTrace, List.map_cons, List.sum_cons] using
      Nat.add_le_add (h x (by simp)) (ih fun x hx => h x (by simp [hx]))

private def demandTrace (input : TableInput G) (W : Nat) (U : Finset V) :
    List (List (Demand V k)) × Nat :=
  let raw := tuplesWithWork input.alphabet W
  let candidates := raw.1.filter fun ds =>
    decide ds.Nodup && ds.all fun d => decide (d.2.1 ∈ U ∧ d.2.2 ∈ U)
  let kept := dedupTrace List.toFinset candidates
  (kept.1, raw.2.2 + raw.2.1 + kept.2)

private theorem demandTrace_result (input : TableInput G) (W : Nat) (U : Finset V) :
    (demandTrace input W U).1 = demandLists input W U := by
  simp only [demandTrace, tuplesWithWork_eq, dedupTrace_result, demandLists]

private theorem demandTrace_visits (input : TableInput G) (W : Nat) (U : Finset V) :
    (demandTrace input W U).2 ≤ tupleRecords input.alphabet W +
      (boundedTuples input.alphabet W).length + (boundedTuples input.alphabet W).length ^ 2 := by
  simp only [demandTrace, tuplesWithWork_eq]
  apply Nat.add_le_add_left
  exact (dedupTrace_visits _ _).trans
    ((dedupProbes_le _ _).trans (Nat.pow_le_pow_left (List.length_filter_le _ _) 2))

def cellTrace (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (rows : List (TableRow V k)) (U : Finset V) : List (TableRow V k) × Nat :=
  let demands := demandTrace input W U
  let entries := filterTrace (fun ds =>
    let entry := entryTrace input W cells rows U ds
    (entry.1.map fun R => ⟨U, ds.toFinset, storePaths ds R⟩, entry.2)) demands.1
  (entries.1, demands.2 + entries.2)

theorem cellTrace_result (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (rows : List (TableRow V k)) (U : Finset V) :
    (cellTrace input W cells rows U).1 = evaluateCell input W cells (readRows rows) U := by
  simp only [cellTrace, demandTrace_result, filterTrace_result, entryTrace_result, evaluateCell]

theorem cellTrace_visits [NeZero k] (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (rows : List (TableRow V k)) (U : Finset V)
    (hr : rows.length ≤ cells.length * endpointBudget k (Fintype.card V) W) :
    (cellTrace input W cells rows U).2 ≤ cellSlots input W cells U := by
  unfold cellTrace cellSlots
  simp only [demandTrace_result]
  apply Nat.add_le_add (demandTrace_visits input W U)
  apply filterTrace_visits
  intro ds hm
  exact entryTrace_visits input W cells rows U (demandLists_spec input hm).2.1 hr

private def flatTrace {α β : Type*} (run : α → List β × Nat) : List α → List β × Nat
  | [] => ([], 0)
  | x :: xs =>
    let here := run x
    let rest := flatTrace run xs
    (here.1 ++ rest.1, here.2 + rest.2)

private theorem flatTrace_result {α β : Type*} (run : α → List β × Nat) (xs : List α) :
    (flatTrace run xs).1 = xs.flatMap (fun x => (run x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [flatTrace, List.flatMap_cons, ih]

private theorem flatTrace_visits {α β : Type*} (run : α → List β × Nat) (xs : List α)
    (budget : α → Nat) (h : ∀ x ∈ xs, (run x).2 ≤ budget x) :
    (flatTrace run xs).2 ≤ (xs.map budget).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simpa only [flatTrace, List.map_cons, List.sum_cons] using
      Nat.add_le_add (h x (by simp)) (ih fun x hx => h x (by simp [hx]))

/-- Replay the increasing-cardinality evaluator, retaining the actual rows from
the previous pass. Count its row copies and the scans that schedule cells. -/
def earlierTrace (input : TableInput G) (W : Nat) (cells : List (Finset V)) :
    Nat → List (TableRow V k) × Nat
  | 0 => ([], 0)
  | stage + 1 =>
    let old := earlierTrace input W cells stage
    let run := flatTrace (cellTrace input W cells old.1) (cells.filter fun U => decide (U.card = stage))
    (old.1 ++ run.1, old.2 + cells.length + old.1.length + run.2)

theorem earlierTrace_result (input : TableInput G) (W : Nat) (cells : List (Finset V)) (stage : Nat) :
    (earlierTrace input W cells stage).1 = earlier input W cells stage := by
  induction stage with
  | zero => rfl
  | succ stage ih => simp only [earlierTrace, earlier, ih, flatTrace_result, cellTrace_result]

theorem earlierTrace_visits [NeZero k] (input : TableInput G) (W : Nat)
    (cells : List (Finset V)) (stage : Nat) :
    let S := endpointBudget k (Fintype.card V) W
    (earlierTrace input W cells stage).2 ≤ stage * cells.length * (S + 1) +
      (∑ r ∈ Finset.range stage,
        (((cells.filter fun U => decide (U.card = r)).map (cellSlots input W cells)).sum)) := by
  let S := endpointBudget k (Fintype.card V) W
  change _ ≤ stage * cells.length * (S + 1) + _
  induction stage with
  | zero => simp [earlierTrace]
  | succ stage ih =>
    simp only [earlierTrace, earlierTrace_result, Finset.sum_range_succ]
    have hr := earlier_length_le input W cells stage
    have hf := flatTrace_visits (cellTrace input W cells (earlier input W cells stage))
      (cells.filter fun U => decide (U.card = stage)) (cellSlots input W cells)
      (fun U _ => cellTrace_visits input W cells _ U hr)
    rw [Nat.succ_mul, Nat.add_mul, Nat.mul_add cells.length, Nat.mul_one]
    dsimp only [S] at ih ⊢
    omega

/-- The root query uses the rows produced by the replay. The reported visits
include a full scan of their keys, even if the requested row is found early. -/
def tableTraceAt (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (s t : Fin k → V) : Option (Fin k → List V) × Nat :=
  let table := earlierTrace input W cells (input.vertices.length + 1)
  let roots := ((List.finRange k).map fun i => (i, s i, t i)).toFinset
  ((readRows table.1 Finset.univ roots).map (fun R i => R (i, s i, t i)), table.2 + table.1.length)

theorem tableTraceAt_result (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (s t : Fin k → V) : (tableTraceAt input W cells s t).1 = solveTableAt input W cells s t := by
  simp only [tableTraceAt, earlierTrace_result, solveTableAt]

theorem tableTraceAt_visits [NeZero k] (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (s t : Fin k → V) : (tableTraceAt input W cells s t).2 ≤ tableSlots input W cells := by
  simp only [tableTraceAt, input.length_vertices, earlierTrace_result, tableSlots]
  exact Nat.add_le_add (earlierTrace_visits input W cells _) (earlier_length_le input W cells _)

private theorem rowProbeFactor_mono (n : Nat) {a b : Nat} (h : a ≤ b) :
    rowProbeFactor n a ≤ rowProbeFactor n b := by
  unfold rowProbeFactor
  dsimp only
  gcongr

private theorem le_mul_factor (a f : Nat) (hf : 1 ≤ f) : a ≤ a * f := by
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left a hf

private def recordEntryTrace (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (rows : List (TableRow V k)) (U : Finset V) (ds : List (Demand V k)) :
    Option (TableWitness V k) × Nat :=
  let leaf := input.leafTrace U ds
  match leaf.1 with
  | some R => (some R, leaf.2)
  | none =>
    let split := countedRecordSplits input W cells rows U ds
    (split.1, leaf.2 + split.2)

private theorem recordEntryTrace_result (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (rows : List (TableRow V k)) (U : Finset V) (ds : List (Demand V k)) :
    (recordEntryTrace input W cells rows U ds).1 =
      evaluateEntry input W cells (readRows rows) U ds := by
  unfold recordEntryTrace
  dsimp only
  rw [TableInput.leafTrace_result]
  split
  · simp [evaluateEntry, *]
  · exact countedRecordSplits_result input W cells rows U ds (by assumption)

private theorem recordEntryTrace_visits [NeZero k] (input : TableInput G) (W : Nat)
    (cells : List (Finset V)) (rows : List (TableRow V k)) (U : Finset V) {ds : List (Demand V k)}
    (hds : ds.length ≤ W) (hr : rows.length ≤ cells.length * endpointBudget k (Fintype.card V) W)
    (hrows : ∀ row ∈ rows, row.demands.card ≤ W) :
    (recordEntryTrace input W cells rows U ds).2 ≤
      entrySlots input W cells ds * rowProbeFactor (Fintype.card V) (max W k) := by
  let n := Fintype.card V
  let f := rowProbeFactor n (max W k)
  have hf := rowProbeFactor_pos n (max W k)
  have hf' : rowProbeFactor n W ≤ f := rowProbeFactor_mono n (le_max_left ..)
  have hleaf := input.leafTrace_visits U hds
  unfold recordEntryTrace entrySlots
  dsimp only
  split
  · exact hleaf.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
      (le_mul_factor _ f hf)))
  · have hs := countedRecordSplits_work input W cells rows hrows U hds
    have hsplit : splitSlots cells.length (rows.length * rowProbeFactor n W)
          (boundedTuples (taggedAlphabet input ds) (2 * W)).length ≤
        splitSlots cells.length (cells.length * endpointBudget k n W)
          (boundedTuples (taggedAlphabet input ds) (2 * W)).length * f := by
      apply le_trans _ (splitSlots_refine _ _ _ _ hf)
      unfold splitSlots
      gcongr
    rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc]
    apply Nat.add_le_add (hleaf.trans (le_mul_factor _ f hf))
    exact hs.trans (Nat.add_le_add (le_mul_factor _ f hf) hsplit)

private def recordCellTrace (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (rows : List (TableRow V k)) (U : Finset V) : List (TableRow V k) × Nat :=
  let demands := demandTrace input W U
  let entries := filterTrace (fun ds =>
    let entry := recordEntryTrace input W cells rows U ds
    (entry.1.map fun R => ⟨U, ds.toFinset, storePaths ds R⟩, entry.2)) demands.1
  (entries.1, demands.2 + entries.2)

private theorem recordCellTrace_result (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (rows : List (TableRow V k)) (U : Finset V) :
    (recordCellTrace input W cells rows U).1 = evaluateCell input W cells (readRows rows) U := by
  simp only [recordCellTrace, demandTrace_result, filterTrace_result, recordEntryTrace_result, evaluateCell]

private theorem sum_map_mul_right {α : Type*} (xs : List α) (w : α → Nat) (f : Nat) :
    (xs.map (fun x => w x * f)).sum = (xs.map w).sum * f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.add_mul, ih]

private theorem recordCellTrace_visits [NeZero k] (input : TableInput G) (W : Nat)
    (cells : List (Finset V)) (rows : List (TableRow V k)) (U : Finset V)
    (hr : rows.length ≤ cells.length * endpointBudget k (Fintype.card V) W)
    (hrows : ∀ row ∈ rows, row.demands.card ≤ W) :
    (recordCellTrace input W cells rows U).2 ≤
      cellSlots input W cells U * rowProbeFactor (Fintype.card V) (max W k) := by
  let f := rowProbeFactor (Fintype.card V) (max W k)
  have hf := rowProbeFactor_pos (Fintype.card V) (max W k)
  unfold recordCellTrace cellSlots
  simp only [demandTrace_result]
  rw [Nat.add_mul, ← sum_map_mul_right]
  apply Nat.add_le_add ((demandTrace_visits input W U).trans (le_mul_factor _ f hf))
  apply filterTrace_visits
  intro ds hm
  exact recordEntryTrace_visits input W cells rows U (demandLists_spec input hm).2.1 hr hrows

private def recordEarlierTrace (input : TableInput G) (W : Nat) (cells : List (Finset V)) :
    Nat → List (TableRow V k) × Nat
  | 0 => ([], 0)
  | stage + 1 =>
    let old := recordEarlierTrace input W cells stage
    let run := flatTrace (recordCellTrace input W cells old.1)
      (cells.filter fun U => decide (U.card = stage))
    (old.1 ++ run.1, old.2 + cells.length + old.1.length + run.2)

private theorem recordEarlierTrace_result (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (stage : Nat) :
    (recordEarlierTrace input W cells stage).1 = earlier input W cells stage := by
  induction stage with
  | zero => rfl
  | succ stage ih => simp only [recordEarlierTrace, earlier, ih, flatTrace_result, recordCellTrace_result]

private theorem recordEarlierTrace_visits [NeZero k] (input : TableInput G) (W : Nat)
    (cells : List (Finset V)) (stage : Nat) :
    let n := Fintype.card V
    let S := endpointBudget k n W
    let f := rowProbeFactor n (max W k)
    (recordEarlierTrace input W cells stage).2 ≤
      (stage * cells.length * (S + 1) +
        (∑ r ∈ Finset.range stage,
          (((cells.filter fun U => decide (U.card = r)).map (cellSlots input W cells)).sum))) * f := by
  let n := Fintype.card V
  let S := endpointBudget k n W
  let f := rowProbeFactor n (max W k)
  change _ ≤ (stage * cells.length * (S + 1) + _) * f
  induction stage with
  | zero => simp [recordEarlierTrace]
  | succ stage ih =>
    simp only [recordEarlierTrace, recordEarlierTrace_result, Finset.sum_range_succ]
    have hr := earlier_length_le input W cells stage
    have hrows := earlier_row_demands_le input W cells stage
    have hf := flatTrace_visits (recordCellTrace input W cells (earlier input W cells stage))
      (cells.filter fun U => decide (U.card = stage)) (fun U => cellSlots input W cells U * f)
      (fun U _ => recordCellTrace_visits input W cells _ U hr hrows)
    rw [sum_map_mul_right] at hf
    have hcopy : cells.length + (earlier input W cells stage).length ≤ cells.length * (S + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm cells.length]
      exact Nat.add_le_add_right hr _
    have hsched := hcopy.trans (le_mul_factor _ f (rowProbeFactor_pos n (max W k)))
    let prior := ∑ r ∈ Finset.range stage,
      (((cells.filter fun U => decide (U.card = r)).map (cellSlots input W cells)).sum)
    let bucket := (((cells.filter fun U => decide (U.card = stage)).map (cellSlots input W cells)).sum)
    change (recordEarlierTrace input W cells stage).2 ≤ (stage * cells.length * (S + 1) + prior) * f at ih
    change _ ≤ ((stage + 1) * cells.length * (S + 1) + (prior + bucket)) * f
    change _ ≤ bucket * f at hf
    calc
      _ ≤ (stage * cells.length * (S + 1) + prior) * f + cells.length * (S + 1) * f +
          bucket * f := by omega
      _ = _ := by ring

/-- Run the cardinality passes and perform the root query using the same
record probes as the child queries. -/
def tableRecordTraceAt (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (s t : Fin k → V) : Option (Fin k → List V) × Nat :=
  let old := recordEarlierTrace input W cells (input.vertices.length + 1)
  let roots := ((List.finRange k).map fun i => (i, s i, t i)).toFinset
  let root := rowRecordTrace Finset.univ roots old.1
  (root.1.map (fun R i => R (i, s i, t i)), old.2 + root.2)

theorem tableRecordTraceAt_result (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (s t : Fin k → V) : (tableRecordTraceAt input W cells s t).1 = solveTableAt input W cells s t := by
  simp only [tableRecordTraceAt, recordEarlierTrace_result, rowRecordTrace_result, solveTableAt]

theorem tableRecordTraceAt_visits [NeZero k] (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (s t : Fin k → V) : (tableRecordTraceAt input W cells s t).2 ≤
      tableSlots input W cells * rowProbeFactor (Fintype.card V) (max W k) := by
  simp only [tableRecordTraceAt, input.length_vertices, recordEarlierTrace_result, tableSlots]
  rw [Nat.add_mul]
  apply Nat.add_le_add (recordEarlierTrace_visits input W cells (Fintype.card V + 1))
  let rows := earlier input W cells (Fintype.card V + 1)
  let roots := ((List.finRange k).map fun i => (i, s i, t i)).toFinset
  let D := max W k * (2 * max W k + 1)
  have hD : max W k ≤ D := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hk : roots.card ≤ k := by
    exact (List.toFinset_card_le (l := (List.finRange k).map fun i => (i, s i, t i))).trans
      (by simp)
  have hrows (row : TableRow V k) (hm : row ∈ rows) :
      row.cell.card ≤ Fintype.card V ∧ row.demands.card ≤ D :=
    ⟨Finset.card_le_univ _, (earlier_row_demands_le input W cells _ row hm).trans
      ((le_max_left ..).trans hD)⟩
  exact (rowRecordTrace_visits Finset.univ roots rows (Finset.card_le_univ _)
    (hk.trans ((le_max_right ..).trans hD)) hrows).trans
      (Nat.mul_le_mul_right _ (earlier_length_le input W cells _))

end DSPP.Logarithmic
