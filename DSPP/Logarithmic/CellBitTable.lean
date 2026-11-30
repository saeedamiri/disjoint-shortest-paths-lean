import DSPP.Logarithmic.IndexedRecordTrace
import DSPP.Logarithmic.CellBitRecovery

namespace DSPP.Logarithmic

variable {V : Type*} [Fintype V] [DecidableEq V] {k : Nat} {G : Instance V k}

/-- The number of stored vertex records in a row covers all its demand
paths together. In particular a row probe can return a reference to the
entire witness without allocating a fresh copy. -/
theorem earlier_path_volume [NeZero k] (input : TableInput G) (W : Nat)
    (cells : List (Finset V)) (stage : Nat) (r : TableRow V k)
    (hr : r ∈ earlier input W cells stage) :
    (r.demands.toList.flatMap r.paths).length ≤ r.cell.card := by
  apply stored_path_volume r.demands.nodup_toList
  simpa using earlier_sound input W cells stage r hr

/-- Field widths for the padded finite table interpreter. The mask and
demand records have separate control fields, and a stored path holds one
vertex and one link per node. -/
def cellMaskFields (n : Nat) : Nat := 2 * n + 2
def cellDemandFields (w : Nat) : Nat := 5 * w + 2
def cellPathsFields (n w : Nat) : Nat := 6 * w + 2 * n + 2

/-- Pad each table operation to the same number of field instructions.
The blocks cover tuple/addressing and alphabet visits, mask scans and
partition tests, sweep moves and history comparisons, chain validation
and extraction, and storage and lookup of vertex and demand records.
Scans over the exponential list of cells, rows or histories consume one
block per visited record. Only the small structures attached to a visit
are padded.

Each leaf class check receives a block even on rejection. A block covers
up to twice W coordinate class tests, including their eager index ranges
and reads of two prepared arrays of length k per test. The final sweep
tests budget a full index range for every retained history.
A child key has up to W * (2 * W + 1) demands. Its duplicate checks
are quadratic in that length. Witness joins dispatch each subpath by a
linear lookup over W demands and copy at most n vertex records in total.
Live histories share their lists by reference, and their keys compare
only the W last positions. -/
def cellTableBlockFields (n k w : Nat) : Nat :=
  let chain := w * (2 * w + 1)
  let mask := cellMaskFields n
  let demands := cellDemandFields w
  let paths := cellPathsFields n w
  100 * (1 + n + k + w + chain + mask + demands + paths) ^ 2

/-- Store ordered demand records and their vertex buffers once. Each
downstream lookup shares the resulting buffer. -/
def storePathsWithWork (field : Nat) (ds : List (Demand V k)) (R : TableWitness V k) :
    TableWitness V k × Nat :=
  let records := ds.map fun d => (d, R d)
  let read := fun d => ((records.find? fun rec => decide (rec.1 = d)).map Prod.snd).getD []
  (read, (6 * records.length + 2 * (records.flatMap Prod.snd).length + 2) * field)

omit [Fintype V] in
theorem storePathsWithWork_result (field : Nat) (ds : List (Demand V k)) (R : TableWitness V k) :
    (storePathsWithWork field ds R).1 = storePaths ds R := rfl

theorem storePathsWithWork_work (field : Nat) (ds : List (Demand V k)) (R : TableWitness V k)
    {U : Finset V} (hd : ds.Nodup) (hR : G.SemBy U ds.toFinset R) :
    (storePathsWithWork field ds R).2 ≤ cellPathsFields U.card ds.length * field := by
  simp only [storePathsWithWork, List.length_map, List.flatMap_map, cellPathsFields]
  have hv := stored_path_volume hd hR
  apply Nat.mul_le_mul_right
  simpa only using Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hv) (6 * ds.length)) 2

open Lean in
local macro:max "tableTraceDef%" n:ident : term =>
  pure (mkIdent (mkPrivateNameCore `DSPP.Logarithmic.TableTrace
    (`DSPP.Logarithmic ++ n.getId)))

private def entryWithBitWork (input : TableInput G) (W block field : Nat)
    (cells : List (Finset V)) (old : List (TableRow V k)) (U : Finset V)
    (ds : List (Demand V k)) : Option (TableRow V k) × Nat :=
  let entry := tableTraceDef% recordEntryTrace input W cells old U ds
  match entry.1 with
  | none => (none, entry.2 * block)
  | some R =>
    let stored := storePathsWithWork field ds R
    (some ⟨U, ds.toFinset, stored.1⟩, entry.2 * block + stored.2)

private def cellWithBitWork (input : TableInput G) (W block field : Nat)
    (cells : List (Finset V)) (old : List (TableRow V k)) (U : Finset V) :
    List (TableRow V k) × Nat :=
  let candidates := tableTraceDef% demandTrace input W U
  let computed := candidates.1.map (entryWithBitWork input W block field cells old U)
  (computed.filterMap Prod.fst, candidates.2 * block + (computed.map Prod.snd).sum)

private theorem cellWithBitWork_result (input : TableInput G) (W block field : Nat)
    (cells : List (Finset V)) (old : List (TableRow V k)) (U : Finset V) :
    (cellWithBitWork input W block field cells old U).1 =
      evaluateCell input W cells (readRows old) U := by
  have hr := tableTraceDef% demandTrace_result input W U
  simp only [cellWithBitWork, hr, List.filterMap_map, evaluateCell]
  congr 1
  funext ds
  have he := tableTraceDef% recordEntryTrace_result input W cells old U ds
  change (entryWithBitWork input W block field cells old U ds).1 = _
  unfold entryWithBitWork
  dsimp only
  rw [he]
  split <;> simp [*, storePathsWithWork_result]

private theorem cellWithBitWork_bound [NeZero k] (input : TableInput G) (W block field : Nat)
    (cells : List (Finset V)) (stage : Nat) (U : Finset V)
    (hblock : cellPathsFields (Fintype.card V) W * field ≤ block) :
    (cellWithBitWork input W block field cells (earlier input W cells stage) U).2 ≤
      cellSlots input W cells U *
        ((rowProbeFactor (Fintype.card V) (max W k) + 1) * block) := by
  let old := earlier input W cells stage
  let n := Fintype.card V
  let f := rowProbeFactor n (max W k)
  let raw := boundedTuples input.alphabet W
  let a := tupleRecords input.alphabet W + raw.length + raw.length ^ 2
  let ds := demandLists input W U
  let candidates := tableTraceDef% demandTrace input W U
  let run := entryWithBitWork input W block field cells old U
  have hc : candidates.1 = ds := tableTraceDef% demandTrace_result input W U
  have ha : candidates.2 ≤ a := tableTraceDef% demandTrace_visits input W U
  have hds : ds.length ≤ raw.length := (dedupOn_sublist _ _).length_le.trans
    (List.length_filter_le _ _)
  have hbound : ∀ l ∈ ds, (run l).2 ≤ entrySlots input W cells l * (f * block) + block := by
    intro l hl
    have hlen := (demandLists_spec input hl).2.1
    have hd := (demandLists_spec input hl).1
    have hv := tableTraceDef% recordEntryTrace_visits input W cells old U hlen
      (earlier_length_le input W cells stage) (earlier_row_demands_le input W cells stage)
    have he := tableTraceDef% recordEntryTrace_result input W cells old U l
    have hs := Nat.mul_le_mul_right block hv
    rw [Nat.mul_assoc] at hs
    unfold run entryWithBitWork
    dsimp only
    split
    · exact hs.trans (Nat.le_add_right _ _)
    · rename_i R hR
      rw [he] at hR
      have hgood := evaluateEntry_sound input W cells (readRows old)
        (fun _ _ _ h => by
          obtain ⟨r, hr, rfl, rfl, rfl⟩ := readRows_some h
          exact earlier_sound input W cells stage r hr) hR
      have hstored := (storePathsWithWork_work field l R hd hgood).trans
        ((Nat.mul_le_mul_right field (by
          unfold cellPathsFields
          have := Finset.card_le_univ U
          omega)).trans hblock)
      exact Nat.add_le_add hs hstored
  change candidates.2 * block + ((candidates.1.map run).map Prod.snd).sum ≤
    (a + (ds.map (entrySlots input W cells)).sum) * ((f + 1) * block)
  rw [List.map_map, hc]
  have hsum : ∀ xs : List (List (Demand V k)), (∀ l ∈ xs, l ∈ ds) →
      (xs.map (Prod.snd ∘ run)).sum ≤
      (xs.map (entrySlots input W cells)).sum * (f * block) + xs.length * block := by
    intro xs
    induction xs with
    | nil => simp
    | cons l xs ih =>
      intro h
      have hh := hbound l (h l (by simp))
      have ht := ih (fun l hl => h l (by simp [hl]))
      simp only [List.map_cons, List.sum_cons, Nat.add_mul, List.length_cons, Function.comp_apply] at *
      omega
  have hh := hsum ds (fun _ h => h)
  have h := Nat.mul_le_mul_right block hds
  have hx := Nat.mul_le_mul_right block ha
  have hf := rowProbeFactor_pos n (max W k)
  have hf' : block ≤ f * block := Nat.le_mul_of_pos_left _ hf
  have hsmall : raw.length * block ≤ a * (f * block) :=
    (Nat.mul_le_mul_right block (by dsimp [a]; omega : raw.length ≤ a)).trans
      (Nat.mul_le_mul_left a hf')
  have hs : (ds.map (entrySlots input W cells)).sum * (f * block) ≤
      (ds.map (entrySlots input W cells)).sum * ((f + 1) * block) := by gcongr; omega
  let e := (ds.map (entrySlots input W cells)).sum
  change _ ≤ e * (f * block) + ds.length * block at hh
  change e * (f * block) ≤ e * ((f + 1) * block) at hs
  apply (Nat.add_le_add hx hh).trans
  calc
    _ ≤ a * block + e * (f * block) + a * (f * block) := by omega
    _ = a * ((f + 1) * block) + e * (f * block) := by ring
    _ ≤ (a + e) * ((f + 1) * block) := by
      rw [Nat.add_mul a e]
      exact Nat.add_le_add_left hs _

private def earlierWithBitWork (input : TableInput G) (W block field : Nat)
    (cells : List (Finset V)) : Nat → List (TableRow V k) × Nat
  | 0 => ([], 0)
  | stage + 1 =>
    let old := earlierWithBitWork input W block field cells stage
    let bucket := cells.filter fun U => decide (U.card = stage)
    let added := bucket.map (cellWithBitWork input W block field cells old.1)
    (old.1 ++ added.flatMap Prod.fst,
      old.2 + (cells.length + old.1.length) * block + (added.map Prod.snd).sum)

private theorem earlierWithBitWork_result (input : TableInput G) (W block field : Nat)
    (cells : List (Finset V)) (stage : Nat) :
    (earlierWithBitWork input W block field cells stage).1 = earlier input W cells stage := by
  induction stage with
  | zero => rfl
  | succ stage ih =>
    simp only [earlierWithBitWork, earlier, ih, List.flatMap_map, cellWithBitWork_result]

private theorem earlierWithBitWork_bound [NeZero k] (input : TableInput G) (W block field : Nat)
    (cells : List (Finset V)) (stage : Nat)
    (hblock : cellPathsFields (Fintype.card V) W * field ≤ block) :
    let n := Fintype.card V
    let S := endpointBudget k n W
    let f := (rowProbeFactor n (max W k) + 1) * block
    (earlierWithBitWork input W block field cells stage).2 ≤
      (stage * cells.length * (S + 1) +
        (∑ r ∈ Finset.range stage,
          (((cells.filter fun U => decide (U.card = r)).map (cellSlots input W cells)).sum))) * f := by
  let n := Fintype.card V
  let S := endpointBudget k n W
  let f := (rowProbeFactor n (max W k) + 1) * block
  change _ ≤ (stage * cells.length * (S + 1) + _) * f
  induction stage with
  | zero => simp [earlierWithBitWork]
  | succ stage ih =>
    simp only [earlierWithBitWork, earlierWithBitWork_result, Finset.sum_range_succ, List.map_map]
    let old := earlier input W cells stage
    let bucket := cells.filter fun U => decide (U.card = stage)
    let cost := cellSlots input W cells
    have hb : ∀ l : List (Finset V),
        (l.map (fun U => (cellWithBitWork input W block field cells old U).2)).sum ≤
          (l.map cost).sum * f := by
      intro l
      induction l with
      | nil => simp
      | cons U l ih =>
        simp only [List.map_cons, List.sum_cons, Nat.add_mul]
        exact Nat.add_le_add (cellWithBitWork_bound input W block field cells stage U hblock) ih
    have hcopy : cells.length + old.length ≤ cells.length * (S + 1) := by
      have h := earlier_length_le input W cells stage
      change old.length ≤ cells.length * S at h
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hw : block ≤ f := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hs := (Nat.mul_le_mul_right block hcopy).trans
      (Nat.mul_le_mul_left (cells.length * (S + 1)) hw)
    let prior := (∑ r ∈ Finset.range stage,
      (((cells.filter fun U => decide (U.card = r)).map (cellSlots input W cells)).sum))
    have hbucket := hb bucket
    change (earlierWithBitWork input W block field cells stage).2 + (cells.length + old.length) * block +
      (bucket.map (fun U => (cellWithBitWork input W block field cells old U).2)).sum ≤
        ((stage + 1) * cells.length * (S + 1) + (prior + (bucket.map cost).sum)) * f
    exact (Nat.add_le_add (Nat.add_le_add ih hs) hbucket).trans_eq (by ring)

/-- Construct the root demand key using the same fixed-width fields as
the table. The replay shares the produced table and its root row probe. -/
def tableWithBitWork (input : TableInput G) (W field : Nat) (cells : List (Finset V))
    (s t : Fin k → V) : Option (Fin k → List V) × Nat :=
  let n := input.vertices.length
  let block := cellTableBlockFields n k W * field
  let old := earlierWithBitWork input W block field cells (n + 1)
  let key := ((List.finRange k).map fun i => (i, s i, t i)).toFinset
  let root := rowRecordTrace Finset.univ key old.1
  let rootFields := cellMaskFields n + cellDemandFields k + k * (k + 1)
  (root.1.map (fun R i => R (i, s i, t i)), old.2 + root.2 * block + rootFields * field)

theorem tableWithBitWork_result (input : TableInput G) (W field : Nat) (cells : List (Finset V))
    (s t : Fin k → V) :
    (tableWithBitWork input W field cells s t).1 = solveTableAt input W cells s t := by
  simp only [tableWithBitWork, earlierWithBitWork_result, rowRecordTrace_result, solveTableAt]

theorem tableWithBitWork_work [NeZero k] (input : TableInput G) (W field : Nat)
    (cells : List (Finset V)) (s t : Fin k → V) :
    let n := Fintype.card V
    (tableWithBitWork input W field cells s t).2 ≤
      tableSlots input W cells *
        ((rowProbeFactor n (max W k) + 1) * (cellTableBlockFields n k W * field)) +
        (cellMaskFields n + cellDemandFields k + k * (k + 1)) * field := by
  simp only [tableWithBitWork, input.length_vertices]
  let n := Fintype.card V
  let block := cellTableBlockFields n k W * field
  let f := rowProbeFactor n (max W k)
  let rows := earlier input W cells (n + 1)
  let roots := ((List.finRange k).map fun i => (i, s i, t i)).toFinset
  have hb : cellPathsFields n W * field ≤ block := by
    apply Nat.mul_le_mul_right
    unfold cellTableBlockFields
    apply le_trans (Nat.le_add_left _ _)
    have h (u : Nat) : u ≤ 100 * u ^ 2 := by cases u <;> simp [pow_two]; nlinarith
    exact h _
  have hold := earlierWithBitWork_bound input W block field cells (n + 1) hb
  have hroot : (rowRecordTrace Finset.univ roots rows).2 ≤
      cells.length * endpointBudget k n W * f := by
    let D := max W k * (2 * max W k + 1)
    have hd : max W k ≤ D := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hk : roots.card ≤ k := (List.toFinset_card_le (l := (List.finRange k).map fun i =>
      (i, s i, t i))).trans (by simp)
    have hr (row : TableRow V k) (hm : row ∈ rows) : row.cell.card ≤ n ∧ row.demands.card ≤ D :=
      ⟨Finset.card_le_univ _, (earlier_row_demands_le input W cells _ row hm).trans
        ((le_max_left ..).trans hd)⟩
    exact (rowRecordTrace_visits Finset.univ roots rows (Finset.card_le_univ _)
      (hk.trans ((le_max_right ..).trans hd)) hr).trans
        (Nat.mul_le_mul_right _ (earlier_length_le input W cells _))
  have hroot' := (Nat.mul_le_mul_right block hroot).trans (Nat.mul_le_mul_right block
    (Nat.mul_le_mul_left _ (Nat.le_succ f)))
  simp only [earlierWithBitWork_result, tableSlots]
  apply Nat.add_le_add_right
  rw [Nat.add_mul]
  exact Nat.add_le_add hold (by simpa only [Nat.mul_assoc] using hroot')

end DSPP.Logarithmic
