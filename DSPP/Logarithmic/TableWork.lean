import DSPP.Logarithmic.TableEvaluator

open scoped List BigOperators

namespace DSPP.Logarithmic

/-! Counts of candidate visits in the implemented loops. A mask operation, a
key comparison and a graph lookup are charged separately from candidate visits. -/

/-- At each recursive depth the generator produces the suffix list once and
visits its prefixes once. Charge all tuple records created across depths. -/
def tupleRecords {α : Type*} (alphabet : List α) : Nat → Nat
  | 0 => 1
  | w + 1 => tupleRecords alphabet w + (boundedTuples alphabet (w + 1)).length

theorem tupleRecords_le {α : Type*} (alphabet : List α) (w : Nat) :
    tupleRecords alphabet w ≤ (w + 1) * (alphabet.length + 1) ^ w := by
  induction w with
  | zero => simp [tupleRecords]
  | succ w ih =>
    have hpow : (alphabet.length + 1) ^ w ≤ (alphabet.length + 1) ^ (w + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hhead := Nat.mul_le_mul_left (w + 1) hpow
    simp only [tupleRecords]
    calc
      _ ≤ (w + 1) * (alphabet.length + 1) ^ (w + 1) +
          (alphabet.length + 1) ^ (w + 1) :=
        Nat.add_le_add (ih.trans hhead) (length_boundedTuples alphabet (w + 1))
      _ = _ := by rw [Nat.add_mul (w + 1) 1, Nat.one_mul]

/-- Upper bound on key comparisons even if every `any` scans the entire retained suffix. -/
def dedupProbes {α β : Type*} [DecidableEq β] (key : α → β) : List α → Nat
  | [] => 0
  | _ :: xs => dedupProbes key xs + (dedupOn key xs).length

theorem dedupProbes_le {α β : Type*} [DecidableEq β] (key : α → β) (xs : List α) :
    dedupProbes key xs ≤ xs.length ^ 2 := by
  induction xs with
  | nil => simp [dedupProbes]
  | cons a xs ih =>
    have h := (dedupOn_sublist key xs).length_le
    simp only [dedupProbes, List.length_cons]
    nlinarith

namespace Sweep

variable {p : Nat} {V : Type*} [Fintype V] [DecidableEq V]

theorem step_length_le (E : Fin p → V → V → Bool) (a b : Fin p → V)
    (v : V) (states : List (History p V)) :
    (step E a b v states).length ≤ (Fintype.card V + 1) ^ p := by
  classical
  have hn := nodup_map_dedupOn (key (p := p) (V := V)) (states.flatMap (moves E a b v))
  change ((step E a b v states).map key).Nodup at hn
  have hp : ((step E a b v states).map position).Nodup := by
    apply List.Nodup.of_map (f := List.ofFn)
    rw [List.map_map]
    exact hn
  calc
    (step E a b v states).length =
        (((step E a b v states).map position).toFinset).card := by
      rw [List.toFinset_card_of_nodup hp, List.length_map]
    _ ≤ Fintype.card (Fin p → Option V) := Finset.card_le_univ _
    _ = _ := by simp

omit [Fintype V] in
theorem move_batch_le (E : Fin p → V → V → Bool) (a b : Fin p → V)
    (v : V) (states : List (History p V)) :
    (states.flatMap (moves E a b v)).length ≤ states.length * (p + 1) := by
  induction states with
  | nil => simp
  | cons s states ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add (length_moves E a b v s) ih).trans_eq (Nat.add_comm _ _)

/-- Charge a scan, its actual proposed moves (including skip), and the maximum
number of comparisons made to keep one trajectory per position vector. -/
def iterationsFrom (E : Fin p → V → V → Bool) (a b : Fin p → V) :
    List V → List (History p V) → Nat
  | [], states => states.length * p
  | v :: scan, states =>
    1 + states.length * (p + 1) + dedupProbes key (states.flatMap (moves E a b v)) +
      iterationsFrom E a b scan (step E a b v states)

theorem iterationsFrom_le (E : Fin p → V → V → Bool) (a b : Fin p → V)
    (scan : List V) (states : List (History p V))
    (h : states.length ≤ (Fintype.card V + 1) ^ p) :
    let s := (Fintype.card V + 1) ^ p
    iterationsFrom E a b scan states ≤
      scan.length * (1 + s * (p + 1) + (s * (p + 1)) ^ 2) + s * p := by
  induction scan generalizing states with
  | nil => simpa [iterationsFrom] using Nat.mul_le_mul_right p h
  | cons v scan ih =>
    let s := (Fintype.card V + 1) ^ p
    have hm : (states.flatMap (moves E a b v)).length ≤ s * (p + 1) :=
      (move_batch_le E a b v states).trans (Nat.mul_le_mul_right _ h)
    have hd : dedupProbes key (states.flatMap (moves E a b v)) ≤ (s * (p + 1)) ^ 2 :=
      (dedupProbes_le _ _).trans (Nat.pow_le_pow_left hm _)
    have hr := ih _ (step_length_le E a b v states)
    have hs := Nat.mul_le_mul_right (p + 1) h
    simp only [iterationsFrom, List.length_cons, Nat.succ_mul]
    change 1 + states.length * (p + 1) + _ + _ ≤
      scan.length * (1 + s * (p + 1) + (s * (p + 1)) ^ 2) +
        (1 + s * (p + 1) + (s * (p + 1)) ^ 2) + s * p
    dsimp [s] at hs hd ⊢
    omega

end Sweep

variable {k : Nat} [NeZero k] {V : Type*} [Fintype V] [DecidableEq V] {G : Instance V k}

omit [NeZero k] in
/-- A materialized witness stores at most one vertex record per vertex of the
cell, across all its demand paths. -/
theorem stored_path_volume {U : Finset V} {ds : List (Demand V k)} {R : TableWitness V k}
    (hd : ds.Nodup) (h : G.SemBy U ds.toFinset R) : (ds.flatMap R).length ≤ U.card := by
  have hn : (ds.flatMap R).Nodup := by
    rw [List.flatMap_def, List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro path hp
      obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hp
      exact (h.1 d (List.mem_toFinset.mpr hd')).2.2.1
    · rw [List.pairwise_map]
      exact hd.imp_of_mem fun {d d'} hm hm' hne v hv hv' =>
        h.2 d (List.mem_toFinset.mpr hm) d' (List.mem_toFinset.mpr hm') hne v hv hv'
  rw [← List.toFinset_card_of_nodup hn]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨d, hmem, hv'⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hv)
  exact (h.1 d (List.mem_toFinset.mpr hmem)).2.2.2.1 v hv'


def endpointBudget (k n W : Nat) : Nat := (k * n ^ 2 + 1) ^ W

def arrangementFactor (W : Nat) : Nat := (W + 1) ^ (2 * W)

omit [NeZero k] in
theorem demandLists_length (input : TableInput G) (W : Nat) (U : Finset V) :
    (demandLists input W U).length ≤ endpointBudget k (Fintype.card V) W := by
  unfold demandLists
  refine (dedupOn_sublist _ _).length_le.trans ((List.length_filter_le _ _).trans ?_)
  simpa [endpointBudget, input.length_alphabet] using length_boundedTuples input.alphabet W

theorem alphabet_bound (n : Nat) : n + 1 ≤ k * n ^ 2 + 1 := by
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne _)
  have h := Nat.mul_le_mul_right (n ^ 2) hk
  simp only [Nat.one_mul] at h
  have hn : n ≤ n ^ 2 := by cases n <;> simp [pow_two]
  omega

omit [DecidableEq V] in
theorem states_bound (p W : Nat) (hp : p ≤ W) :
    (Fintype.card V + 1) ^ p ≤ endpointBudget k (Fintype.card V) W := by
  unfold endpointBudget
  exact (Nat.pow_le_pow_left (alphabet_bound (k := k) _) _).trans
    (Nat.pow_le_pow_right (by positivity) hp)

theorem crossing_alphabet_bound (input : TableInput G) {W : Nat} {ds : List (Demand V k)}
    (h : ds.length ≤ W) :
    (taggedAlphabet input ds).length + 1 ≤ (W + 1) * (k * Fintype.card V ^ 2 + 1) := by
  rw [length_taggedAlphabet]
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne _)
  have hkn := Nat.mul_le_mul_right (Fintype.card V ^ 2) hk
  simp only [Nat.one_mul] at hkn
  have hm := Nat.mul_le_mul h hkn
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
  omega

theorem crossing_tuples_length (input : TableInput G) {W : Nat} {ds : List (Demand V k)}
    (h : ds.length ≤ W) :
    (boundedTuples (taggedAlphabet input ds) (2 * W)).length ≤
      arrangementFactor W * endpointBudget k (Fintype.card V) W ^ 2 := by
  refine (length_boundedTuples _ _).trans ((Nat.pow_le_pow_left
    (crossing_alphabet_bound input h) _).trans_eq ?_)
  simp [arrangementFactor, endpointBudget, mul_pow, ← pow_mul, Nat.mul_comm 2 W]

theorem crossing_tupleRecords (input : TableInput G) {W : Nat} {ds : List (Demand V k)}
    (h : ds.length ≤ W) :
    tupleRecords (taggedAlphabet input ds) (2 * W) ≤
      (2 * W + 1) * (arrangementFactor W * endpointBudget k (Fintype.card V) W ^ 2) := by
  refine (tupleRecords_le _ _).trans (Nat.mul_le_mul_left _ ?_)
  refine (Nat.pow_le_pow_left (crossing_alphabet_bound input h) _).trans_eq ?_
  simp [arrangementFactor, endpointBudget, mul_pow, ← pow_mul, Nat.mul_comm 2 W]

theorem leaf_scan_iterations (input : TableInput G) {p W : Nat} (hp : p ≤ W)
    (U : Finset V) (c : V) (E : Fin p → V → V → Bool) (a b : Fin p → V) :
    let n := Fintype.card V
    let S := endpointBudget k n W
    Sweep.iterationsFrom E a b (input.classScan U c) [fun _ => []] ≤
      n * (1 + S * (W + 1) + (S * (W + 1)) ^ 2) + S * W := by
  have h : [fun _ : Fin p => ([] : List V)].length ≤ (Fintype.card V + 1) ^ p := by
    simp only [List.length_singleton]
    exact Nat.one_le_pow _ _ (by omega)
  have hs : (Fintype.card V + 1) ^ p ≤ endpointBudget k (Fintype.card V) W :=
    states_bound (V := V) (k := k) p W hp
  have hn : (input.classScan U c).length ≤ Fintype.card V := by
    rw [← input.length_vertices]
    exact List.length_filter_le _ _
  refine (Sweep.iterationsFrom_le E a b _ _ h).trans ?_
  gcongr

private theorem sum_map_le {α : Type*} (l : List α) (f : α → Nat) (B : Nat)
    (h : ∀ a ∈ l, f a ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))).trans_eq
      (Nat.add_comm _ _)

omit [Fintype V] [DecidableEq V] in
private theorem sum_bucket_sizes (cells : List (Finset V)) (m : Nat) :
    (∑ r ∈ Finset.range m, (cells.filter fun U => decide (U.card = r)).length) =
      (cells.filter fun U => decide (U.card < m)).length := by
  induction cells with
  | nil => simp
  | cons U cells ih =>
    have h (r : Nat) :
        ((U :: cells).filter fun S => decide (S.card = r)).length =
          (if U.card = r then 1 else 0) + (cells.filter fun S => decide (S.card = r)).length := by
      by_cases he : U.card = r <;> simp [he, Nat.add_comm]
    simp only [h, Finset.sum_add_distrib, ih]
    by_cases he : U.card < m <;> simp [he, Nat.add_comm]

omit [NeZero k] in
theorem earlier_length_le (input : TableInput G) (W : Nat) (cells : List (Finset V)) (m : Nat) :
    (earlier input W cells m).length ≤ cells.length * endpointBudget k (Fintype.card V) W := by
  let S := endpointBudget k (Fintype.card V) W
  suffices h : (earlier input W cells m).length ≤
      (∑ r ∈ Finset.range m, (cells.filter fun U => decide (U.card = r)).length) * S by
    rw [sum_bucket_sizes] at h
    exact h.trans (Nat.mul_le_mul_right S (List.length_filter_le _ _))
  induction m with
  | zero => simp [earlier]
  | succ m ih =>
    simp only [earlier, List.length_append, List.length_flatMap, Finset.sum_range_succ, Nat.add_mul]
    apply Nat.add_le_add ih
    apply sum_map_le
    intro U _
    exact (List.length_filterMap_le _ _).trans (demandLists_length input W U)

/-- Full-loop budget for choosing the child cells and trying the ordered tagged
crossings. Two row scans are charged for each attempted chain test. -/
def splitSlots (m rows codes : Nat) : Nat :=
  m + m ^ 2 * (1 + codes * (1 + 2 * rows))

/-- Replay a short-circuit search, charging one visit plus the work reported by
its callback. The result projection is the production search. -/
def countedSearch {α β : Type*} (visit : α → Option β × Nat) : List α → Option β × Nat
  | [] => (none, 0)
  | a :: as =>
    let first := visit a
    match first.1 with
    | some r => (some r, first.2 + 1)
    | none =>
      let rest := countedSearch visit as
      (rest.1, first.2 + 1 + rest.2)

theorem countedSearch_result {α β : Type*} (visit : α → Option β × Nat) (l : List α) :
    (countedSearch visit l).1 = l.findSome? (fun a => (visit a).1) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases h : (visit a).1 <;> simp [countedSearch, h, ih]

theorem countedSearch_work {α β : Type*} (visit : α → Option β × Nat) (l : List α)
    (w : Nat) (h : ∀ a ∈ l, (visit a).2 ≤ w) :
    (countedSearch visit l).2 ≤ l.length * (w + 1) := by
  induction l with
  | nil => simp [countedSearch]
  | cons a as ih =>
    have hhere := h a (by simp)
    have htail := ih (fun x hx => h x (by simp [hx]))
    cases he : (visit a).1 <;>
      simp only [countedSearch, he, List.length_cons, Nat.succ_mul] <;> omega

/-- Replays the two mask loops and the chain-code loop, charging both row
lookups the full row-list length as an upper bound on their probes. -/
def countedSplits (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (rows : List (TableRow V k)) (U : Finset V) (ds : List (Demand V k)) :
    Option (TableWitness V k) × Nat :=
  let codes := boundedTuples (taggedAlphabet input ds) (2 * W)
  countedSearch (fun A => countedSearch (fun B =>
    if decide (ProperPartition U A B) then
      countedSearch (fun code => (trySplit input (readRows rows) U A B ds code, 2 * rows.length))
        codes
    else (none, 0)) cells) cells

omit [NeZero k] in
theorem countedSplits_result (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (rows : List (TableRow V k)) (U : Finset V) (ds : List (Demand V k))
    (h : input.leaf U ds = none) :
    (countedSplits input W cells rows U ds).1 =
      evaluateEntry input W cells (readRows rows) U ds := by
  unfold countedSplits
  simp only [countedSearch_result, evaluateEntry, h]
  congr 1
  funext A
  congr 1
  funext B
  split <;> simp [countedSearch_result, *]

omit [NeZero k] in
theorem countedSplits_work (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (rows : List (TableRow V k)) (U : Finset V) (ds : List (Demand V k)) :
    (countedSplits input W cells rows U ds).2 ≤
      splitSlots cells.length rows.length
        (boundedTuples (taggedAlphabet input ds) (2 * W)).length := by
  unfold countedSplits splitSlots
  dsimp
  let codes := boundedTuples (taggedAlphabet input ds) (2 * W)
  let budget := codes.length * (2 * rows.length + 1)
  have h : cells.length * (cells.length * (budget + 1) + 1) =
      cells.length + cells.length ^ 2 * (1 + codes.length * (1 + 2 * rows.length)) := by
    dsimp [budget]
    ring
  rw [← h]
  apply countedSearch_work
  intro A _
  apply countedSearch_work
  intro B _
  split
  · apply countedSearch_work
    simp
  · exact Nat.zero_le _


/-- Upper budget for the sweep and split of one possible table entry. The actual
sweep is bounded by `leaf_scan_iterations`, and each nested split loop can stop
at its first successful witness. The (n) term counts filtering the point class. -/
def entrySlots (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (ds : List (Demand V k)) : Nat :=
  let n := Fintype.card V
  let m := cells.length
  let S := endpointBudget k n W
  let C := boundedTuples (taggedAlphabet input ds) (2 * W)
  n + (n * (1 + S * (W + 1) + (S * (W + 1)) ^ 2) + S * W) +
    tupleRecords (taggedAlphabet input ds) (2 * W) + splitSlots m (m * S) C.length

def entrySlotsUpper (n m S W : Nat) : Nat :=
  let C := arrangementFactor W * S ^ 2
  n + (n * (1 + S * (W + 1) + (S * (W + 1)) ^ 2) + S * W) +
    (2 * W + 1) * C + splitSlots m (m * S) C

theorem entrySlots_le (input : TableInput G) (W : Nat) (cells : List (Finset V))
    {ds : List (Demand V k)} (h : ds.length ≤ W) :
    entrySlots input W cells ds ≤
      entrySlotsUpper (Fintype.card V) cells.length (endpointBudget k (Fintype.card V) W) W := by
  unfold entrySlots entrySlotsUpper splitSlots
  dsimp
  gcongr
  · exact crossing_tupleRecords input h
  · exact crossing_tuples_length input h

def cellSlots (input : TableInput G) (W : Nat) (cells : List (Finset V)) (U : Finset V) : Nat :=
  let raw := boundedTuples input.alphabet W
  tupleRecords input.alphabet W + raw.length + raw.length ^ 2 +
    ((demandLists input W U).map (entrySlots input W cells)).sum

def cellSlotsUpper (n m S W : Nat) : Nat :=
  (W + 1) * S + S + S ^ 2 + S * entrySlotsUpper n m S W

theorem cellSlots_le (input : TableInput G) (W : Nat) (cells : List (Finset V)) (U : Finset V) :
    cellSlots input W cells U ≤
      cellSlotsUpper (Fintype.card V) cells.length (endpointBudget k (Fintype.card V) W) W := by
  have ht : (boundedTuples input.alphabet W).length ≤ endpointBudget k (Fintype.card V) W := by
    simpa [endpointBudget, input.length_alphabet] using length_boundedTuples input.alphabet W
  have hg : tupleRecords input.alphabet W ≤ (W + 1) * endpointBudget k (Fintype.card V) W := by
    simpa [endpointBudget, input.length_alphabet] using tupleRecords_le input.alphabet W
  unfold cellSlots cellSlotsUpper
  dsimp
  apply Nat.add_le_add
  · exact Nat.add_le_add (Nat.add_le_add hg ht) (Nat.pow_le_pow_left ht _)
  · refine (sum_map_le _ _ _ (fun ds h => entrySlots_le input W cells
        (demandLists_spec input h).2.1)).trans ?_
    exact Nat.mul_le_mul_right _ (demandLists_length input W U)

/-- Count cardinality passes and their row copies, all scheduled cells (including their demand/code
generation and the leaf, chain, and row-probe loop budgets), and the root row probe. -/
def tableSlots (input : TableInput G) (W : Nat) (cells : List (Finset V)) : Nat :=
  let n := Fintype.card V
  let m := cells.length
  (n + 1) * m * (endpointBudget k n W + 1) +
    (∑ r ∈ Finset.range (n + 1),
      (((cells.filter fun U => decide (U.card = r)).map (cellSlots input W cells)).sum)) +
    m * endpointBudget k n W

theorem tableSlots_le (input : TableInput G) (W : Nat) (cells : List (Finset V)) :
    let n := Fintype.card V
    let m := cells.length
    let S := endpointBudget k n W
    tableSlots input W cells ≤ (n + 1) * m * (S + 1) + m * cellSlotsUpper n m S W + m * S := by
  dsimp only
  unfold tableSlots
  dsimp
  gcongr
  let B := cellSlotsUpper (Fintype.card V) cells.length
    (endpointBudget k (Fintype.card V) W) W
  calc
    _ ≤ ∑ r ∈ Finset.range (Fintype.card V + 1),
        (cells.filter fun U => decide (U.card = r)).length * B := by
      apply Finset.sum_le_sum
      intro r _
      exact sum_map_le _ _ B (fun U _ => cellSlots_le input W cells U)
    _ = _ := by
      rw [← Finset.sum_mul, sum_bucket_sizes]
      have he : (cells.filter fun U => decide (U.card < Fintype.card V + 1)) = cells :=
        List.filter_eq_self.mpr (fun U _ => decide_eq_true ((Finset.card_le_univ U).trans_lt
          (Nat.lt_succ_self _)))
      rw [he]

end DSPP.Logarithmic
