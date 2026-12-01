import DSPP.Sparse.SolverSlots

namespace DSPP.Sparse.EncodedTable

open Instance Logarithmic CrossingPattern

variable {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} {G : Instance V k}

private theorem findSomeTest_isSome {α : Type*} (p : α → Bool) (xs : List α) :
    (xs.findSome? fun a => if p a then some a else none).isSome = xs.any p := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : p a <;> simp [List.findSome?, h, ih]

private theorem findSomeTest_eq_find {α : Type*} (p : α → Bool) (xs : List α) :
    (xs.findSome? fun a => if p a then some a else none) = xs.find? p := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : p a <;> simp [List.findSome?, List.find?, h, ih]

def patternSlots (k width sparseLimit : ℕ) : ℕ :=
  (width * (2 * k + 1) ^ 2 + 1) ^ (max (2 * width) sparseLimit)

def patternVisitLimit (k width sparseLimit B : ℕ) : ℕ :=
  width * (2 * k + 1) ^ 2 + 1 + patternSlots k width sparseLimit * (max (2 * width) sparseLimit + B + 2)

/-- Visit patterns in the evaluator's order, stopping when the same pattern test
    succeeds. Charge the alphabet and every generated tuple record even when the
    search stops early. A callback prices the work inside each individual test. -/
def visitJoin (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (trie : EncodedRowTrie) (ds : List (Demand V k)) (children : Finset (Finset V))
    (width sparseLimit : ℕ) (charge : CrossingPattern V k → ℕ) : Option (CrossingPattern V k) × ℕ :=
  let cs := listedChildren input children
  let level := joinLevel level children.card
  let alphabet := CrossingPattern.alphabet ds cs
  let limit := joinLimit children.card width sparseLimit
  let out := countedSearch (fun p => (if patternTest M level input index trie ds cs width p then some p else none,
    charge p)) (CrossingPattern.enumerate ds cs limit)
  (out.1, alphabet.length + 1 + tupleRecords alphabet limit + out.2)

theorem visitJoin_result (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (trie : EncodedRowTrie) (ds : List (Demand V k)) (children : Finset (Finset V))
    (width sparseLimit : ℕ) (charge : CrossingPattern V k → ℕ) :
    (visitJoin M level input index trie ds children width sparseLimit charge).1.isSome =
      tryJoin M level input index trie ds children width sparseLimit := by
  simp only [visitJoin, countedSearch_result, findSomeTest_isSome, tryJoin]

theorem visitJoin_choice (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (trie : EncodedRowTrie) (ds : List (Demand V k)) (children : Finset (Finset V))
    (width sparseLimit : ℕ) (charge : CrossingPattern V k → ℕ) :
    let cs := listedChildren input children
    (visitJoin M level input index trie ds children width sparseLimit charge).1 =
      (CrossingPattern.enumerate ds cs (joinLimit children.card width sparseLimit)).find?
        (patternTest M (joinLevel level children.card) input index trie ds cs width) := by
  simp only [visitJoin, countedSearch_result, findSomeTest_eq_find]

theorem visitJoin_work (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (trie : EncodedRowTrie) (ds : List (Demand V k)) {U : Finset V} {children : Finset (Finset V)}
    (width sparseLimit B : ℕ) (charge : CrossingPattern V k → ℕ)
    (hp : Partition U children) (hc : children.card ≤ 2 * k + 1) (hd : ds.length ≤ width)
    (hB : ∀ p ∈ CrossingPattern.enumerate ds (listedChildren input children)
        (joinLimit children.card width sparseLimit), charge p ≤ B) :
    (visitJoin M level input index trie ds children width sparseLimit charge).2 ≤
      patternVisitLimit k width sparseLimit B := by
  let cs := listedChildren input children
  let alphabet := CrossingPattern.alphabet ds cs
  let limit := joinLimit children.card width sparseLimit
  let slots := patternSlots k width sparseLimit
  let bound := max (2 * width) sparseLimit
  have hArity : cs.length ≤ 2 * k + 1 := (listedChildren_length input hp).le.trans hc
  have hAlphabet : alphabet.length ≤ width * (2 * k + 1) ^ 2 := by
    rw [show alphabet.length = ds.length * cs.length ^ 2 from length_alphabet ds cs]
    gcongr
  have hLimit : limit ≤ bound := by
    unfold limit joinLimit bound
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hPower : (alphabet.length + 1) ^ limit ≤ slots := by
    unfold slots patternSlots
    exact (Nat.pow_le_pow_left (by omega : alphabet.length + 1 ≤ width * (2 * k + 1) ^ 2 + 1) limit).trans
      (Nat.pow_le_pow_right (by positivity) hLimit)
  have hTuples := (tupleRecords_le alphabet limit).trans
    (Nat.mul_le_mul (Nat.add_le_add_right hLimit 1) hPower)
  have hTry := (length_boundedTuples alphabet limit).trans hPower
  unfold visitJoin patternVisitLimit
  dsimp only
  change alphabet.length + 1 + tupleRecords alphabet limit + _ ≤ width * (2 * k + 1) ^ 2 + 1 +
    slots * (bound + B + 2)
  calc
    _ ≤ width * (2 * k + 1) ^ 2 + 1 + (bound + 1) * slots + slots * (B + 1) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hAlphabet 1) hTuples)
        ((countedSearch_work _ _ B hB).trans (Nat.mul_le_mul_right _ hTry))
    _ = _ := by ring

/-- Price the split traversal of a row. Endpoint and singleton checks are charged
    locally, including rows that never reach a split. -/
def visitEntry (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (width sparseLimit : ℕ) (trie : EncodedRowTrie) (U : Finset V)
    (splits : List (Finset (Finset V))) (ds : List (Demand V k))
    (charge : Finset (Finset V) → CrossingPattern V k → ℕ) : Bool × ℕ :=
  if !validEndpoints U ds then (false, 1)
  else if ds.all (fun d => decide (d.2.1 = d.2.2)) then (true, 1)
  else
    let result := countedSearch (fun children =>
      if children.card ≤ 2 * k + 1 then
        let join := visitJoin M level input index trie ds children width sparseLimit (charge children)
        (if join.1.isSome then some children else none, join.2)
      else (none, 0)) splits
    (result.1.isSome, result.2 + 1)

theorem visitEntry_result (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (width sparseLimit : ℕ) (trie : EncodedRowTrie) (U : Finset V)
    (splits : List (Finset (Finset V))) (ds : List (Demand V k))
    (charge : Finset (Finset V) → CrossingPattern V k → ℕ) :
    (visitEntry M level input index width sparseLimit trie U splits ds charge).1 =
      entryOn M level input index width sparseLimit trie U splits ds := by
  cases he : validEndpoints U ds <;>
    cases hs : (ds.all fun d => decide (d.2.1 = d.2.2)) <;>
    simp only [visitEntry, entryOn, he, hs, Bool.not_false, Bool.not_true, Bool.true_eq_true,
      Bool.false_eq_true, ite_true, ite_false, Bool.false_and, Bool.true_and, Bool.false_or,
      Bool.true_or, countedSearch_result]
  have hVisit : (fun children : Finset (Finset V) =>
      (if children.card ≤ 2 * k + 1 then
        let join := visitJoin M level input index trie ds children width sparseLimit (charge children)
        (if join.1.isSome then some children else none, join.2) else (none, 0)).1) =
      fun children => if (decide (children.card ≤ 2 * k + 1) &&
        tryJoin M level input index trie ds children width sparseLimit) then some children else none := by
    funext children
    by_cases hc : children.card ≤ 2 * k + 1 <;> simp [hc, visitJoin_result]
  rw [hVisit, findSomeTest_isSome]

theorem visitEntry_work (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (T : Comparisons V k) (width sparseLimit : ℕ) (trie : EncodedRowTrie) (U : Finset V)
    (ds : List (Demand V k)) (hd : ds.length ≤ width) (B : ℕ)
    (charge : Finset (Finset V) → CrossingPattern V k → ℕ)
    (hB : ∀ children ∈ orderedSplits input T U, children.card ≤ 2 * k + 1 →
      ∀ p ∈ CrossingPattern.enumerate ds (listedChildren input children)
        (joinLimit children.card width sparseLimit), charge children p ≤ B) :
    (visitEntry M level input index width sparseLimit trie U (orderedSplits input T U) ds charge).2 ≤
      1 + splitSlots (Fintype.card V) k * (patternVisitLimit k width sparseLimit B + 1) := by
  unfold visitEntry
  split
  · omega
  split
  · omega
  have hSplits : (orderedSplits input T U).length ≤ splitSlots (Fintype.card V) k := by
    rw [orderedSplits_length, splitSlots, ← cellDescription_card, ← splitDescription_card]
    exact inputSplits_bound T U
  have hVisit := countedSearch_work (w := patternVisitLimit k width sparseLimit B)
    (fun children : Finset (Finset V) => if children.card ≤ 2 * k + 1 then
        let join := visitJoin M level input index trie ds children width sparseLimit (charge children)
        (if join.1.isSome then some children else none, join.2)
      else (none, 0)) (orderedSplits input T U) (by
        intro children hm
        split
        · rename_i hArity
          have hSplit := (mem_orderedSplits input T U children).mp hm
          have hTest := (Finset.mem_filter.mp hSplit).2
          rw [Bool.and_eq_true] at hTest
          have hp : Partition U children := (partitionTest_correct U children).mp hTest.1
          exact visitJoin_work M level input index trie ds width sparseLimit B (charge children)
            hp hArity hd (hB children hm hArity)
        · exact Nat.zero_le _)
  have h := hVisit.trans (Nat.mul_le_mul_right _ hSplits)
  omega

def stageVisitWork (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (T : Comparisons V k) (width sparseLimit : ℕ) (trie : EncodedRowTrie) (size : ℕ)
    (charge : Finset V → List (Demand V k) → Finset (Finset V) → CrossingPattern V k → ℕ) : ℕ :=
  let cells := orderedCells input T
  cells.length + (((cells.filter fun U => decide (U.card = size)).map fun U =>
    let splits := orderedSplits input T U
    ((demandLists input width U).map fun ds =>
      (visitEntry M level input index width sparseLimit trie U splits ds (charge U ds)).2).sum).sum)

def PatternChargeBound (input : TableInput G) (T : Comparisons V k) (width sparseLimit B : ℕ)
    (charge : Finset V → List (Demand V k) → Finset (Finset V) → CrossingPattern V k → ℕ) : Prop :=
  ∀ U ∈ orderedCells input T, ∀ ds ∈ demandLists input width U,
    ∀ children ∈ orderedSplits input T U, children.card ≤ 2 * k + 1 →
      ∀ p ∈ CrossingPattern.enumerate ds (listedChildren input children)
        (joinLimit children.card width sparseLimit), charge U ds children p ≤ B

private theorem sum_bound {α : Type*} (xs : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ a ∈ xs, f a ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simpa only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm] using
      Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem stageVisitWork_le (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (T : Comparisons V k) (width sparseLimit : ℕ) (trie : EncodedRowTrie) (size B : ℕ)
    (charge : Finset V → List (Demand V k) → Finset (Finset V) → CrossingPattern V k → ℕ)
    (hB : PatternChargeBound input T width sparseLimit B charge) :
    stageVisitWork M level input index T width sparseLimit trie size charge ≤ (orderedCells input T).length +
      rowSlots (Fintype.card V) k width *
        (1 + splitSlots (Fintype.card V) k * (patternVisitLimit k width sparseLimit B + 1)) := by
  let cells := orderedCells input T
  let visit := fun (U : Finset V) (ds : List (Demand V k)) =>
    (visitEntry M level input index width sparseLimit trie U (orderedSplits input T U) ds (charge U ds)).2
  let R := 1 + splitSlots (Fintype.card V) k * (patternVisitLimit k width sparseLimit B + 1)
  let D := (k * Fintype.card V ^ 2 + 1) ^ width
  have hVisit (U : Finset V) (hu : U ∈ cells) : ((demandLists input width U).map (visit U)).sum ≤ D * R := by
    refine (sum_bound _ _ R (fun ds hm => ?_)).trans (Nat.mul_le_mul_right _ (entry_slots input width U))
    exact visitEntry_work M level input index T width sparseLimit trie U ds
      (demandLists_spec input hm).2.1 B (charge U ds) (hB U hu ds hm)
  have hCells : cells.length ≤ ((Fintype.card V + 2) ^ k) ^ 2 * (((Fintype.card V + 2) ^ k) ^ 2 + 1) := by
    rw [show cells.length = T.cells.card from orderedCells_length input T, ← cellDescription_card]
    exact cells_bound T
  unfold stageVisitWork
  apply Nat.add_le_add_left
  refine (sum_bound _ _ (D * R) (fun U h => hVisit U (List.mem_filter.mp h).1)).trans ?_
  unfold rowSlots
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans hCells)

def tableVisitWork (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (T : Comparisons V k) (width sparseLimit fuel : ℕ)
    (charge : EncodedRowTrie → Finset V → List (Demand V k) → Finset (Finset V) → CrossingPattern V k → ℕ) : ℕ :=
  ((List.range fuel).map fun size =>
    let rows := stages M level input index T width sparseLimit size
    stageVisitWork M level input index T width sparseLimit rows size (charge rows)).sum

theorem tableVisitWork_le (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (T : Comparisons V k) (width sparseLimit fuel B : ℕ)
    (charge : EncodedRowTrie → Finset V → List (Demand V k) → Finset (Finset V) → CrossingPattern V k → ℕ)
    (hB : ∀ size < fuel, PatternChargeBound input T width sparseLimit B
      (charge (stages M level input index T width sparseLimit size))) :
    tableVisitWork M level input index T width sparseLimit fuel charge ≤
      fuel * ((orderedCells input T).length + rowSlots (Fintype.card V) k width *
        (1 + splitSlots (Fintype.card V) k * (patternVisitLimit k width sparseLimit B + 1))) := by
  unfold tableVisitWork
  calc
    _ ≤ (List.range fuel).length * ((orderedCells input T).length + rowSlots (Fintype.card V) k width *
        (1 + splitSlots (Fintype.card V) k * (patternVisitLimit k width sparseLimit B + 1))) := by
      apply sum_bound
      intro size hSize
      exact stageVisitWork_le M level input index T width sparseLimit _ size B _ (hB size (List.mem_range.mp hSize))
    _ = _ := by rw [List.length_range]

def stagesCounted (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (T : Comparisons V k) (width sparseLimit : ℕ)
    (charge : EncodedRowTrie → Finset V → List (Demand V k) → Finset (Finset V) → CrossingPattern V k → ℕ) :
    ℕ → EncodedRowTrie × ℕ
  | 0 => (.empty, 0)
  | size + 1 =>
    let prior := stagesCounted M level input index T width sparseLimit charge size
    let fresh := stageRows M level input index T width sparseLimit (orderedCells input T) prior.1 size
    (insertRows index prior.1 fresh, prior.2 +
      stageVisitWork M level input index T width sparseLimit prior.1 size (charge prior.1))

theorem stagesCounted_result (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (T : Comparisons V k) (width sparseLimit : ℕ)
    (charge : EncodedRowTrie → Finset V → List (Demand V k) → Finset (Finset V) → CrossingPattern V k → ℕ)
    (size : ℕ) : (stagesCounted M level input index T width sparseLimit charge size).1 =
      stages M level input index T width sparseLimit size := by
  induction size with
  | zero => rfl
  | succ size ih =>
    change insertRows index _ (stageRows M level input index T width sparseLimit (orderedCells input T)
      (stagesCounted M level input index T width sparseLimit charge size).1 size) =
      insertRows index _ (stageRows M level input index T width sparseLimit (orderedCells input T)
        (stages M level input index T width sparseLimit size) size)
    rw [ih]

theorem stagesCounted_work (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (T : Comparisons V k) (width sparseLimit : ℕ)
    (charge : EncodedRowTrie → Finset V → List (Demand V k) → Finset (Finset V) → CrossingPattern V k → ℕ)
    (size : ℕ) : (stagesCounted M level input index T width sparseLimit charge size).2 =
      tableVisitWork M level input index T width sparseLimit size charge := by
  induction size with
  | zero => rfl
  | succ size ih =>
    simp only [stagesCounted, ih, stagesCounted_result]
    unfold tableVisitWork
    simp [List.range_succ]

/-- Visit every child of a selected partition, including children skipped after
    a failed replay. A state can carry the child demand key along each branch. -/
def replayVisits {α : Type*} (next : ℕ → Finset V → α → Option (Finset (Finset V) × (Finset V → α))) :
    ℕ → Finset V → α → ℕ
  | 0, _, _ => 0
  | fuel + 1, U, state =>
    1 + match next fuel U state with
      | none => 0
      | some (children, childState) =>
        if partitionTest U children then ∑ A ∈ children, replayVisits next fuel A (childState A)
        else 0

theorem replayVisits_le {α : Type*} (next : ℕ → Finset V → α → Option (Finset (Finset V) × (Finset V → α)))
    (fuel : ℕ) {U : Finset V} (hU : U.Nonempty) (state : α) : replayVisits next fuel U state ≤ fuel * U.card := by
  induction fuel generalizing U state with
  | zero => simp [replayVisits]
  | succ fuel ih =>
    have hCard := Finset.card_pos.mpr hU
    rw [replayVisits, Nat.succ_mul]
    cases hNext : next fuel U state with
    | none => rw [hNext]; omega
    | some selection =>
      obtain ⟨children, childState⟩ := selection
      rw [hNext]
      split
      · rename_i hTest
        have hp := (partitionTest_correct U children).mp hTest
        have hSum : (∑ A ∈ children, A.card) = U.card := by
          rw [← Finset.card_biUnion hp.disjoint, hp.cover]
        have hWork : (∑ A ∈ children, replayVisits next fuel A (childState A)) ≤ fuel * U.card := by
          rw [← hSum, Finset.mul_sum]
          exact Finset.sum_le_sum fun A hA => ih (hp.child_nonempty A hA) (childState A)
        omega
      · omega

end DSPP.Sparse.EncodedTable
