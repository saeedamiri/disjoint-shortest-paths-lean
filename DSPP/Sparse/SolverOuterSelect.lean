import DSPP.Sparse.SolverOuterWitness
import DSPP.Sparse.SolverStructuralTrace

namespace DSPP.Sparse.EncodedTable

open Instance Logarithmic Structural CrossingPattern

variable {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} {G : Instance V k}

/-- Local join invocation and the recovery invocation which returns its code.
The enclosing sweep owns list construction and the short circuit. -/
abbrev TryJoinRun (V : Type*) (k : ℕ) :=
  EncodedRowTrie → Finset V → List (Demand V k) → Finset (Finset V) → Run Bool

abbrev TraceJoinRun (V : Type*) (k : ℕ) :=
  EncodedRowTrie → Finset V → List (Demand V k) → Finset (Finset V) →
    Run (Option (List (ArcDemand V k)))

def validEndpointsWithWork (field : ℕ) (U : Finset V) (ds : List (Demand V k)) : Run Bool :=
  let lists := mapRun field (fun d => (endpointList d, 8 * field)) ds
  let ends := flattenRun field lists.1
  let unique := nodupRun field field ends.1
  let work := lists.2 + ends.2 + unique.2 + 4 * field
  if unique.1 then
    let contained := allRun field (fun d =>
      let a := memFinsetRun field field d.2.1 U
      if a.1 then
        let b := memFinsetRun field field d.2.2 U
        (b.1, a.2 + b.2 + 4 * field)
      else (false, a.2 + 4 * field)) ds
    (contained.1, work + contained.2)
  else (false, work)

@[simp] theorem validEndpointsWithWork_result (field : ℕ) (U : Finset V) (ds : List (Demand V k)) :
    (validEndpointsWithWork field U ds).1 = validEndpoints U ds := by
  unfold validEndpointsWithWork validEndpoints
  dsimp only
  simp only [nodupRun_result, flattenRun_result, mapRun_result, ← List.flatMap_def]
  split
  · rename_i h
    simp only [h, Bool.true_and, allRun_result]
    congr 1
    funext d
    by_cases hd : d.2.1 ∈ U <;> simp [hd, memFinsetRun_result]
  · rename_i h
    simp [Bool.eq_false_iff.mpr h]

def validEndpointBudget (field vertices width : ℕ) : ℕ :=
  width * (13 * field) + field + (width * (15 * field) + field) +
    ((2 * width + 1) ^ 2 * (field + 6 * field) + field) + 4 * field +
    (width * (2 * (vertices * (4 * field) + 2 * field) + 7 * field) + field)

theorem validEndpointsWithWork_le (field : ℕ) (U : Finset V) (ds : List (Demand V k))
    {vertices width : ℕ} (hU : U.card ≤ vertices) (hd : ds.length ≤ width) :
    (validEndpointsWithWork field U ds).2 ≤ validEndpointBudget field vertices width := by
  let lists := mapRun field (fun d => (endpointList d, 8 * field)) ds
  let ends := flattenRun field lists.1
  let unique := nodupRun field field ends.1
  have hl := mapRun_work field (8 * field) (fun d : Demand V k => (endpointList d, 8 * field))
    ds (fun _ _ => le_rfl)
  have hLists : lists.1.length = ds.length := by simp [lists]
  have hEnd : ∀ l ∈ lists.1, l.length ≤ 2 := by
    simp only [lists, mapRun_result, List.mem_map]
    rintro l ⟨d, _, rfl⟩
    unfold endpointList
    split <;> simp
  have hFlat := flattenRun_work field 2 lists.1 hEnd
  have hLen : ends.1.length ≤ 2 * width := by
    have h : ∀ l : List (List V), (∀ a ∈ l, a.length ≤ 2) → l.flatten.length ≤ 2 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro he
        have hHead := he a (by simp)
        have hTail := ih (fun b hb => he b (List.mem_cons_of_mem _ hb))
        simp only [List.flatten_cons, List.length_append, List.length_cons]
        omega
    rw [show ends.1 = lists.1.flatten from flattenRun_result _ _]
    exact (h lists.1 hEnd).trans (by rw [hLists]; omega)
  have hUnique : unique.2 ≤ (2 * width + 1) ^ 2 * (field + 6 * field) + field :=
    (nodupRun_work field field ends.1).trans <|
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_right hLen 1) 2)).trans (Nat.le_add_right _ _)
  have hF := hFlat.trans (show lists.1.length * (5 * field * (2 + 1)) + field ≤
      width * (15 * field) + field by
    rw [hLists, show 5 * field * (2 + 1) = 15 * field by ring]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _)
  have hL : lists.2 ≤ width * (13 * field) + field := by
    rw [show 8 * field + 5 * field = 13 * field by ring] at hl
    exact hl.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _)
  let check := fun d : Demand V k =>
    let a := memFinsetRun field field d.2.1 U
    if a.1 then
      let b := memFinsetRun field field d.2.2 U
      (b.1, a.2 + b.2 + 4 * field)
    else (false, a.2 + 4 * field)
  have hM (v : V) : (memFinsetRun field field v U).2 ≤ vertices * (4 * field) + 2 * field := by
    unfold memFinsetRun
    rw [show field + 3 * field = 4 * field by ring]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hU) _
  have hAll := allRun_work field (2 * (vertices * (4 * field) + 2 * field) + 4 * field)
    check ds (by
      intro d _
      have h₁ := hM d.2.1
      have h₂ := hM d.2.2
      unfold check
      dsimp only
      split <;> omega)
  have hAll' : (allRun field check ds).2 ≤
      width * (2 * (vertices * (4 * field) + 2 * field) + 7 * field) + field := by
    refine hAll.trans ?_
    rw [show 2 * (vertices * (4 * field) + 2 * field) + 4 * field + 3 * field =
      2 * (vertices * (4 * field) + 2 * field) + 7 * field by ring]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _
  unfold validEndpointsWithWork validEndpointBudget
  dsimp only
  change ((if unique.1 then
      ( (allRun field check ds).1, lists.2 + ends.2 + unique.2 + 4 * field +
        (allRun field check ds).2 )
    else (false, lists.2 + ends.2 + unique.2 + 4 * field)) : Run Bool).2 ≤ _
  change ends.2 ≤ _ at hF
  change unique.2 ≤ _ at hUnique
  split <;> omega

private def trivialRowWithWork (field : ℕ) (ds : List (Demand V k)) : Run Bool :=
  allRun field (fun d => (decide (d.2.1 = d.2.2), 3 * field)) ds

@[simp] private theorem trivialRowWithWork_result (field : ℕ) (ds : List (Demand V k)) :
    (trivialRowWithWork field ds).1 = ds.all (fun d => decide (d.2.1 = d.2.2)) := by
  simp [trivialRowWithWork]

private theorem findSomeTest_isSome' {α : Type*} (p : α → Bool) (xs : List α) :
    (xs.findSome? (fun a => if p a then some a else none)).isSome = xs.any p := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : p a <;> simp [List.findSome?, h, ih]

private theorem findSomeTest_eq_find' {α : Type*} (p : α → Bool) (xs : List α) :
    xs.findSome? (fun a => if p a then some a else none) = xs.find? p := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : p a <;> simp [List.findSome?, h, ih]

def chooseSplitWithWork (field : ℕ) (tryJoin : TryJoinRun V k) (trie : EncodedRowTrie)
    (U : Finset V) (ds : List (Demand V k)) (splits : List (Finset (Finset V))) :
    Run (Option (Finset (Finset V))) :=
  let out := countedSearch (fun children =>
    let arityWork := 8 * field * (children.card + 1)
    if children.card ≤ 2 * k + 1 then
      let trial := tryJoin trie U ds children
      (if trial.1 then some children else none, arityWork + trial.2 + 8 * field)
    else (none, arityWork + 5 * field)) splits
  (out.1, out.2 + 4 * field)

theorem chooseSplitWithWork_result (field : ℕ) (tryJoin : TryJoinRun V k) (trie : EncodedRowTrie)
    (U : Finset V) (ds : List (Demand V k)) (splits : List (Finset (Finset V))) :
    (chooseSplitWithWork field tryJoin trie U ds splits).1 =
      splits.find? (fun children => decide (children.card ≤ 2 * k + 1) && (tryJoin trie U ds children).1) := by
  unfold chooseSplitWithWork
  dsimp only
  rw [countedSearch_result, ← findSomeTest_eq_find']
  congr 1
  funext children
  by_cases h : children.card ≤ 2 * k + 1 <;> simp [h]

theorem orderedSplitPartition (input : TableInput G) (T : Comparisons V k)
    {U : Finset V} {cs : Finset (Finset V)} (h : cs ∈ orderedSplits input T U) :
    Partition U cs := by
  have ht := (Finset.mem_filter.mp ((mem_orderedSplits input T U cs).mp h)).2
  rw [Bool.and_eq_true] at ht
  exact (partitionTest_correct U cs).mp ht.1

theorem orderedSplitArity (input : TableInput G) (T : Comparisons V k)
    {U : Finset V} {cs : Finset (Finset V)} (h : cs ∈ orderedSplits input T U) :
    cs.card ≤ Fintype.card V := by
  have hp := orderedSplitPartition input T h
  calc
    cs.card = ∑ _A ∈ cs, 1 := by simp
    _ ≤ ∑ A ∈ cs, A.card := Finset.sum_le_sum (fun A hA => Finset.card_pos.mpr (hp.child_nonempty A hA))
    _ = U.card := (Finset.card_biUnion hp.disjoint).symm.trans (congrArg Finset.card hp.cover)
    _ ≤ _ := Finset.card_le_univ _

def chooseSplitBudget (field vertices roles cap : ℕ) : ℕ :=
  splitSlots vertices roles * (8 * field * (vertices + 1) + cap + 8 * field + 1) + 4 * field

theorem chooseSplitWithWork_le (field : ℕ) (input : TableInput G) (T : Comparisons V k)
    (tryRun : TryJoinRun V k) (trie : EncodedRowTrie) (U : Finset V) (ds : List (Demand V k))
    (cap : ℕ) (hTry : ∀ cs ∈ orderedSplits input T U, cs.card ≤ 2 * k + 1 →
      (tryRun trie U ds cs).2 ≤ cap) :
    (chooseSplitWithWork field tryRun trie U ds (orderedSplits input T U)).2 ≤
      chooseSplitBudget field (Fintype.card V) k cap := by
  let N := Fintype.card V
  let splits := orderedSplits input T U
  let price := 8 * field * (N + 1) + cap + 8 * field
  have hL : splits.length ≤ splitSlots N k := by
    rw [show splits = orderedSplits input T U from rfl, orderedSplits_length, splitSlots,
      ← cellDescription_card, ← splitDescription_card]
    exact inputSplits_bound T U
  unfold chooseSplitWithWork chooseSplitBudget
  dsimp only
  apply Nat.add_le_add_right
  refine (countedSearch_work (w := price) _ splits ?_).trans (Nat.mul_le_mul_right _ hL)
  intro cs hcs
  have hc := orderedSplitArity input T hcs
  have ha := Nat.mul_le_mul_left (8 * field) (Nat.add_le_add_right hc 1)
  split
  · rename_i h
    have := hTry cs hcs h
    unfold price N
    omega
  · unfold price N
    omega

def entryWithWork (field : ℕ) (tryJoin : TryJoinRun V k) : EntryRun V k :=
  fun trie U splits ds =>
    let valid := validEndpointsWithWork field U ds
    if valid.1 then
      let terminal := trivialRowWithWork field ds
      let before := valid.2 + terminal.2 + 8 * field
      if terminal.1 then (true, before)
      else
        let chosen := chooseSplitWithWork field tryJoin trie U ds splits
        (chosen.1.isSome, before + chosen.2 + 4 * field)
    else (false, valid.2 + 4 * field)

theorem entryWithWork_result (field : ℕ) (M : CountingMachine) (level : Option ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (width sparseLimit : ℕ)
    (tryRun : TryJoinRun V k) (trie : EncodedRowTrie) (U : Finset V)
    (ds : List (Demand V k)) (splits : List (Finset (Finset V)))
    (hTry : ∀ cs ∈ splits, cs.card ≤ 2 * k + 1 →
      (tryRun trie U ds cs).1 = tryJoin M level input index trie ds cs width sparseLimit) :
    (entryWithWork field tryRun trie U splits ds).1 =
      entryOn M level input index width sparseLimit trie U splits ds := by
  unfold entryWithWork entryOn
  dsimp only
  simp only [validEndpointsWithWork_result, trivialRowWithWork_result, chooseSplitWithWork_result,
    ← findSomeTest_eq_find', findSomeTest_isSome']
  have h : splits.any (fun cs => decide (cs.card ≤ 2 * k + 1) && (tryRun trie U ds cs).1) =
      splits.any (fun cs => decide (cs.card ≤ 2 * k + 1) &&
        tryJoin M level input index trie ds cs width sparseLimit) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    apply exists_congr
    intro cs
    apply and_congr_right
    intro hs
    by_cases hArity : cs.card ≤ 2 * k + 1
    · simp [hArity, hTry cs hs hArity]
    · simp [hArity]
  cases he : validEndpoints U ds <;>
    cases ht : ds.all (fun d => decide (d.2.1 = d.2.2)) <;> simp [he, ht, h]

def entryBudget (field vertices roles width cap : ℕ) : ℕ :=
  validEndpointBudget field vertices width + (width * (6 * field) + field) +
    chooseSplitBudget field vertices roles cap + 12 * field

theorem entryWithWork_le (field : ℕ) (input : TableInput G) (T : Comparisons V k)
    (tryRun : TryJoinRun V k) (trie : EncodedRowTrie) (U : Finset V) (ds : List (Demand V k))
    (width : ℕ) (hd : ds.length ≤ width) (cap : ℕ)
    (hTry : ∀ cs ∈ orderedSplits input T U, cs.card ≤ 2 * k + 1 →
      (tryRun trie U ds cs).2 ≤ cap) :
    (entryWithWork field tryRun trie U (orderedSplits input T U) ds).2 ≤
      entryBudget field (Fintype.card V) k width cap := by
  have hValid := validEndpointsWithWork_le field U ds (Finset.card_le_univ U) hd
  have hSplit := chooseSplitWithWork_le field input T tryRun trie U ds cap hTry
  have hTerminal : (trivialRowWithWork field ds).2 ≤ width * (6 * field) + field := by
    unfold trivialRowWithWork
    refine (allRun_work field (3 * field) _ ds (fun _ _ => le_rfl)).trans ?_
    rw [show 3 * field + 3 * field = 6 * field by ring]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _
  unfold entryWithWork entryBudget
  dsimp only
  split
  · split <;> omega
  · omega

private def rowKeyWithWork (field : ℕ) (ds : List (Demand V k)) : Run (Finset (Demand V k)) :=
  dedupSetRun field (fun d e : Demand V k => (decide (d = e), 8 * field)) (fun _ _ => rfl) ds

@[simp] private theorem rowKeyWithWork_result (field : ℕ) (ds : List (Demand V k)) :
    (rowKeyWithWork field ds).1 = ds.toFinset := by simp [rowKeyWithWork]

private def rowTestWithWork (field : ℕ) (entry : EntryRun V k)
    (trie : EncodedRowTrie) (U : Finset V) (D : Finset (Demand V k))
    (splits : List (Finset (Finset V))) (ds : List (Demand V k)) :
    Run (Option (List (Demand V k))) :=
  let key := rowKeyWithWork field ds
  let agrees := sameFinsetRun field (8 * field) key.1 D
  let before := key.2 + agrees.2 + 5 * field
  if agrees.1 then
    let hit := entry trie U splits ds
    (if hit.1 then some ds else none, before + hit.2 + 4 * field)
  else (none, before)

@[simp] private theorem rowTestWithWork_result (field : ℕ) (entry : EntryRun V k)
    (trie : EncodedRowTrie) (U : Finset V) (D : Finset (Demand V k))
    (splits : List (Finset (Finset V))) (ds : List (Demand V k)) :
    (rowTestWithWork field entry trie U D splits ds).1 =
      if decide (ds.toFinset = D) && (entry trie U splits ds).1 then some ds else none := by
  by_cases h : ds.toFinset = D <;> simp [rowTestWithWork, h]

/-- Select the next replay action through the measured list builds and
short-circuit searches. The ready-stage sweep supplies the same prior trie
as the decision. Reusing the ordered splits saves their second construction. -/
def selectReplayWithWork (field : ℕ) (input : TableInput G) (T : Comparisons V k) (width : ℕ)
    (sweep : ℕ → Run EncodedRowTrie) (tryRun : TryJoinRun V k) (traceRun : TraceJoinRun V k)
    (U : Finset V) (D : Finset (Demand V k)) : Run (Option (ReplaySelection V k)) :=
  let table := sweep U.card
  let splits := orderedSplitsRun field input T U
  let rows := demandListsRun field width input U
  let chosen := countedSearch (rowTestWithWork field (entryWithWork field tryRun) table.1 U D splits.1) rows.1
  let before := table.2 + splits.2 + rows.2 + chosen.2 + 8 * field * (U.card + 1) + 8 * field
  match chosen.1 with
  | none => (none, before)
  | some ds =>
    let terminal := trivialRowWithWork field ds
    let rowWork := before + terminal.2 + 6 * field
    if terminal.1 then (some (.leaf fun d => [d.2.1]), rowWork)
    else
      let split := chooseSplitWithWork field tryRun table.1 U ds splits.1
      let splitWork := rowWork + split.2 + 6 * field
      match split.1 with
      | none => (none, splitWork)
      | some children =>
        let out := traceRun table.1 U ds children
        (out.1.map (.join ds children), splitWork + out.2 + 6 * field)

theorem selectReplayWithWork_result (field : ℕ) (M : CountingMachine) (level : Option ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k) (width sparseLimit : ℕ)
    (sweep : ℕ → Run EncodedRowTrie) (tryRun : TryJoinRun V k) (traceRun : TraceJoinRun V k)
    (U : Finset V) (D : Finset (Demand V k))
    (hSweep : (sweep U.card).1 = stages M level input index T width sparseLimit U.card)
    (hTry : ∀ ds, ∀ cs ∈ orderedSplits input T U, cs.card ≤ 2 * k + 1 →
      (tryRun (sweep U.card).1 U ds cs).1 =
        tryJoin M level input index (sweep U.card).1 ds cs width sparseLimit)
    (hTrace : ∀ ds, ∀ cs ∈ orderedSplits input T U, cs.card ≤ 2 * k + 1 →
      (traceRun (sweep U.card).1 U ds cs).1 =
        traceJoin M level input index (sweep U.card).1 ds cs width sparseLimit) :
    (selectReplayWithWork field input T width sweep tryRun traceRun U D).1 =
      selectReplay M level input index T width sparseLimit U D := by
  let trie := (sweep U.card).1
  let splits := orderedSplits input T U
  let rows := demandLists input width U
  have hEntry (ds : List (Demand V k)) :
      (entryWithWork field tryRun trie U splits ds).1 =
        entryOn M level input index width sparseLimit trie U splits ds :=
    entryWithWork_result field M level input index width sparseLimit tryRun trie U ds splits (hTry ds)
  unfold selectReplayWithWork
  dsimp only
  dsimp only [trie, splits] at hEntry
  simp only [orderedSplitsRun_result, demandListsRun_result, countedSearch_result, rowTestWithWork_result,
    hEntry, findSomeTest_eq_find', trivialRowWithWork_result, chooseSplitWithWork_result]
  rw [selectReplay_choice, ← hSweep]
  dsimp only
  let row := rows.find? (fun ds => decide (ds.toFinset = D) &&
    entryOn M level input index width sparseLimit trie U splits ds)
  rw [show (demandLists input width U).find? (fun ds => decide (ds.toFinset = D) &&
    entryOn M level input index width sparseLimit (sweep U.card).1 U (orderedSplits input T U) ds) = row from rfl]
  cases hRow : row with
  | none => rfl
  | some ds =>
    dsimp only [Option.bind_some]
    split
    · rfl
    · have hSplit :
          splits.find? (fun cs => decide (cs.card ≤ 2 * k + 1) && (tryRun trie U ds cs).1) =
            splits.find? (fun cs => decide (cs.card ≤ 2 * k + 1) &&
              tryJoin M level input index trie ds cs width sparseLimit) := by
        apply List.find?_congr
        intro cs hcs
        by_cases h : cs.card ≤ 2 * k + 1
        · simpa [h] using hTry ds cs hcs h
        · simp [h]
      rw [hSplit]
      cases hChoice : splits.find? (fun cs => decide (cs.card ≤ 2 * k + 1) &&
        tryJoin M level input index trie ds cs width sparseLimit) with
      | none => rfl
      | some cs =>
        have hcs := List.mem_of_find?_eq_some hChoice
        have ht := List.find?_some hChoice
        rw [Bool.and_eq_true, decide_eq_true_eq] at ht
        simp only [hTrace ds cs hcs ht.1]
        exact Option.map_eq_bind

def replayRowProbeBudget (field vertices roles width entryCap : ℕ) : ℕ :=
  let span := max width (roles * vertices * vertices)
  ((width + 1) ^ 2 * (14 * field) + 3 * field) +
    (2 * span * (span * (11 * field) + 5 * field) + 3 * field) + entryCap + 9 * field

private theorem rowTestWithWork_le (field : ℕ) (entry : EntryRun V k) (trie : EncodedRowTrie)
    (U : Finset V) (D : Finset (Demand V k)) (splits : List (Finset (Finset V)))
    (ds : List (Demand V k)) (width entryCap : ℕ)
    (hd : ds.length ≤ width) (he : (entry trie U splits ds).2 ≤ entryCap) :
    (rowTestWithWork field entry trie U D splits ds).2 ≤
      replayRowProbeBudget field (Fintype.card V) k width entryCap := by
  let N := Fintype.card V
  let span := max width (k * N * N)
  let key := rowKeyWithWork field ds
  let comparison := sameFinsetRun field (8 * field) key.1 D
  have hDK : D.card ≤ k * N * N := by
    have h := Finset.card_le_univ D
    simpa [Demand, Fintype.card_prod, Nat.mul_assoc] using h
  have hK : key.1.card ≤ span := by
    rw [rowKeyWithWork_result]
    exact (List.toFinset_card_le (l := ds)).trans (hd.trans (le_max_left _ _))
  have hD : D.card ≤ span := hDK.trans (le_max_right _ _)
  have hc := sameFinsetRun_work field (8 * field) key.1 D hK hD
  rw [show 8 * field + 3 * field = 11 * field by ring] at hc
  have hk : key.2 ≤ (width + 1) ^ 2 * (14 * field) + 3 * field := by
    unfold key rowKeyWithWork
    refine (dedupSetRun_work field (8 * field) _ _ ds (fun _ _ _ _ => le_rfl)).trans ?_
    rw [show 8 * field + 6 * field = 14 * field by ring]
    gcongr
  unfold rowTestWithWork replayRowProbeBudget
  dsimp only
  change ((if comparison.1 then _ else _) : Run (Option (List (Demand V k)))).2 ≤ _
  change comparison.2 ≤ _ at hc
  dsimp only [comparison, key, span, N] at hk hc
  split <;> omega

def selectReplayBudget (field N k width sweepCap tryCap traceCap : ℕ) : ℕ :=
  let rows := (k * N ^ 2 + 1) ^ width
  let rowTest := replayRowProbeBudget field N k width (entryBudget field N k width tryCap)
  sweepCap + orderedSplitsBudget field N k + demandListsBudget field N k width +
    rows * (rowTest + 1) + 8 * field * (N + 1) + (width * (6 * field) + field) +
    chooseSplitBudget field N k tryCap + traceCap + 26 * field

set_option maxHeartbeats 1000000 in
theorem selectReplayWithWork_le (field : ℕ) (input : TableInput G) (T : Comparisons V k)
    (width : ℕ) (sweep : ℕ → Run EncodedRowTrie) (tryRun : TryJoinRun V k) (traceRun : TraceJoinRun V k)
    (U : Finset V) (D : Finset (Demand V k)) (sweepCap tryCap traceCap : ℕ)
    (hSweep : (sweep U.card).2 ≤ sweepCap)
    (hTry : ∀ ds ∈ demandLists input width U, ∀ cs ∈ orderedSplits input T U, cs.card ≤ 2 * k + 1 →
      (tryRun (sweep U.card).1 U ds cs).2 ≤ tryCap)
    (hTrace : ∀ ds ∈ demandLists input width U, ∀ cs ∈ orderedSplits input T U, cs.card ≤ 2 * k + 1 →
      (traceRun (sweep U.card).1 U ds cs).2 ≤ traceCap) :
    (selectReplayWithWork field input T width sweep tryRun traceRun U D).2 ≤
      selectReplayBudget field (Fintype.card V) k width sweepCap tryCap traceCap := by
  let N := Fintype.card V
  let trie := (sweep U.card).1
  let splits := orderedSplitsRun field input T U
  let rows := demandListsRun field width input U
  let entry := entryWithWork field tryRun
  let test := rowTestWithWork field entry trie U D splits.1
  let chosen := countedSearch test rows.1
  let cap := replayRowProbeBudget field N k width (entryBudget field N k width tryCap)
  have hSplits := orderedSplitsRun_work field input T U
  have hRows := demandListsRun_work field width input U
  have hCard := Nat.mul_le_mul_left (8 * field) (Nat.add_le_add_right (Finset.card_le_univ U) 1)
  have hChoose : chosen.2 ≤ (k * N ^ 2 + 1) ^ width * (cap + 1) := by
    apply (countedSearch_work _ _ cap ?_).trans
    · rw [show rows.1 = demandLists input width U from demandListsRun_result ..]
      exact Nat.mul_le_mul_right _ (entry_slots input width U)
    · intro ds hs
      change ds ∈ rows.1 at hs
      rw [show rows.1 = demandLists input width U from demandListsRun_result ..] at hs
      have hd := (demandLists_spec input hs).2.1
      have he := entryWithWork_le field input T tryRun trie U ds width hd tryCap (hTry ds hs)
      unfold test
      rw [show splits.1 = orderedSplits input T U from orderedSplitsRun_result ..]
      exact rowTestWithWork_le field entry trie U D _ ds width _ hd he
  unfold selectReplayWithWork selectReplayBudget
  change ((match chosen.1 with | none => _ | some ds => _) : Run (Option (ReplaySelection V k))).2 ≤ _
  change splits.2 ≤ _ at hSplits
  change rows.2 ≤ _ at hRows
  dsimp only [chosen, test, entry, trie, splits, rows, N, cap] at hChoose hSplits hRows
  cases hR : chosen.1 with
  | none => dsimp only; omega
  | some ds =>
    have hf : (rows.1.find? fun ds => decide (ds.toFinset = D) && (entry trie U splits.1 ds).1) = some ds := by
      change (countedSearch test rows.1).1 = some ds at hR
      simpa only [countedSearch_result, test, rowTestWithWork_result, findSomeTest_eq_find'] using hR
    have hDs := List.mem_of_find?_eq_some hf
    rw [show rows.1 = demandLists input width U from demandListsRun_result ..] at hDs
    have hd := (demandLists_spec input hDs).2.1
    have ht : (trivialRowWithWork field ds).2 ≤ width * (6 * field) + field := by
      unfold trivialRowWithWork
      refine (allRun_work field (3 * field) _ ds (fun _ _ => le_rfl)).trans ?_
      rw [show 3 * field + 3 * field = 6 * field by ring]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _
    dsimp only
    split
    · omega
    · let splitRun := chooseSplitWithWork field tryRun trie U ds splits.1
      have hSplit : splitRun.2 ≤ chooseSplitBudget field N k tryCap := by
        unfold splitRun
        rw [show splits.1 = orderedSplits input T U from orderedSplitsRun_result ..]
        exact chooseSplitWithWork_le field input T tryRun trie U ds tryCap (hTry ds hDs)
      dsimp only [splitRun, splits, trie, N] at hSplit
      change ((match splitRun.1 with | none => _ | some cs => _) : Run (Option (ReplaySelection V k))).2 ≤ _
      cases hChoice : splitRun.1 with
      | none => dsimp only; omega
      | some cs =>
        have hFound := (chooseSplitWithWork_result field tryRun trie U ds splits.1).symm.trans hChoice
        have hMem := List.mem_of_find?_eq_some hFound
        rw [show splits.1 = orderedSplits input T U from orderedSplitsRun_result ..] at hMem
        have hArity := List.find?_some hFound
        rw [Bool.and_eq_true, decide_eq_true_eq] at hArity
        have hPrice := hTrace ds hDs cs hMem hArity.1
        dsimp only
        omega

end DSPP.Sparse.EncodedTable
