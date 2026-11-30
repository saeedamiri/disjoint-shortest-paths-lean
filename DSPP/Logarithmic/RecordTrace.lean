import DSPP.Logarithmic.EnumerationTrace

namespace DSPP.Logarithmic

open Instance

section SetRecords

variable {α : Type*} [DecidableEq α]

private def fullAny (test : α → Bool) : List α → Bool
  | [] => false
  | a :: as =>
    let tail := fullAny test as
    test a || tail

omit [DecidableEq α] in
private theorem fullAny_result (test : α → Bool) (xs : List α) : fullAny test xs = xs.any test := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [fullAny, ih]

private def fullSubset (ys : List α) : List α → Bool
  | [] => true
  | a :: as =>
    let tail := fullSubset ys as
    fullAny (fun b => decide (a = b)) ys && tail

private theorem fullSubset_result (xs ys : List α) :
    fullSubset ys xs = true ↔ ∀ x ∈ xs, x ∈ ys := by
  induction xs with
  | nil => simp [fullSubset]
  | cons a xs ih =>
    simp only [fullSubset, fullAny_result, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq,
      ih, List.mem_cons]
    grind

private def listSubsetProbe (xs ys : List α) : Bool × Nat :=
  (fullSubset ys xs, xs.length * (ys.length + 1))

private theorem listSubsetProbe_result (xs ys : List α) :
    (listSubsetProbe xs ys).1 = true ↔ ∀ x ∈ xs, x ∈ ys := by
  exact fullSubset_result xs ys

private theorem listSubsetProbe_perm (xs xs' ys ys' : List α) (hx : xs.Perm xs') (hy : ys.Perm ys') :
    listSubsetProbe xs ys = listSubsetProbe xs' ys' := by
  apply Prod.ext
  · rw [Bool.eq_iff_iff, listSubsetProbe_result, listSubsetProbe_result]
    simp only [hx.mem_iff, hy.mem_iff]
  · simp only [listSubsetProbe, hx.length_eq, hy.length_eq]

/-- A subset probe compares each candidate record with the entries of the
other list, with one additional loop visit per candidate. The bound is
independent of the order of the underlying records. -/
def subsetRecordProbe (xs ys : Multiset α) : Bool × Nat :=
  Quot.liftOn₂ xs ys listSubsetProbe
    (fun a b₁ b₂ hb => listSubsetProbe_perm a a b₁ b₂ (List.Perm.refl a) hb)
    (fun a₁ a₂ b ha => listSubsetProbe_perm a₁ a₂ b b ha (List.Perm.refl b))

theorem subsetRecordProbe_result (xs ys : Multiset α) :
    (subsetRecordProbe xs ys).1 = true ↔ ∀ x ∈ xs, x ∈ ys := by
  refine Quotient.inductionOn₂ xs ys fun a b => ?_
  exact listSubsetProbe_result a b

theorem subsetRecordProbe_visits (xs ys : Multiset α) :
    (subsetRecordProbe xs ys).2 = xs.card * (ys.card + 1) := by
  refine Quotient.inductionOn₂ xs ys fun _ _ => rfl

def setRecordProbe (xs ys : Finset α) : Bool × Nat :=
  let ab := subsetRecordProbe xs.val ys.val
  let ba := subsetRecordProbe ys.val xs.val
  (ab.1 && ba.1, 1 + ab.2 + ba.2)

theorem setRecordProbe_result (xs ys : Finset α) : (setRecordProbe xs ys).1 = decide (xs = ys) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [setRecordProbe, Bool.and_eq_true, subsetRecordProbe_result]
  exact ⟨fun h => Finset.ext fun x => ⟨h.1 x, h.2 x⟩, fun h => by subst ys; simp⟩

theorem setRecordProbe_visits (xs ys : Finset α) {bound : Nat}
    (hx : xs.card ≤ bound) (hy : ys.card ≤ bound) :
    (setRecordProbe xs ys).2 ≤ 1 + 2 * bound * (bound + 1) := by
  unfold setRecordProbe
  simp only [subsetRecordProbe_visits]
  change 1 + xs.card * (ys.card + 1) + ys.card * (xs.card + 1) ≤ _
  have hab := Nat.mul_le_mul hx (Nat.add_le_add_right hy 1)
  have hba := Nat.mul_le_mul hy (Nat.add_le_add_right hx 1)
  rw [Nat.mul_assoc, two_mul]
  omega

end SetRecords

variable {V : Type*} [DecidableEq V] {k : Nat}

/-- Replay a lookup on the actual ordered row list. A probe reads the keys,
including their constituent records. Stored paths are shared by reference. -/
def rowRecordTrace (U : Finset V) (D : Finset (Demand V k))
    (rows : List (TableRow V k)) : Option (TableWitness V k) × Nat :=
  countedSearch (fun row =>
    let mask := setRecordProbe row.cell U
    let key := setRecordProbe row.demands D
    (if mask.1 && key.1 then some row.paths else none, mask.2 + key.2)) rows

theorem rowRecordTrace_result (U : Finset V) (D : Finset (Demand V k))
    (rows : List (TableRow V k)) : (rowRecordTrace U D rows).1 = readRows rows U D := by
  unfold rowRecordTrace readRows
  simp only [countedSearch_result, setRecordProbe_result, Bool.and_eq_true, decide_eq_true_eq]
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    by_cases h : row.cell = U ∧ row.demands = D
    · simp [h]
    · simpa [List.findSome?_cons, List.find?_cons, h] using ih

theorem rowRecordTrace_visits (U : Finset V) (D : Finset (Demand V k))
    (rows : List (TableRow V k)) {vertices demands : Nat}
    (hU : U.card ≤ vertices) (hD : D.card ≤ demands)
    (hrows : ∀ r ∈ rows, r.cell.card ≤ vertices ∧ r.demands.card ≤ demands) :
    (rowRecordTrace U D rows).2 ≤
      rows.length * (3 + 2 * vertices * (vertices + 1) + 2 * demands * (demands + 1)) := by
  let budget := (1 + 2 * vertices * (vertices + 1)) + (1 + 2 * demands * (demands + 1))
  have h : budget + 1 = 3 + 2 * vertices * (vertices + 1) + 2 * demands * (demands + 1) := by
    dsimp [budget]
    omega
  rw [← h]
  apply countedSearch_work
  intro row hm
  exact Nat.add_le_add (setRecordProbe_visits _ _ (hrows row hm).1 hU)
    (setRecordProbe_visits _ _ (hrows row hm).2 hD)

theorem allChains_length_le (code : List (ArcDemand V k)) (ds : List (Demand V k)) :
    (allChains code ds).length ≤ ds.length * (code.length + 1) := by
  have h (d : Demand V k) : (subChain code d).length ≤ code.length + 1 := by
    unfold subChain
    rw [← chainL_eq_zip]
    simp only [List.length_map, List.length_zip, List.length_cons, List.length_append]
    exact (min_le_right ..).trans (Nat.add_le_add_right (List.length_filterMap_le _ _) _)
  induction ds with
  | nil => simp [allChains]
  | cons d ds ih =>
    simp only [allChains, List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add (h d) ih).trans_eq (Nat.add_comm _ _)

variable [Fintype V] {G : Instance V k}

theorem earlier_row_demands_le (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (stage : Nat) : ∀ row ∈ earlier input W cells stage, row.demands.card ≤ W := by
  induction stage with
  | zero => simp [earlier]
  | succ stage ih =>
    intro row hm
    simp only [earlier, List.mem_append, List.mem_flatMap] at hm
    rcases hm with hm | ⟨U, _, hm⟩
    · exact ih row hm
    · unfold evaluateCell at hm
      obtain ⟨ds, hds, he⟩ := List.mem_filterMap.mp hm
      obtain ⟨R, _, rfl⟩ := Option.map_eq_some_iff.mp he
      exact (List.toFinset_card_le (l := ds)).trans (demandLists_spec input hds).2.1

/-- The split interpreter fetches each required child through the measured row
probe. The second lookup is skipped when the first key is absent. -/
def splitRecordTrace (input : TableInput G) (rows : List (TableRow V k)) (U A B : Finset V)
    (ds : List (Demand V k)) (code : List (ArcDemand V k)) : Option (TableWitness V k) × Nat :=
  if decide (ProperPartition U A B) && validCode input A B ds code then
    let subs := allChains code ds
    let left := rowRecordTrace A (leftDemands A subs) rows
    match left.1 with
    | none => (none, left.2)
    | some L =>
      let right := rowRecordTrace B (rightDemands A subs) rows
      (right.1.map (joinPaths A code L), left.2 + right.2)
  else (none, 0)

theorem splitRecordTrace_result (input : TableInput G) (rows : List (TableRow V k))
    (U A B : Finset V) (ds : List (Demand V k)) (code : List (ArcDemand V k)) :
    (splitRecordTrace input rows U A B ds code).1 = trySplit input (readRows rows) U A B ds code := by
  unfold splitRecordTrace trySplit
  split
  · dsimp only
    rw [rowRecordTrace_result]
    split
    · simp [*]
    · simp only [rowRecordTrace_result, *]
      cases readRows rows B (rightDemands A (allChains code ds)) <;> rfl
  · rfl

theorem splitRecordTrace_visits_of_rows (input : TableInput G) (W : Nat)
    (rows : List (TableRow V k)) (hrows : ∀ row ∈ rows, row.demands.card ≤ W)
    (U A B : Finset V) {ds : List (Demand V k)} (hds : ds.length ≤ W)
    {code : List (ArcDemand V k)} (hcode : code.length ≤ 2 * W) :
    let n := Fintype.card V
    let D := W * (2 * W + 1)
    (splitRecordTrace input rows U A B ds code).2 ≤
      2 * rows.length * (3 + 2 * n * (n + 1) + 2 * D * (D + 1)) := by
  let subs := allChains code ds
  let D := W * (2 * W + 1)
  have hkey : subs.length ≤ D := (allChains_length_le code ds).trans
    (Nat.mul_le_mul hds (Nat.add_le_add_right hcode 1))
  have hW : W ≤ D := Nat.le_mul_of_pos_right W (Nat.succ_pos _)
  have hr (row : TableRow V k) (hm : row ∈ rows) :
      row.cell.card ≤ Fintype.card V ∧ row.demands.card ≤ D :=
    ⟨Finset.card_le_univ _, (hrows row hm).trans hW⟩
  have hb {f : Demand V k → Bool} : (subs.filter f).toFinset.card ≤ D :=
    (List.toFinset_card_le (l := subs.filter f)).trans ((List.length_filter_le _ _).trans hkey)
  have hL := rowRecordTrace_visits A (leftDemands A subs) rows (Finset.card_le_univ A)
    (show (leftDemands A subs).card ≤ D from hb) hr
  have hR := rowRecordTrace_visits B (rightDemands A subs) rows (Finset.card_le_univ B)
    (show (rightDemands A subs).card ≤ D from hb) hr
  unfold splitRecordTrace
  dsimp only
  split
  · split
    · rw [two_mul, Nat.add_mul]
      exact hL.trans (Nat.le_add_right _ _)
    · rw [two_mul, Nat.add_mul]
      exact Nat.add_le_add hL hR
  · exact Nat.zero_le _

theorem splitRecordTrace_visits (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (stage : Nat) (U A B : Finset V) {ds : List (Demand V k)} (hds : ds.length ≤ W)
    {code : List (ArcDemand V k)} (hcode : code.length ≤ 2 * W) :
    let n := Fintype.card V
    let D := W * (2 * W + 1)
    (splitRecordTrace input (earlier input W cells stage) U A B ds code).2 ≤
      2 * (earlier input W cells stage).length * (3 + 2 * n * (n + 1) + 2 * D * (D + 1)) :=
  splitRecordTrace_visits_of_rows input W _ (earlier_row_demands_le input W cells stage) U A B hds hcode

/-- Share the generated crossing-code batch between its generation count and
the actual search. The callback implements the two child queries and returns
the work of the record probes that were reached. -/
def countedRecordSplits (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (rows : List (TableRow V k)) (U : Finset V) (ds : List (Demand V k)) :
    Option (TableWitness V k) × Nat :=
  let codes := tuplesWithWork (taggedAlphabet input ds) (2 * W)
  let search := countedSearch (fun A => countedSearch (fun B =>
    if decide (ProperPartition U A B) then
      countedSearch (splitRecordTrace input rows U A B ds) codes.1
    else (none, 0)) cells) cells
  (search.1, codes.2.2 + search.2)

theorem countedRecordSplits_result (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (rows : List (TableRow V k)) (U : Finset V) (ds : List (Demand V k)) (h : input.leaf U ds = none) :
    (countedRecordSplits input W cells rows U ds).1 =
      evaluateEntry input W cells (readRows rows) U ds := by
  unfold countedRecordSplits
  simp only [tuplesWithWork_eq, countedSearch_result, evaluateEntry, h]
  congr 1
  funext A
  congr 1
  funext B
  split <;> simp [countedSearch_result, splitRecordTrace_result, *]

def rowProbeFactor (n W : Nat) : Nat :=
  let D := W * (2 * W + 1)
  3 + 2 * n * (n + 1) + 2 * D * (D + 1)

theorem rowProbeFactor_pos (n W : Nat) : 1 ≤ rowProbeFactor n W := by
  simp only [rowProbeFactor]
  omega

theorem countedRecordSplits_work (input : TableInput G) (W : Nat) (cells : List (Finset V))
    (rows : List (TableRow V k)) (hrows : ∀ row ∈ rows, row.demands.card ≤ W)
    (U : Finset V) {ds : List (Demand V k)} (hds : ds.length ≤ W) :
    let codes := boundedTuples (taggedAlphabet input ds) (2 * W)
    let F := rowProbeFactor (Fintype.card V) W
    (countedRecordSplits input W cells rows U ds).2 ≤
      tupleRecords (taggedAlphabet input ds) (2 * W) +
        splitSlots cells.length (rows.length * F) codes.length := by
  simp only [countedRecordSplits, tuplesWithWork_eq]
  apply Nat.add_le_add_left
  let codes := boundedTuples (taggedAlphabet input ds) (2 * W)
  let F := rowProbeFactor (Fintype.card V) W
  let B := codes.length * (2 * (rows.length * F) + 1)
  have h : cells.length * (cells.length * (B + 1) + 1) =
      splitSlots cells.length (rows.length * F) codes.length := by
    unfold splitSlots B
    ring
  rw [← h]
  apply countedSearch_work
  intro A _
  apply countedSearch_work
  intro C _
  split
  · apply countedSearch_work
    intro code hc
    have hcode := (mem_boundedTuples.mp hc).1
    simpa only [F, rowProbeFactor, mul_assoc] using
      splitRecordTrace_visits_of_rows input W rows hrows U A C hds hcode
  · exact Nat.zero_le _

theorem splitSlots_refine (m rows codes factor : Nat) (h : 1 ≤ factor) :
    splitSlots m (rows * factor) codes ≤ splitSlots m rows codes * factor := by
  unfold splitSlots
  rw [Nat.add_mul, Nat.mul_assoc (m ^ 2), Nat.add_mul, Nat.one_mul,
    Nat.mul_assoc codes, Nat.add_mul, Nat.one_mul]
  simp only [Nat.mul_assoc]
  gcongr
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left m h

end DSPP.Logarithmic
