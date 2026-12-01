import DSPP.Sparse.SolverOuterSelect
import DSPP.Sparse.SolverReplayCharge

namespace DSPP.Sparse.EncodedTable

open Instance Logarithmic Structural CrossingPattern

variable {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} {G : Instance V k}

private def productWithWork {α β γ : Type*} (field : ℕ) (f : α → β → γ)
    (xs : List α) (ys : List β) : Run (List γ) :=
  let rows := mapRun field (fun a => mapRun field (fun b => (f a b, 8 * field)) ys) xs
  let out := flattenRun field rows.1
  (out.1, rows.2 + out.2)

@[simp] private theorem productWithWork_result {α β γ : Type*} (field : ℕ) (f : α → β → γ)
    (xs : List α) (ys : List β) :
    (productWithWork field f xs ys).1 = xs.flatMap (fun a => ys.map (f a)) := by
  simp [productWithWork, List.flatMap_def]

def productBudget (field height width : ℕ) : ℕ :=
  (height * (18 * width + 11) + 2) * field

private theorem productWithWork_le {α β γ : Type*} (field : ℕ) (f : α → β → γ)
    (xs : List α) (ys : List β) :
    (productWithWork field f xs ys).2 ≤ productBudget field xs.length ys.length := by
  let step := fun a => mapRun field (fun b => (f a b, 8 * field)) ys
  let rows := mapRun field step xs
  have hr := mapRun_work field (ys.length * (8 * field + 5 * field) + field)
    step xs (fun a _ => mapRun_work field (8 * field) _ ys (fun _ _ => le_rfl))
  have hL : rows.1.length = xs.length := by simp [rows]
  have hf := flattenRun_work field ys.length rows.1 (by
    simp only [rows, mapRun_result, List.mem_map]
    rintro zs ⟨a, _, rfl⟩
    simp [step])
  rw [hL] at hf
  unfold productWithWork productBudget
  exact (Nat.add_le_add hr hf).trans_eq (by ring)

private def tagAlphabetWithWork (field : ℕ) (ds : List (Demand V k)) (cs : List (Finset V)) :
    Run (List (CrossingTag V k)) :=
  let pairs := productWithWork field Prod.mk cs cs
  let tags := productWithWork field (fun d (q : Finset V × Finset V) => (d, q.1, q.2)) ds pairs.1
  (tags.1, pairs.2 + tags.2)

omit [Fintype V] [DecidableEq V] in
@[simp] private theorem tagAlphabetWithWork_result (field : ℕ)
    (ds : List (Demand V k)) (cs : List (Finset V)) :
    (tagAlphabetWithWork field ds cs).1 = alphabet ds cs := by
  unfold tagAlphabetWithWork alphabet
  dsimp only
  simp only [productWithWork_result, List.map_flatMap, List.map_map, Function.comp_def]

private theorem productWithWork_length {α β γ : Type*} (field : ℕ) (f : α → β → γ)
    (xs : List α) (ys : List β) :
    (productWithWork field f xs ys).1.length = xs.length * ys.length := by
  rw [productWithWork_result]
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, ih, Nat.add_mul, Nat.add_comm]

omit [Fintype V] [DecidableEq V] in
private theorem tagAlphabetWithWork_le (field : ℕ) (ds : List (Demand V k)) (cs : List (Finset V))
    {width arity : ℕ} (hD : ds.length ≤ width) (hC : cs.length ≤ arity) :
    (tagAlphabetWithWork field ds cs).2 ≤
      productBudget field arity arity + productBudget field width (arity ^ 2) := by
  let pairs := productWithWork field Prod.mk cs cs
  have hp := productWithWork_le field Prod.mk cs cs
  have hLen : pairs.1.length ≤ arity ^ 2 := by
    rw [productWithWork_length, pow_two]
    exact Nat.mul_le_mul hC hC
  have ht := productWithWork_le field (fun d (q : Finset V × Finset V) => (d, q.1, q.2)) ds pairs.1
  refine (Nat.add_le_add hp ht).trans ?_
  unfold productBudget
  gcongr

variable (field : ℕ) (M : CountingMachine) (degree : ℕ) (level : Option ℕ)
  (input : TableInput G) (index : V ≃ Fin n) (width sparseLimit : ℕ)

private def initialPatternWithWork (trie : EncodedRowTrie) (ds : List (Demand V k))
    (arity : ℕ) (cs : List (Finset V)) (p : CrossingPattern V k) : Run Bool :=
  let selected := joinLevel level arity
  let groups := (selected.map M.groups).getD 1
  let setup := bitPatternSetup (n := n) (k := k) width (max (2 * width) sparseLimit) groups trie
  if p.check ds cs width then
    let E := encode input index trie p ds cs
    let counted := E.observeBitCount M degree selected (arcIdentifierBits input) E
    (decide (0 < counted.1), setup + counted.2)
  else (false, setup)

private theorem initialPatternWithWork_result (trie : EncodedRowTrie) (ds : List (Demand V k))
    (arity : ℕ) (cs : List (Finset V)) (p : CrossingPattern V k) :
    (initialPatternWithWork M degree level input index width sparseLimit trie ds arity cs p).1 =
      patternTest M (joinLevel level arity) input index trie ds cs width p := by
  cases h : p.check ds cs width <;>
    simp [initialPatternWithWork, patternTest, h, EncodedFactors.observeBitCount_result]

private theorem initialPatternWithWork_bound (trie : EncodedRowTrie) (ds : List (Demand V k))
    (U : Finset V) (children : Finset (Finset V)) (p : CrossingPattern V k) :
    (initialPatternWithWork M degree level input index width sparseLimit trie ds children.card
      (listedChildren input children) p).2 =
      bitTrial M degree level input index width sparseLimit trie U ds children p := by
  unfold initialPatternWithWork bitTrial
  dsimp only
  split <;> simp

def choosePatternWithWork (trie : EncodedRowTrie) (ds : List (Demand V k))
    (children : Finset (Finset V)) : Run (Option (CrossingPattern V k)) :=
  let cs := listedChildrenWithWork field input children
  let tags := tagAlphabetWithWork field ds cs.1
  let limit := joinLimit children.card width sparseLimit
  let candidates := tupleRun field tags.1 limit
  let result := countedSearch (fun p =>
    let tested := initialPatternWithWork M degree level input index width sparseLimit trie ds children.card cs.1 p
    (if tested.1 then some p else none, tested.2 + 8 * field)) candidates.1
  (result.1, cs.2 + tags.2 + candidates.2 + result.2 + 16 * field)

theorem choosePatternWithWork_result (trie : EncodedRowTrie) {U : Finset V} (ds : List (Demand V k))
    {cs : Finset (Finset V)} (hp : Partition U cs) :
    (choosePatternWithWork field M degree level input index width sparseLimit trie ds cs).1 =
      (CrossingPattern.enumerate ds (listedChildren input cs) (joinLimit cs.card width sparseLimit)).find?
        (patternTest M (joinLevel level cs.card) input index trie ds (listedChildren input cs) width) := by
  unfold choosePatternWithWork CrossingPattern.enumerate
  simp only [countedSearch_result, listedChildrenWithWork_result field input hp, tupleRun_result,
    tagAlphabetWithWork_result, initialPatternWithWork_result]
  induction boundedTuples (alphabet ds (listedChildren input cs)) (joinLimit cs.card width sparseLimit) with
  | nil => rfl
  | cons p ps ih =>
    cases h : patternTest M (joinLevel level cs.card) input index trie ds (listedChildren input cs) width p <;>
      simp [List.findSome?, h, ih]

def measuredTryJoin : TryJoinRun V k :=
  fun trie _ ds cs =>
    let chosen := choosePatternWithWork field M degree level input index width sparseLimit trie ds cs
    (chosen.1.isSome, chosen.2 + 4 * field)

theorem measuredTryJoin_result (trie : EncodedRowTrie) {U : Finset V} (ds : List (Demand V k))
    {cs : Finset (Finset V)} (hp : Partition U cs) :
    (measuredTryJoin field M degree level input index width sparseLimit trie U ds cs).1 =
      tryJoin M level input index trie ds cs width sparseLimit := by
  simp [measuredTryJoin, choosePatternWithWork_result field M degree level input index width sparseLimit trie ds hp,
    tryJoin, List.isSome_find?]

def choosePatternBudget (field vertices roles width sparseLimit trialCap : ℕ) : ℕ :=
  let arity := 2 * roles + 1
  let alphabetSize := width * arity ^ 2
  let bound := max (2 * width) sparseLimit
  let slots := patternSlots roles width sparseLimit
  listedChildrenBudget field vertices arity + productBudget field arity arity + productBudget field width (arity ^ 2) +
    16 * field * ((bound + 1) * slots + bound * alphabetSize) +
    slots * (trialCap + 8 * field + 1) + 16 * field

theorem choosePatternWithWork_le (trie : EncodedRowTrie) {U : Finset V} (ds : List (Demand V k))
    {children : Finset (Finset V)} (hp : Partition U children) (hc : children.card ≤ 2 * k + 1)
    (hd : ds.length ≤ width) (B : ℕ)
    (hTrial : ∀ p ∈ CrossingPattern.enumerate ds (listedChildren input children)
        (joinLimit children.card width sparseLimit),
      bitTrial M degree level input index width sparseLimit trie U ds children p ≤ B) :
    (choosePatternWithWork field M degree level input index width sparseLimit trie ds children).2 ≤
      choosePatternBudget field (Fintype.card V) k width sparseLimit B := by
  let cs := listedChildrenWithWork field input children
  let tags := tagAlphabetWithWork field ds cs.1
  let limit := joinLimit children.card width sparseLimit
  let tuples := tupleRun field tags.1 limit
  let arity := 2 * k + 1
  let bound := max (2 * width) sparseLimit
  let slots := patternSlots k width sparseLimit
  let A := width * arity ^ 2
  have hl : cs.1 = listedChildren input children := listedChildrenWithWork_result field input hp
  have hc' : cs.1.length ≤ arity := by rw [hl, listedChildren_length input hp]; exact hc
  have hC := listedChildrenWithWork_le field input children hc
  have hT := tagAlphabetWithWork_le field ds cs.1 hd hc'
  have ha : tags.1.length ≤ A := by rw [tagAlphabetWithWork_result, length_alphabet]; unfold A; gcongr
  have hLimit : limit ≤ bound := by
    unfold limit joinLimit bound
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hSlots : (tags.1.length + 1) ^ limit ≤ slots := by
    unfold slots patternSlots
    exact (Nat.pow_le_pow_left (Nat.add_le_add_right ha 1) _).trans (Nat.pow_le_pow_right (by positivity) hLimit)
  have hGen := tupleRun_work field tags.1 limit
  have hTuple := (tupleRecords_le tags.1 limit).trans (Nat.mul_le_mul (Nat.add_le_add_right hLimit 1) hSlots)
  have hGenerate : tuples.2 ≤ 16 * field * ((bound + 1) * slots + bound * A) :=
    hGen.trans (Nat.mul_le_mul_left _ (Nat.add_le_add hTuple (Nat.mul_le_mul hLimit ha)))
  let test := fun p =>
    let tested := initialPatternWithWork M degree level input index width sparseLimit trie ds children.card cs.1 p
    (if tested.1 then some p else none, tested.2 + 8 * field)
  have hScan := countedSearch_work test tuples.1 (B + 8 * field) (fun p hpMem => by
    have hMem : p ∈ CrossingPattern.enumerate ds (listedChildren input children) limit := by
      simpa only [tuples, tupleRun_result, tags, tagAlphabetWithWork_result, hl, CrossingPattern.enumerate] using hpMem
    unfold test
    dsimp only
    rw [hl, initialPatternWithWork_bound M degree level input index width sparseLimit trie ds U children p]
    exact Nat.add_le_add_right (hTrial p hMem) _)
  have hLength : tuples.1.length ≤ slots := by
    rw [show tuples.1 = boundedTuples tags.1 limit from tupleRun_result field tags.1 limit]
    exact (length_boundedTuples tags.1 limit).trans hSlots
  have hScan' := hScan.trans (Nat.mul_le_mul_right _ hLength)
  unfold choosePatternWithWork choosePatternBudget
  change cs.2 + tags.2 + tuples.2 + (countedSearch test tuples.1).2 + 16 * field ≤ _
  change cs.2 ≤ _ at hC
  change tags.2 ≤ _ at hT
  apply (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hC hT) hGenerate) hScan') _).trans_eq
  dsimp only [arity, bound, slots, A]
  ring

def measuredTryJoinBudget (field vertices roles width sparseLimit trialCap : ℕ) : ℕ :=
  choosePatternBudget field vertices roles width sparseLimit trialCap + 4 * field

theorem measuredTryJoin_le (trie : EncodedRowTrie) {U : Finset V} (ds : List (Demand V k))
    {children : Finset (Finset V)} (hp : Partition U children) (hc : children.card ≤ 2 * k + 1)
    (hd : ds.length ≤ width) (B : ℕ)
    (hTrial : ∀ p ∈ CrossingPattern.enumerate ds (listedChildren input children)
        (joinLimit children.card width sparseLimit),
      bitTrial M degree level input index width sparseLimit trie U ds children p ≤ B) :
    (measuredTryJoin field M degree level input index width sparseLimit trie U ds children).2 ≤
      measuredTryJoinBudget field (Fintype.card V) k width sparseLimit B :=
  Nat.add_le_add_right
    (choosePatternWithWork_le field M degree level input index width sparseLimit trie ds hp hc hd B hTrial) _

/-- This read follows the requested index through the retained list.
The offset is the number of skipped list cells. -/
private def listReadWithWork {α : Type*} (field : ℕ) :
    (xs : List α) → Fin xs.length → Run α
  | [], i => Fin.elim0 i
  | a :: xs, i => Fin.cases (a, 4 * field)
      (fun j => let rest := listReadWithWork field xs j; (rest.1, rest.2 + 5 * field)) i

@[simp] private theorem listReadWithWork_result {α : Type*} (field : ℕ) (xs : List α) (i : Fin xs.length) :
    (listReadWithWork field xs i).1 = xs.get i := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons a xs ih => exact Fin.cases rfl (fun j => ih j) i

private theorem listGet_cast {α : Type*} {xs ys : List α} (h : xs = ys) (i : Fin ys.length) :
    xs.get (Fin.cast (congrArg List.length h).symm i) = ys.get i := by
  cases h
  rfl

private theorem listReadWithWork_le {α : Type*} (field : ℕ) (xs : List α) (i : Fin xs.length) :
    (listReadWithWork field xs i).2 ≤ xs.length * (5 * field) := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons a xs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change 4 * field ≤ (xs.length + 1) * (5 * field)
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · change (listReadWithWork field xs j).2 + 5 * field ≤ (xs.length + 1) * (5 * field)
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_right (ih j) _

private def codeFromListWithWork (input : TableInput G) (p : CrossingPattern V k)
    (ys : List (Id input)) : Run (Option (List (ArcDemand V k))) :=
  let test := 8 * field * (ys.length + 1) + 4 * field
  if h : ys.length = p.length then
    let arcs := productWithWork field Prod.mk input.vertices input.vertices
    have ha : arcs.1 = arcAlphabet input := productWithWork_result field Prod.mk _ _
    let code := mapRun field (fun j : Fin p.length =>
      let a := listReadWithWork field ys (Fin.cast h.symm j)
      let e := listReadWithWork field arcs.1 (Fin.cast (congrArg List.length ha).symm a.1)
      let word := listReadWithWork field p j
      ((e.1, word.1.1), a.2 + e.2 + word.2 + 8 * field)) (List.finRange p.length)
    (some code.1, test + arcs.2 + code.2 + (5 * p.length + 4) * field)
  else (none, test)

private theorem codeFromListWithWork_result (input : TableInput G) (p : CrossingPattern V k)
    (ys : List (Id input)) :
    (codeFromListWithWork field input p ys).1 =
      (if h : ys.length = p.length then some (p.codeOf input (fun j => ys[(Fin.cast h.symm j).val])) else none) := by
  unfold codeFromListWithWork codeOf CrossingPattern.arc
  dsimp only
  split <;> try rfl
  simp only [mapRun_result, listReadWithWork_result, Option.some.injEq]
  apply List.map_congr_left
  intro j _
  apply Prod.ext
  · exact listGet_cast (productWithWork_result field Prod.mk input.vertices input.vertices) _
  · rfl

def codeBuildBudget (field vertices crossings : ℕ) : ℕ :=
  8 * field * (crossings + 1) + 4 * field + productBudget field vertices vertices +
    (crossings * (5 * (2 * crossings + vertices ^ 2) * field + 13 * field) + field) +
    (5 * crossings + 4) * field

theorem codeFromListWithWork_le (input : TableInput G) (p : CrossingPattern V k)
    (ys : List (Id input)) {crossings : ℕ} (hP : p.length ≤ crossings) (hY : ys.length ≤ crossings) :
    (codeFromListWithWork field input p ys).2 ≤ codeBuildBudget field (Fintype.card V) crossings := by
  let vertices := Fintype.card V
  let arcs := productWithWork field Prod.mk input.vertices input.vertices
  have ha : arcs.1 = arcAlphabet input := productWithWork_result field Prod.mk _ _
  have hav : arcs.1.length = vertices ^ 2 := by rw [ha, length_arcAlphabet]
  have hArcs : arcs.2 ≤ productBudget field vertices vertices := by
    simpa only [input.length_vertices] using productWithWork_le field Prod.mk input.vertices input.vertices
  have hTest := Nat.mul_le_mul_left (8 * field) (Nat.add_le_add_right hY 1)
  have hOut : (5 * p.length + 4) * field ≤ (5 * crossings + 4) * field := by gcongr
  unfold codeFromListWithWork codeBuildBudget
  dsimp only
  split
  · rename_i h
    let write := fun j : Fin p.length =>
      let a := listReadWithWork field ys (Fin.cast h.symm j)
      let e := listReadWithWork field arcs.1 (Fin.cast (congrArg List.length ha).symm a.1)
      let word := listReadWithWork field p j
      ((e.1, word.1.1), a.2 + e.2 + word.2 + 8 * field)
    let cap := 5 * (2 * crossings + vertices ^ 2) * field + 8 * field
    have hWrite (j : Fin p.length) : (write j).2 ≤ cap := by
      let a := listReadWithWork field ys (Fin.cast h.symm j)
      let e := listReadWithWork field arcs.1 (Fin.cast (congrArg List.length ha).symm a.1)
      let word := listReadWithWork field p j
      have hA : a.2 ≤ crossings * (5 * field) :=
        (listReadWithWork_le field ys _).trans (Nat.mul_le_mul_right _ hY)
      have hE : e.2 ≤ vertices ^ 2 * (5 * field) := by
        exact (listReadWithWork_le field arcs.1 (Fin.cast (congrArg List.length ha).symm a.1)).trans
          (Nat.mul_le_mul_right _ hav.le)
      have hW : word.2 ≤ crossings * (5 * field) :=
        (listReadWithWork_le field p _).trans (Nat.mul_le_mul_right _ hP)
      unfold write cap
      change a.2 + e.2 + word.2 + 8 * field ≤ _
      exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hA hE) hW) _).trans_eq (by ring)
    have hMap := mapRun_work field cap write (List.finRange p.length) (fun j _ => hWrite j)
    rw [List.length_finRange] at hMap
    have hw := hMap.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hP) _)
    have hReorder : cap + 5 * field = 5 * (2 * crossings + vertices ^ 2) * field + 13 * field := by
      unfold cap
      ring
    rw [hReorder] at hw
    change 8 * field * (ys.length + 1) + 4 * field + arcs.2 + (mapRun field write (List.finRange p.length)).2 +
      (5 * p.length + 4) * field ≤ 8 * field * (crossings + 1) + 4 * field +
        productBudget field vertices vertices + (crossings * (5 * (2 * crossings + vertices ^ 2) * field +
          13 * field) + field) + (5 * crossings + 4) * field
    omega
  · omega

private theorem selectValues_length {n k c x a : ℕ}
    (counter : EncodedFactors n k c x a → ℕ) (E : EncodedFactors n k c x a)
    (js : List (Fin x)) {ys : List (Fin a)} (h : E.selectValues counter js = some ys) :
    ys.length = js.length := by
  induction js generalizing E ys with
  | nil =>
    unfold EncodedFactors.selectValues at h
    split at h
    · cases h; rfl
    · contradiction
  | cons j js ih =>
    unfold EncodedFactors.selectValues at h
    obtain ⟨v, _, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs, hZ, hEq⟩ := Option.bind_eq_some_iff.mp ht
    change some (v :: zs) = some ys at hEq
    have hYs := Option.some.inj hEq
    subst ys
    simp only [List.length_cons, ih _ hZ]

def measuredTraceJoin : TraceJoinRun V k :=
  fun trie _ ds children =>
    let tested := choosePatternWithWork field M degree level input index width sparseLimit trie ds children
    match tested.1 with
    | none => (none, tested.2 + 4 * field)
    | some p =>
      let recovered := observedPrefix M degree level input index width sparseLimit trie ds children p
      match recovered.1 with
      | none => (none, tested.2 + recovered.2 + 8 * field)
      | some ys =>
        let out := codeFromListWithWork field input p ys
        (out.1, tested.2 + recovered.2 + out.2 + 12 * field)

theorem measuredTraceJoin_result (trie : EncodedRowTrie) {U : Finset V} (ds : List (Demand V k))
    {children : Finset (Finset V)} (hp : Partition U children) :
    (measuredTraceJoin field M degree level input index width sparseLimit trie U ds children).1 =
      traceJoin M level input index trie ds children width sparseLimit := by
  rw [← observeReplayCode_result M level input index width sparseLimit trie degree ds children
    (fun _ _ _ => 0)]
  unfold measuredTraceJoin observeReplayCode
  dsimp only
  rw [choosePatternWithWork_result field M degree level input index width sparseLimit trie ds hp,
    visitJoin_choice]
  cases h : (CrossingPattern.enumerate ds (listedChildren input children)
      (joinLimit children.card width sparseLimit)).find?
      (patternTest M (joinLevel level children.card) input index trie ds (listedChildren input children) width) with
  | none => rfl
  | some p =>
    cases hr : (observedPrefix M degree level input index width sparseLimit trie ds children p).1 with
    | none => simp [hr]
    | some ys =>
      simp only [hr, Option.bind_some, codeFromListWithWork_result]
      split <;> rfl

def measuredTraceJoinBudget (field vertices roles width sparseLimit trialCap prefixCap : ℕ) : ℕ :=
  choosePatternBudget field vertices roles width sparseLimit trialCap + prefixCap +
    codeBuildBudget field vertices (max (2 * width) sparseLimit) + 12 * field

theorem measuredTraceJoin_le (trie : EncodedRowTrie) {U : Finset V} (ds : List (Demand V k))
    {children : Finset (Finset V)} (hp : Partition U children) (hc : children.card ≤ 2 * k + 1)
    (hd : ds.length ≤ width) (B C : ℕ)
    (hTrial : ∀ p ∈ CrossingPattern.enumerate ds (listedChildren input children)
        (joinLimit children.card width sparseLimit),
      bitTrial M degree level input index width sparseLimit trie U ds children p ≤ B)
    (hPrefix : ∀ p ∈ CrossingPattern.enumerate ds (listedChildren input children)
        (joinLimit children.card width sparseLimit), p.check ds (listedChildren input children) width = true →
      (observedPrefix M degree level input index width sparseLimit trie ds children p).2 ≤ C) :
    (measuredTraceJoin field M degree level input index width sparseLimit trie U ds children).2 ≤
      measuredTraceJoinBudget field (Fintype.card V) k width sparseLimit B C := by
  let tested := choosePatternWithWork field M degree level input index width sparseLimit trie ds children
  have hTest := choosePatternWithWork_le field M degree level input index width sparseLimit trie ds hp hc hd B hTrial
  change tested.2 ≤ _ at hTest
  unfold measuredTraceJoin measuredTraceJoinBudget
  change ((match tested.1 with | none => _ | some _ => _) : Run (Option (List (ArcDemand V k)))).2 ≤ _
  cases hP : tested.1 with
  | none =>
    change tested.2 + 4 * field ≤ _
    omega
  | some p =>
    have hFind := (choosePatternWithWork_result field M degree level input index width sparseLimit trie ds hp).symm.trans hP
    have hm := List.mem_of_find?_eq_some hFind
    have hc := List.find?_some hFind
    rw [patternTest, Bool.and_eq_true] at hc
    have hRan := hPrefix p hm hc.1
    have hLimit : joinLimit children.card width sparseLimit ≤ max (2 * width) sparseLimit := by
      unfold joinLimit; split
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hx := (CrossingPattern.mem_enumerate.mp hm).1.trans hLimit
    let recovered := observedPrefix M degree level input index width sparseLimit trie ds children p
    change ((match recovered.1 with | none => _ | some _ => _) : Run (Option (List (ArcDemand V k)))).2 ≤ _
    change recovered.2 ≤ C at hRan
    cases hPrefix : recovered.1 with
    | none =>
      change tested.2 + recovered.2 + 8 * field ≤ _
      omega
    | some ys =>
      have hSpec := (observedPrefix_result M degree level input index width sparseLimit trie ds children p).symm.trans hPrefix
      have hy := selectValues_length _ _ _ hSpec
      rw [List.length_finRange] at hy
      have hCopy := codeFromListWithWork_le field input p ys hx (hy.trans_le hx)
      change tested.2 + recovered.2 + (codeFromListWithWork field input p ys).2 + 12 * field ≤ _
      omega

end DSPP.Sparse.EncodedTable
