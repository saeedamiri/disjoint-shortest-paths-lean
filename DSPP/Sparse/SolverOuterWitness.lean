import DSPP.Sparse.SolverStructuralOrder
import DSPP.Sparse.SolverReplay

namespace DSPP.Sparse.EncodedTable

open Instance Logarithmic CrossingPattern Structural

variable {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} {G : Instance V k}

/-- Every node denotes a nonempty path. An absent handle denotes the empty
path. Concatenation stores two handles and shares their existing vertices.
Only the selected root paths need to be traversed to write their output. -/
inductive PathRope (V : Type*) where
  | vertex (v : V)
  | append (left right : PathRope V)

def PathRope.vertices : PathRope V → List V
  | .vertex v => [v]
  | .append left right => left.vertices ++ right.vertices

def ropeVertices (r : Option (PathRope V)) : List V := (r.map PathRope.vertices).getD []

private def appendRopes (left right : Option (PathRope V)) : Option (PathRope V) :=
  match left, right with
  | none, r => r
  | l, none => l
  | some l, some r => some (.append l r)

@[simp] private theorem appendRopes_result (left right : Option (PathRope V)) :
    ropeVertices (appendRopes left right) = ropeVertices left ++ ropeVertices right := by
  cases left <;> cases right <;> simp [appendRopes, ropeVertices, PathRope.vertices]

private def PathRope.flatten (field : ℕ) : PathRope V → List V → Run (List V)
  | .vertex v, tail => (v :: tail, 8 * field)
  | .append left right, tail =>
    let b := right.flatten field tail
    let a := left.flatten field b.1
    (a.1, a.2 + b.2 + 8 * field)

private theorem PathRope.flatten_result (field : ℕ) (rope : PathRope V) (tail : List V) :
    (rope.flatten field tail).1 = rope.vertices ++ tail := by
  induction rope generalizing tail with
  | vertex v => rfl
  | append left right ihL ihR =>
    simp only [PathRope.flatten, PathRope.vertices, ihL, ihR, List.append_assoc]

private theorem PathRope.flatten_work (field : ℕ) (rope : PathRope V) (tail : List V) :
    (rope.flatten field tail).2 + 8 * field = rope.vertices.length * (16 * field) := by
  induction rope generalizing tail with
  | vertex v => simp [PathRope.flatten, PathRope.vertices]; omega
  | append left right ihL ihR =>
    simp only [PathRope.flatten, PathRope.vertices, List.length_append, Nat.add_mul]
    have a := ihL ((right.flatten field tail).1)
    have b := ihR tail
    omega

def flattenRope (field : ℕ) (r : Option (PathRope V)) : Run (List V) :=
  match r with
  | none => ([], field)
  | some rope =>
    let out := rope.flatten field []
    (out.1, out.2 + field)

@[simp] theorem flattenRope_result (field : ℕ) (r : Option (PathRope V)) :
    (flattenRope field r).1 = ropeVertices r := by
  cases r <;> simp [flattenRope, ropeVertices, PathRope.flatten_result]

theorem flattenRope_work (field : ℕ) (r : Option (PathRope V)) :
    (flattenRope field r).2 ≤ (ropeVertices r).length * (16 * field) + field := by
  cases r with
  | none => simp [flattenRope, ropeVertices]
  | some rope =>
    have h := rope.flatten_work field []
    simp only [flattenRope, ropeVertices, Option.map_some, Option.getD_some]
    omega

private def findWithWork {α : Type*} (field : ℕ) (test : α → Run Bool) :
    List α → Run (Option α)
  | [] => (none, field)
  | a :: as =>
    let check := test a
    if check.1 then (some a, check.2 + 5 * field)
    else
      let out := findWithWork field test as
      (out.1, check.2 + out.2 + 5 * field)

@[simp] private theorem findWithWork_result {α : Type*} (field : ℕ) (test : α → Run Bool)
    (xs : List α) : (findWithWork field test xs).1 = xs.find? (fun a => (test a).1) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : (test a).1 <;> simp [findWithWork, List.find?_cons, h, ih]

private theorem findWithWork_work {α : Type*} (field cap : ℕ) (test : α → Run Bool)
    (xs : List α) (h : ∀ a ∈ xs, (test a).2 ≤ cap) :
    (findWithWork field test xs).2 ≤ xs.length * (cap + 5 * field) + field := by
  induction xs with
  | nil => simp [findWithWork]
  | cons a xs ih =>
    have hh := h a (by simp)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [findWithWork, List.length_cons, Nat.add_mul, Nat.one_mul]
    split <;> omega

inductive ReplayPaths (V : Type*) (k : ℕ) where
  | singleton
  | stored (paths : List (Demand V k × Option (PathRope V)))

def ReplayPaths.read (field : ℕ) (d : Demand V k) : ReplayPaths V k → Run (Option (PathRope V))
  | .singleton => (some (.vertex d.2.1), 8 * field)
  | .stored paths =>
    let r := findWithWork field (fun rec => (decide (rec.1 = d), 8 * field)) paths
    ((r.1.map Prod.snd).getD none, r.2 + 4 * field)

def ReplayPaths.witness (P : ReplayPaths V k) : TableWitness V k :=
  fun d => ropeVertices (P.read 0 d).1

theorem ReplayPaths.read_result (field : ℕ) (P : ReplayPaths V k) (d : Demand V k) :
    ropeVertices (P.read field d).1 = P.witness d := by
  cases P <;> simp [ReplayPaths.witness, ReplayPaths.read]

theorem ReplayPaths.read_work (field cap : ℕ) (P : ReplayPaths V k)
    (d : Demand V k) (h : ∀ paths, P = .stored paths → paths.length ≤ cap) :
    (P.read field d).2 ≤ cap * (13 * field) + 8 * field := by
  cases P with
  | singleton => exact Nat.le_add_left _ _
  | stored paths =>
    have hLen := h paths rfl
    have hRead := findWithWork_work field (8 * field)
      (fun rec : Demand V k × Option (PathRope V) => (decide (rec.1 = d), 8 * field))
      paths (fun _ _ => le_rfl)
    have hMul := Nat.mul_le_mul_right (13 * field) hLen
    have he : 8 * field + 5 * field = 13 * field := by omega
    rw [he] at hRead
    unfold ReplayPaths.read
    dsimp only
    omega

private def chainWithWork (field : ℕ) (i : Fin k) (target : V) :
    V → List (V × V) → Run (List (Demand V k))
  | u, [] => ([(i, u, target)], 8 * field)
  | u, e :: es =>
    let out := chainWithWork field i target e.2 es
    ((i, u, e.1) :: out.1, out.2 + 8 * field)

private theorem chainWithWork_spec (field : ℕ) (i : Fin k) (u target : V) (es : List (V × V)) :
    (chainWithWork field i target u es).1 = chainL i u es target ∧
      (chainWithWork field i target u es).2 = (es.length + 1) * (8 * field) ∧
      (chainWithWork field i target u es).1.length = es.length + 1 := by
  induction es generalizing u with
  | nil => simp [chainWithWork, chainL]
  | cons e es ih =>
    rcases ih e.2 with ⟨hValue, hWork, hLen⟩
    constructor
    · change (i, u, e.1) :: (chainWithWork field i target e.2 es).1 =
        (i, u, e.1) :: chainL i e.2 es target
      rw [hValue]
    · constructor
      · change (chainWithWork field i target e.2 es).2 + 8 * field = ((e :: es).length + 1) * (8 * field)
        simp only [hWork, List.length_cons, Nat.add_mul, Nat.one_mul]
      · change (chainWithWork field i target e.2 es).1.length + 1 = (e :: es).length + 1
        rw [hLen, List.length_cons]

@[simp] private theorem chainWithWork_value (field : ℕ) (i : Fin k)
    (u target : V) (es : List (V × V)) :
    (chainWithWork field i target u es).1 = chainL i u es target :=
  (chainWithWork_spec field i u target es).1

def subChainWithWork (field : ℕ) (code : List (ArcDemand V k)) (d : Demand V k) :
    Run (List (Demand V k)) :=
  let assigned := filterRun field (fun e => (decide (e.2 = d), 8 * field)) code
  let arcs := mapRun field (fun e : ArcDemand V k => (e.1, 2 * field)) assigned.1
  let out := chainWithWork field d.1 d.2.2 d.2.1 arcs.1
  (out.1, assigned.2 + arcs.2 + out.2)

@[simp] theorem subChainWithWork_result (field : ℕ) (code : List (ArcDemand V k)) (d : Demand V k) :
    (subChainWithWork field code d).1 = subChain code d := by
  have h : (code.filter fun e => decide (e.2 = d)).map Prod.fst = assignedArcs code d := by
    unfold assignedArcs
    induction code with
    | nil => rfl
    | cons e es ih => by_cases q : e.2 = d <;> simp [q, ih]
  simp [subChainWithWork, subChain, h]

theorem subChainWithWork_le (field : ℕ) (code : List (ArcDemand V k)) (d : Demand V k) :
    (subChainWithWork field code d).2 ≤ (29 * code.length + 10) * field ∧
      (subChainWithWork field code d).1.length ≤ code.length + 1 := by
  let chosen := filterRun field (fun e : ArcDemand V k => (decide (e.2 = d), 8 * field)) code
  let arcs := mapRun field (fun e : ArcDemand V k => (e.1, 2 * field)) chosen.1
  have hF := filterRun_work field (8 * field)
    (fun e : ArcDemand V k => (decide (e.2 = d), 8 * field)) code (fun _ _ => le_rfl)
  have hf : chosen.1.length ≤ code.length := by
    rw [filterRun_result]
    exact List.length_filter_le _ _
  have hA := mapRun_work field (2 * field) (fun e : ArcDemand V k => (e.1, 2 * field)) chosen.1
    (fun _ _ => le_rfl)
  have ha : arcs.1.length ≤ code.length := by simpa [arcs] using hf
  have hM := Nat.mul_le_mul_right (7 * field) hf
  have hC := Nat.mul_le_mul_right (8 * field) (Nat.add_le_add_right ha 1)
  have hS := chainWithWork_spec field d.1 d.2.1 d.2.2 arcs.1
  change chosen.2 + arcs.2 + (chainWithWork field d.1 d.2.2 d.2.1 arcs.1).2 ≤
      (29 * code.length + 10) * field ∧
    (chainWithWork field d.1 d.2.2 d.2.1 arcs.1).1.length ≤ code.length + 1
  rw [hS.2.1, hS.2.2]
  refine ⟨?_, by omega⟩
  change chosen.2 ≤ _ at hF
  change arcs.2 ≤ _ at hA
  rw [show (29 * code.length + 10) * field =
      code.length * (8 * field + 6 * field) + field +
      (code.length * (7 * field) + field) + (code.length + 1) * (8 * field) by ring]
  have he : 2 * field + 5 * field = 7 * field := by omega
  rw [he] at hA
  omega

private def appendWithWork {α : Type*} (field : ℕ) (ys : List α) : List α → Run (List α)
  | [] => (ys, field)
  | x :: xs =>
    let tail := appendWithWork field ys xs
    (x :: tail.1, tail.2 + 5 * field)

private theorem appendWithWork_spec {α : Type*} (field : ℕ) (xs ys : List α) :
    (appendWithWork field ys xs).1 = xs ++ ys ∧
      (appendWithWork field ys xs).2 = field + xs.length * (5 * field) := by
  induction xs with
  | nil => simp [appendWithWork]
  | cons x xs ih =>
    simp only [appendWithWork, List.cons_append, List.length_cons, Nat.add_mul, Nat.one_mul, ih.1, ih.2, true_and]
    ring

private def flatMapWithWork {α β : Type*} (field : ℕ) (run : α → Run (List β)) :
    List α → Run (List β)
  | [] => ([], field)
  | a :: as =>
    let hit := run a
    let rest := flatMapWithWork field run as
    let joined := appendWithWork field rest.1 hit.1
    (joined.1, hit.2 + rest.2 + joined.2 + 5 * field)

@[simp] private theorem flatMapWithWork_result {α β : Type*} (field : ℕ)
    (run : α → Run (List β)) (xs : List α) :
    (flatMapWithWork field run xs).1 = xs.flatMap (fun x => (run x).1) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [flatMapWithWork, (appendWithWork_spec ..).1, List.flatMap_cons, ih]

private theorem flatMapWithWork_work {α β : Type*} (field work size : ℕ)
    (run : α → Run (List β)) (xs : List α)
    (h : ∀ a ∈ xs, (run a).2 ≤ work ∧ (run a).1.length ≤ size) :
    (flatMapWithWork field run xs).2 ≤ field + xs.length * (work + size * (5 * field) + 6 * field) ∧
      (flatMapWithWork field run xs).1.length ≤ xs.length * size := by
  induction xs with
  | nil => simp [flatMapWithWork]
  | cons a as ih =>
    have hh := h a (by simp)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hMul := Nat.mul_le_mul_right (5 * field) hh.2
    simp only [flatMapWithWork, (appendWithWork_spec ..).1, (appendWithWork_spec ..).2,
      List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    exact ⟨by omega, by omega⟩

/-- In the representation of a finite set as an unordered list, a full
membership scan costs at most this many field operations. -/
private def setMemWithWork (field : ℕ) (v : V) (A : Finset V) : Run Bool :=
  (decide (v ∈ A), A.card * (4 * field) + 2 * field)

theorem setMemWithWork_refines (field : ℕ) (v : V) (A : Finset V)
    (as : List V) (h : (as : Multiset V) = A.val) :
    (memRun field field v as).1 = (setMemWithWork field v A).1 ∧
      (memRun field field v as).2 ≤ (setMemWithWork field v A).2 := by
  have hLen : as.length = A.card := congrArg Multiset.card h
  have hMem : v ∈ as ↔ v ∈ A := by
    change v ∈ (as : Multiset V) ↔ v ∈ A.val
    rw [h]
  constructor
  · simp [setMemWithWork, hMem]
  · have hm := memRun_work field field v as
    change _ ≤ A.card * (4 * field) + 2 * field
    rw [← hLen]
    exact hm.trans_eq (by ring)

def replayChildKeyWithWork (field : ℕ) (ds : List (Demand V k)) (code : List (ArcDemand V k))
    (A : Finset V) : Run (Finset (Demand V k)) :=
  let chains := flatMapWithWork field (subChainWithWork field code) ds
  let pieces := filterRun field (fun d => setMemWithWork field d.2.1 A) chains.1
  let key := dedupSetRun field (fun a b : Demand V k => (decide (a = b), 8 * field))
    (fun _ _ => rfl) pieces.1
  (key.1, chains.2 + pieces.2 + key.2 + 8 * field)

@[simp] theorem replayChildKeyWithWork_result (field : ℕ) (ds : List (Demand V k))
    (code : List (ArcDemand V k)) (A : Finset V) :
    (replayChildKeyWithWork field ds code A).1 = replayChildKey ds code A := by
  simp [replayChildKeyWithWork, replayChildKey, allChains, childPieces, setMemWithWork]

private def readPieceWithWork (field : ℕ) (cs : List (Finset V))
    (records : List (Finset V × ReplayPaths V k)) (d : Demand V k) :
    Run (Option (PathRope V)) :=
  let owner := findWithWork field (fun A => setMemWithWork field d.2.1 A) cs
  match owner.1 with
  | none => (none, owner.2 + 4 * field)
  | some A =>
    let record := findWithWork field (fun (rec : Finset V × ReplayPaths V k) =>
      sameFinsetRun field field rec.1 A) records
    match record.1 with
    | none => (none, owner.2 + record.2 + 8 * field)
    | some rec =>
      let out := rec.2.read field d
      (out.1, owner.2 + record.2 + out.2 + 8 * field)

private theorem listFind_map_result {α β : Type*} (f : α → β) (test : β → Bool) (xs : List α) :
    (xs.map f).find? test = (xs.find? (test ∘ f)).map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : test (f a) <;> simp [List.find?_cons, h, ih]

private theorem readPieceWithWork_result (field : ℕ) (cs : List (Finset V))
    (records : List (Finset V × ReplayPaths V k)) (d : Demand V k) :
    ropeVertices (readPieceWithWork field cs records d).1 =
      match owner cs d.2.1 with
      | none => []
      | some A =>
        ((((records.map fun rec => (rec.1, rec.2.witness)).find? fun rec => decide (rec.1 = A)).map
          Prod.snd).getD (fun _ => [])) d := by
  unfold readPieceWithWork owner
  dsimp only
  simp only [findWithWork_result, listFind_map_result, Function.comp_def, setMemWithWork, sameFinsetRun_result]
  split
  · rfl
  · rename_i A _
    let test := fun rec : Finset V × ReplayPaths V k => decide (rec.1 = A)
    change (ropeVertices (match records.find? test with
      | none => (none, _)
      | some rec => ((rec.2.read field d).1, _)).1) = _
    cases h : records.find? test with
    | none => rfl
    | some rec => exact rec.2.read_result field d

private def foldRopesWithWork {α : Type*} (field : ℕ) (run : α → Run (Option (PathRope V))) :
    List α → Run (Option (PathRope V))
  | [] => (none, field)
  | a :: as =>
    let r := run a
    let s := foldRopesWithWork field run as
    (appendRopes r.1 s.1, r.2 + s.2 + 8 * field)

private theorem foldRopesWithWork_result {α : Type*} (field : ℕ) (run : α → Run (Option (PathRope V))) (xs : List α) :
    ropeVertices (foldRopesWithWork field run xs).1 = xs.flatMap (fun a => ropeVertices (run a).1) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [foldRopesWithWork, List.flatMap_cons, appendRopes_result, ih]

def concatPathsWithWork (field : ℕ) (ds : List (Demand V k)) (cs : List (Finset V))
    (records : List (Finset V × ReplayPaths V k)) (code : List (ArcDemand V k)) :
    Run (ReplayPaths V k) :=
  let paths := mapRun field (fun d =>
    let chain := subChainWithWork field code d
    let out := foldRopesWithWork field (readPieceWithWork field cs records) chain.1
    ((d, out.1), chain.2 + out.2 + 6 * field)) ds
  (.stored paths.1, paths.2 + 3 * field)

theorem concatPathsWithWork_result (field : ℕ) (ds : List (Demand V k)) (cs : List (Finset V))
    (records : List (Finset V × ReplayPaths V k)) (code : List (ArcDemand V k)) :
    (concatPathsWithWork field ds cs records code).1.witness =
      concatReplayPaths ds cs (records.map fun r => (r.1, r.2.witness)) code := by
  funext d
  change ropeVertices ((concatPathsWithWork field ds cs records code).1.read 0 d).1 = _
  unfold concatPathsWithWork concatReplayPaths storePaths
  dsimp only
  simp only [ReplayPaths.read, findWithWork_result, mapRun_result, listFind_map_result,
    Function.comp_def, subChainWithWork_result]
  cases h : ds.find? (fun e => decide (e = d)) with
  | none => rfl
  | some e =>
    simp only [Option.map_some, Option.getD_some]
    rw [foldRopesWithWork_result]
    congr 1
    funext a
    rw [readPieceWithWork_result]
    cases hOwner : owner cs a.2.1 <;> simp only [hOwner, listFind_map_result, Function.comp_def]

def replayChainCount (width crossings : ℕ) : ℕ := width * (crossings + 1)

def replayChainBudget (field width crossings : ℕ) : ℕ :=
  field + width * ((29 * crossings + 10) * field + (crossings + 1) * (5 * field) + 6 * field)

def replayChildKeyBudget (field vertices width crossings : ℕ) : ℕ :=
  let count := replayChainCount width crossings
  replayChainBudget field width crossings +
    (count * (vertices * (4 * field) + 8 * field) + field) +
    ((count + 1) ^ 2 * (14 * field) + 3 * field) + 8 * field

theorem replayChildKeyWithWork_le (field : ℕ) (ds : List (Demand V k))
    (code : List (ArcDemand V k)) (A : Finset V) {vertices width crossings : ℕ}
    (hA : A.card ≤ vertices) (hd : ds.length ≤ width) (hc : code.length ≤ crossings) :
    (replayChildKeyWithWork field ds code A).2 ≤ replayChildKeyBudget field vertices width crossings := by
  let sub := subChainWithWork field code
  let chains := flatMapWithWork field sub ds
  let predicate := fun d : Demand V k => setMemWithWork field d.2.1 A
  let pieces := filterRun field predicate chains.1
  let eq := fun a b : Demand V k => (decide (a = b), 8 * field)
  let C := replayChainCount width crossings
  have hSub (d : Demand V k) :
      (sub d).2 ≤ (29 * crossings + 10) * field ∧ (sub d).1.length ≤ crossings + 1 := by
    have h := subChainWithWork_le field code d
    exact ⟨h.1.trans (by gcongr), h.2.trans (Nat.add_le_add_right hc _)⟩
  have hChains := flatMapWithWork_work field ((29 * crossings + 10) * field) (crossings + 1)
    sub ds (fun d _ => hSub d)
  have hWork : chains.2 ≤ replayChainBudget field width crossings :=
    hChains.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _)
  have hLen : chains.1.length ≤ C := hChains.2.trans (Nat.mul_le_mul_right _ hd)
  have hPredicate (d : Demand V k) : (predicate d).2 ≤ vertices * (4 * field) + 2 * field :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ hA) _
  have hFilter : pieces.2 ≤ C * (vertices * (4 * field) + 8 * field) + field := by
    refine (filterRun_work field _ predicate chains.1 (fun d _ => hPredicate d)).trans ?_
    rw [show vertices * (4 * field) + 2 * field + 6 * field = vertices * (4 * field) + 8 * field by ring]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hLen) _
  have hP : pieces.1.length ≤ C := by
    unfold pieces
    rw [filterRun_result]
    exact (List.length_filter_le _ _).trans hLen
  have hDedup : (dedupSetRun field eq (fun _ _ => rfl) pieces.1).2 ≤
      (C + 1) ^ 2 * (14 * field) + 3 * field := by
    refine (dedupSetRun_work field (8 * field) eq (fun _ _ => rfl) pieces.1
      (fun _ _ _ _ => le_rfl)).trans ?_
    rw [show 8 * field + 6 * field = 14 * field by ring]
    gcongr
  unfold replayChildKeyWithWork replayChildKeyBudget
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hWork hFilter) hDedup) _

private theorem foldRopesWithWork_work {α : Type*} (field cap : ℕ)
    (run : α → Run (Option (PathRope V))) (xs : List α) (h : ∀ a ∈ xs, (run a).2 ≤ cap) :
    (foldRopesWithWork field run xs).2 ≤ field + xs.length * (cap + 8 * field) := by
  induction xs with
  | nil => simp [foldRopesWithWork]
  | cons a xs ih =>
    have hh := h a (by simp)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [foldRopesWithWork, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

def replayReadBudget (field vertices arity width : ℕ) : ℕ :=
  let same := 2 * vertices * (vertices * (4 * field) + 5 * field) + 3 * field
  (arity * (vertices * (4 * field) + 7 * field) + field) +
    (arity * (same + 5 * field) + field) + (width * (13 * field) + 8 * field) + 8 * field

def replayConcatBudget (field vertices arity width crossings : ℕ) : ℕ :=
  let read := replayReadBudget field vertices arity width
  width * ((29 * crossings + 10) * field + field + (crossings + 1) * (read + 8 * field) +
    11 * field) + 4 * field

private theorem readPieceWithWork_le (field vertices arity width : ℕ) (d : Demand V k)
    (cs : List (Finset V)) (records : List (Finset V × ReplayPaths V k))
    (hc : cs.length ≤ arity) (hr : records.length ≤ arity)
    (hC : ∀ A ∈ cs, A.card ≤ vertices)
    (hR : ∀ r ∈ records, r.1.card ≤ vertices ∧ ∀ ps, r.2 = .stored ps → ps.length ≤ width) :
    (readPieceWithWork field cs records d).2 ≤ replayReadBudget field vertices arity width := by
  let test := fun A => setMemWithWork field d.2.1 A
  let found := findWithWork field test cs
  let searchCap := arity * (vertices * (4 * field) + 7 * field) + field
  let same := 2 * vertices * (vertices * (4 * field) + 5 * field) + 3 * field
  let recCap := arity * (same + 5 * field) + field
  let readCap := width * (13 * field) + 8 * field
  have hFound : found.2 ≤ searchCap := by
    unfold searchCap
    refine (findWithWork_work field (vertices * (4 * field) + 2 * field) test cs ?_).trans ?_
    · intro A hA
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hC A hA)) _
    · rw [show vertices * (4 * field) + 2 * field + 5 * field = vertices * (4 * field) + 7 * field by ring]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) _
  unfold readPieceWithWork
  change ((match found.1 with | none => _ | some A => _) : Run (Option (PathRope V))).2 ≤
    searchCap + recCap + readCap + 8 * field
  cases hF : found.1 with
  | none =>
    change found.2 + 4 * field ≤ searchCap + recCap + readCap + 8 * field
    omega
  | some A =>
    have hA := hC A (List.mem_of_find?_eq_some ((findWithWork_result field test cs).symm.trans hF))
    let testRec := fun (r : Finset V × ReplayPaths V k) => sameFinsetRun field field r.1 A
    let result := findWithWork field testRec records
    have hRec : result.2 ≤ recCap := by
      unfold recCap
      apply (findWithWork_work field same testRec records ?_).trans
      · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hr) _
      · intro r hr
        have h := sameFinsetRun_work field field r.1 A (hR r hr).1 hA
        exact h.trans_eq (by unfold same; ring)
    change ((match result.1 with | none => _ | some rec => _) : Run (Option (PathRope V))).2 ≤ _
    cases hHit : result.1 with
    | none =>
      change found.2 + result.2 + 8 * field ≤ searchCap + recCap + readCap + 8 * field
      omega
    | some rec =>
      have hMem := List.mem_of_find?_eq_some ((findWithWork_result field testRec records).symm.trans hHit)
      have hRead := ReplayPaths.read_work field width rec.2 d (hR rec hMem).2
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hFound hRec) hRead) _

theorem concatPathsWithWork_le (field vertices arity width crossings : ℕ)
    (ds : List (Demand V k)) (cs : List (Finset V)) (records : List (Finset V × ReplayPaths V k))
    (code : List (ArcDemand V k)) (hd : ds.length ≤ width) (hcode : code.length ≤ crossings)
    (hc : cs.length ≤ arity) (hr : records.length ≤ arity)
    (hC : ∀ A ∈ cs, A.card ≤ vertices)
    (hR : ∀ r ∈ records, r.1.card ≤ vertices ∧ ∀ ps, r.2 = .stored ps → ps.length ≤ width) :
    (concatPathsWithWork field ds cs records code).2 ≤ replayConcatBudget field vertices arity width crossings := by
  let read := replayReadBudget field vertices arity width
  let cap := (29 * crossings + 10) * field + field + (crossings + 1) * (read + 8 * field) + 6 * field
  let scan := fun d : Demand V k =>
    let chain := subChainWithWork field code d
    let out := foldRopesWithWork field (readPieceWithWork field cs records) chain.1
    ((d, out.1), chain.2 + out.2 + 6 * field)
  have hScan (d : Demand V k) : (scan d).2 ≤ cap := by
    let chain := subChainWithWork field code d
    have hs := subChainWithWork_le field code d
    have hLen : chain.1.length ≤ crossings + 1 := hs.2.trans (Nat.add_le_add_right hcode _)
    have hChain : chain.2 ≤ (29 * crossings + 10) * field := hs.1.trans (by gcongr)
    have hFold := foldRopesWithWork_work field read (readPieceWithWork field cs records) chain.1
      (fun d _ => readPieceWithWork_le field vertices arity width d cs records hc hr hC hR)
    have hf := hFold.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hLen) _)
    exact (Nat.add_le_add_right (Nat.add_le_add hChain hf) (6 * field)).trans_eq (by unfold cap; ring)
  have hm := (mapRun_work field cap scan ds (fun d _ => hScan d)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _)
  exact (Nat.add_le_add_right hm _).trans_eq (by unfold cap read replayConcatBudget; ring)

theorem concatPathsWithWork_shape (field : ℕ) (ds : List (Demand V k)) (cs : List (Finset V))
    (records : List (Finset V × ReplayPaths V k)) (code : List (ArcDemand V k))
    {paths : List (Demand V k × Option (PathRope V))}
    (h : (concatPathsWithWork field ds cs records code).1 = .stored paths) :
    paths.length = ds.length := by
  unfold concatPathsWithWork at h
  obtain rfl := ReplayPaths.stored.inj h
  simp

private def filterMapWithWork {α β : Type*} (field : ℕ) (run : α → Run (Option β)) :
    List α → Run (List β)
  | [] => ([], field)
  | a :: as =>
    let head := run a
    let tail := filterMapWithWork field run as
    ((head.1.map (· :: tail.1)).getD tail.1, head.2 + tail.2 + 5 * field)

@[simp] private theorem filterMapWithWork_result {α β : Type*} (field : ℕ) (run : α → Run (Option β))
    (xs : List α) : (filterMapWithWork field run xs).1 = xs.filterMap (fun x => (run x).1) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : (run a).1 <;> simp [filterMapWithWork, List.filterMap_cons, h, ih]

private theorem filterMapWithWork_work {α β : Type*} (field cap : ℕ) (run : α → Run (Option β))
    (xs : List α) (h : ∀ a ∈ xs, (run a).2 ≤ cap) :
    (filterMapWithWork field run xs).2 ≤ xs.length * (cap + 5 * field) + field := by
  induction xs with
  | nil => simp [filterMapWithWork]
  | cons a xs ih =>
    have hh := h a (by simp)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [filterMapWithWork, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

def childSortBudget (field vertices arity : ℕ) : ℕ :=
  (arity + 1) ^ 2 * (maskCmpBudget field vertices + 10 * field)

theorem childSort_refines (field : ℕ) (input : TableInput G) (xs : List (Finset V)) (hn : xs.Nodup) :
    (sortRun field (maskCmpRun field input) xs).1 = xs.toFinset.sort (cellOrder input) ∧
      (sortRun field (maskCmpRun field input) xs).2 ≤ childSortBudget field (Fintype.card V) xs.length :=
  ⟨sortSetRun_result field _ (cellOrder input) (maskCmpRun_result field input) xs hn,
    sortRun_work field _ _ (cellOrder input) (maskCmpRun_result field input) xs
      (fun a _ b _ => maskCmpRun_work field input a b)⟩

/-- In a partition each vertex has at most one owner. Search each vertex in
the production order, then retain the first occurrence of each owner. -/
def listedChildrenWithWork (field : ℕ) (input : TableInput G) (children : Finset (Finset V)) :
    Run (List (Finset V)) :=
  let sorted := children.sort (cellOrder input)
  let seen := filterMapWithWork field (fun v =>
    findWithWork field (fun A => setMemWithWork field v A) sorted) input.vertices
  let unique := dedupRun field (sameFinsetRun field field) seen.1
  (unique.1, childSortBudget field (Fintype.card V) children.card + seen.2 + unique.2 + 8 * field)

private theorem listedChildAt_result (input : TableInput G) {U : Finset V} {children : Finset (Finset V)}
    (hp : Partition U children) (v : V) :
    (children.sort (cellOrder input)).find? (fun A => decide (v ∈ A)) =
      let S := (children.filter fun A => v ∈ A).biUnion id
      if S.Nonempty then some S else none := by
  let sorted := children.sort (cellOrder input)
  let S := (children.filter fun A => v ∈ A).biUnion id
  change sorted.find? (fun A => decide (v ∈ A)) = if S.Nonempty then some S else none
  cases h : sorted.find? (fun A => decide (v ∈ A)) with
  | none =>
    have hNo (A : Finset V) (hA : A ∈ children) : v ∉ A := by
      have hFail := List.find?_eq_none.mp h A ((Finset.mem_sort _).mpr hA)
      exact fun hv => hFail (decide_eq_true hv)
    have hEmpty : S = ∅ := by
      ext w
      simp [S, Finset.mem_biUnion, Finset.mem_filter]
      intro A hA hv
      exact (hNo A hA hv).elim
    simp [hEmpty]
  | some A =>
    have hA := (Finset.mem_sort _).mp (List.mem_of_find?_eq_some h)
    have hv := List.find?_some (p := fun C : Finset V => decide (v ∈ C)) h
    have hV : v ∈ A := of_decide_eq_true hv
    have he : S = A := by
      ext w
      simp only [S, Finset.mem_biUnion, Finset.mem_filter, id_eq]
      exact ⟨fun ⟨B, ⟨hB, hvB⟩, hw⟩ => (hp.same_child hB hA hvB hV) ▸ hw,
        fun hw => ⟨A, ⟨hA, hV⟩, hw⟩⟩
    simp [he, show A.Nonempty from ⟨v, hV⟩]

theorem listedChildrenWithWork_result (field : ℕ) (input : TableInput G)
    {U : Finset V} {children : Finset (Finset V)} (hp : Partition U children) :
    (listedChildrenWithWork field input children).1 = listedChildren input children := by
  unfold listedChildrenWithWork listedChildren
  dsimp only
  rw [dedupRun_result field _ id (sameFinsetRun_result field field), filterMapWithWork_result]
  congr 1
  apply List.filterMap_congr
  intro v _
  simp only [findWithWork_result, setMemWithWork]
  exact listedChildAt_result input hp v

def listedChildrenBudget (field vertices arity : ℕ) : ℕ :=
  let search := arity * (vertices * (4 * field) + 7 * field) + field
  let same := 2 * vertices * (vertices * (4 * field) + 5 * field) + 3 * field
  childSortBudget field vertices arity + (vertices * (search + 5 * field) + field) +
    (vertices + 1) ^ 2 * (same + 6 * field) + 8 * field

theorem listedChildrenWithWork_le (field : ℕ) (input : TableInput G) (children : Finset (Finset V))
    {arity : ℕ} (hC : children.card ≤ arity) :
    (listedChildrenWithWork field input children).2 ≤ listedChildrenBudget field (Fintype.card V) arity := by
  let N := Fintype.card V
  let sorted := children.sort (cellOrder input)
  let search := fun v => findWithWork field (fun A => setMemWithWork field v A) sorted
  let seen := filterMapWithWork field search input.vertices
  let budget := arity * (N * (4 * field) + 7 * field) + field
  let same := 2 * N * (N * (4 * field) + 5 * field) + 3 * field
  have hSorted : sorted.length ≤ arity := by simpa [sorted] using hC
  have hSearch (v : V) : (search v).2 ≤ budget := by
    refine (findWithWork_work field (N * (4 * field) + 2 * field) _ sorted
      (fun A _ => Nat.add_le_add_right (Nat.mul_le_mul_right _ (Finset.card_le_univ A)) _)).trans ?_
    unfold budget
    rw [show N * (4 * field) + 2 * field + 5 * field = N * (4 * field) + 7 * field by ring]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hSorted) _
  have hSeen : seen.2 ≤ N * (budget + 5 * field) + field := by
    simpa only [input.length_vertices] using
      filterMapWithWork_work field budget search input.vertices (fun v _ => hSearch v)
  have hLen : seen.1.length ≤ N := by
    simpa only [seen, filterMapWithWork_result, input.length_vertices] using
      (List.length_filterMap_le (fun v => (search v).1) input.vertices)
  have hDedup : (dedupRun field (sameFinsetRun field field) seen.1).2 ≤ (N + 1) ^ 2 * (same + 6 * field) := by
    refine (dedupRun_work field same (sameFinsetRun field field) id (sameFinsetRun_result field field)
      seen.1 (fun a _ b _ => (sameFinsetRun_work field field a b (Finset.card_le_univ a)
        (Finset.card_le_univ b)).trans_eq (by unfold same; ring))).trans ?_
    gcongr
  have hSort : childSortBudget field N children.card ≤ childSortBudget field N arity := by
    unfold childSortBudget
    gcongr
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hSort hSeen) hDedup) _

end DSPP.Sparse.EncodedTable
