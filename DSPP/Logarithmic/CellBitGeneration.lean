import DSPP.Logarithmic.IndexedRecordTrace
import DSPP.Logarithmic.ArithmeticTrace
import DSPP.Logarithmic.CellBitDescriptions

namespace DSPP.Logarithmic

/-- A padded memory operation reads or writes a fixed number of binary fields.
Each field access includes its address, payload and control bit. -/
def cellFieldWork (address payload : Nat) : Nat := address + payload + 1

section Membership

variable {V : Type*} {k : Nat}
variable (run : CellQuery V k → Bool × Nat) (field : Nat)

private def andThen (a : Bool × Nat) (b : Unit → Bool × Nat) : Bool × Nat :=
  if a.1 then let next := b (); (next.1, a.2 + next.2)
  else a

private theorem andThen_result (a : Bool × Nat) (b : Unit → Bool × Nat) :
    (andThen a b).1 = (a.1 && (b ()).1) := by
  unfold andThen
  split <;> simp [*]

private theorem andThen_work (a : Bool × Nat) (b : Unit → Bool × Nat) :
    (andThen a b).2 ≤ a.2 + (b ()).2 := by
  unfold andThen
  split <;> simp

private theorem andThen_work_left (a : Bool × Nat) (b : Unit → Bool × Nat) :
    a.2 ≤ (andThen a b).2 := by
  unfold andThen
  split
  · exact Nat.le_add_right _ _
  · exact le_rfl

private def allWithWork {α : Type*} (field : Nat) (test : α → Bool × Nat) : List α → Bool × Nat
  | [] => (true, field)
  | x :: xs =>
    let step := test x
    andThen (step.1, step.2 + 3 * field) (fun _ => allWithWork field test xs)

private theorem allWithWork_result {α : Type*} (field : Nat) (test : α → Bool × Nat) (xs : List α) :
    (allWithWork field test xs).1 = xs.all (fun a => (test a).1) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [allWithWork, andThen_result, List.all_cons, ih]

private theorem allWithWork_work {α : Type*} (field : Nat) (test : α → Bool × Nat) (xs : List α)
    (bound : Nat) (h : ∀ a ∈ xs, (test a).2 ≤ bound) :
    (allWithWork field test xs).2 ≤ xs.length * (bound + 3 * field) + field := by
  induction xs with
  | nil => simp [allWithWork]
  | cons a xs ih =>
    refine (andThen_work ..).trans ?_
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    rw [List.length_cons, Nat.succ_mul xs.length (bound + 3 * field)]
    exact (Nat.add_le_add (Nat.add_le_add_right ha (3 * field)) ht).trans_eq (by ac_rfl)

private def optionalQuery (o : Option V) (query : V → CellQuery V k) : Bool × Nat :=
  match o with
  | none => (true, field)
  | some a => let test := run (query a); (test.1, field + test.2)

-- REVIEW [P1]: Eager construction of the coordinate range is absent from the
-- short-circuit charge. `lake env lean --run verification/CellMembershipSetup.lean`
-- reports 514 bits for a branch that writes at least 2048 bits of range nodes.
private def boxWithWork (D : BoxIndex V k) (v : V) (coordinates : List (Fin k)) : Bool × Nat :=
  allWithWork field (fun j => andThen (optionalQuery run field (D.1 j) fun a => .coordinate j a v)
    (fun _ => optionalQuery run field (D.2 j) fun b => .coordinate j v b)) coordinates

private def radiusWithWork (c : Fin k → V) (r : CutIndex V k) (v : V)
    (coordinates : List (Fin k)) : Bool × Nat :=
  allWithWork field (fun j =>
    let step := run (.deviation c v j r)
    (step.1, field + step.2)) coordinates

private def outsideWithWork (c : Fin k → V) (r : CutIndex V k)
    (σ : Equiv.Perm (Fin k)) (v : V) (coordinates : List (Fin k)) : Option (Fin k) × Nat :=
  let first := countedSearch (fun i =>
    let step := run (.deviation c v (σ.symm i) r)
    (Option.guard (fun _ => !step.1) i, 4 * field + step.2)) coordinates
  (first.1, first.2 + field)

private def codeWithWork (c : Fin k → V) (r : CutIndex V k)
    (σ : Equiv.Perm (Fin k)) (v : V) (coordinates : List (Fin k)) : ℤ × Nat :=
  let first := outsideWithWork run field c r σ v coordinates
  match first.1 with
  | none => (0, first.2)
  | some i =>
    let j := σ.symm i
    let sign := run (.coordinate j (c j) v)
    let w : ℤ := (k : ℤ) - (i : ℕ)
    (if sign.1 then w else -w, first.2 + sign.2 + 5 * field)

/-- Replay membership using one shared coordinate range. Its setup pays for
the counter, both list-node fields and control, even on first-coordinate
rejection. Each reached scan also pays for reading its list and testing tags. -/
def cellTestWithWork (D : CellIndex V k) (v : V) : Bool × Nat :=
  let coordinates := List.finRange k
  let setup := (6 * k + 1) * field
  let box := boxWithWork run field D.1 v coordinates
  andThen (box.1, box.2 + setup + field) fun _ =>
    match D.2 with
    | none => (true, field)
    | some (c, (lo, hi), r, σ, p, q) =>
      let lower := lo.elim (true, field) fun a =>
        let check := radiusWithWork run field c a v coordinates
        (!check.1, check.2 + field)
      andThen lower fun _ =>
        let upper := hi.elim (true, field) fun a =>
          let check := radiusWithWork run field c a v coordinates
          (check.1, check.2 + field)
        andThen upper fun _ =>
          let code := codeWithWork run field c r σ v coordinates
          (decide (signedIndex p ≤ code.1 ∧ code.1 ≤ signedIndex q), code.2 + 6 * field)

theorem cellTestWithWork_setup_le (D : CellIndex V k) (v : V) :
    (6 * k + 1) * field ≤ (cellTestWithWork run field D v).2 := by
  unfold cellTestWithWork
  dsimp only
  refine le_trans ?_ (andThen_work_left _ _)
  exact Nat.le_add_right_of_le (Nat.le_add_left _ _)

theorem cellTestWithWork_result (T : CellTests V k)
    (h : ∀ q, (run q).1 = q.answer T) (D : CellIndex V k) (v : V) :
    (cellTestWithWork run field D v).1 = T.test D v := by
  have box : (boxWithWork run field D.1 v (List.finRange k)).1 = T.inBox D.1 v := by
    simp only [boxWithWork, allWithWork_result, CellTests.inBox, CellTests.inBoxOn, andThen_result]
    congr 1
    funext j
    cases D.1.1 j <;> cases D.1.2 j <;> simp [optionalQuery, CellQuery.answer, *]
  have radius (c) (r) : (radiusWithWork run field c r v (List.finRange k)).1 =
      T.withinRadius c r v := by
    simp only [radiusWithWork, allWithWork_result, CellTests.withinRadius,
      CellTests.withinRadiusOn, h, CellQuery.answer]
  have code (c) (r) (σ) : (codeWithWork run field c r σ v (List.finRange k)).1 =
      T.signedCode c r σ v := by
    rw [CellTests.signedCode_eq]
    unfold codeWithWork
    dsimp only
    have first : (outsideWithWork run field c r σ v (List.finRange k)).1 =
        T.firstOutside c r σ v := by
      simp only [outsideWithWork, countedSearch_result, h, CellQuery.answer,
        CellTests.firstOutside, CellTests.firstOutsideOn, List.find?_eq_findSome?_guard]
      rfl
    rw [first]
    cases T.firstOutside c r σ v <;> simp [h, CellQuery.answer]
  simp only [cellTestWithWork, andThen_result, CellTests.test_eq, box]
  rcases D with ⟨b, _ | ⟨c, ⟨lo, hi⟩, r, σ, p, q⟩⟩
  · rfl
  · cases lo <;> cases hi <;>
      simp only [Option.elim_none, Option.elim_some, Bool.not_false, Bool.true_and,
        andThen_result, radius, code, Bool.and_assoc]

theorem cellTestWithWork_work {query : Nat} (h : ∀ q, (run q).2 ≤ query)
    (D : CellIndex V k) (v : V) :
    (cellTestWithWork run field D v).2 ≤ (6 * k + 1) * (query + 20 * (field + 1)) := by
  have ho (x) (f) : (optionalQuery run field x f).2 ≤ field + query := by
    cases x <;> simp [optionalQuery, h]
  have hb : (boxWithWork run field D.1 v (List.finRange k)).2 ≤
      k * (2 * (field + query) + 3 * field) + field := by
    unfold boxWithWork
    refine (allWithWork_work field _ _ (2 * (field + query)) ?_).trans_eq (by simp)
    intro j _
    exact (andThen_work ..).trans (by have := ho (D.1.1 j) (fun a => .coordinate j a v)
                                      have := ho (D.1.2 j) (fun b => .coordinate j v b)
                                      omega)
  have hr (c) (r) : (radiusWithWork run field c r v (List.finRange k)).2 ≤
      k * (field + query + 3 * field) + field := by
    unfold radiusWithWork
    refine (allWithWork_work field _ _ (field + query) ?_).trans_eq (by simp)
    intro j _
    exact Nat.add_le_add_left (h _) _
  have hf (c) (r) (σ) : (outsideWithWork run field c r σ v (List.finRange k)).2 ≤
      k * (4 * field + query + 1) + field := by
    unfold outsideWithWork
    apply Nat.add_le_add_right
    refine (countedSearch_work _ _ (4 * field + query) ?_).trans_eq (by simp)
    intro i _
    exact Nat.add_le_add_left (h _) _
  have hc (c) (r) (σ) : (codeWithWork run field c r σ v (List.finRange k)).2 ≤
      k * (4 * field + query + 1) + field + query + 5 * field := by
    unfold codeWithWork
    dsimp only
    split
    · have := hf c r σ
      omega
    · rename_i i _
      have := hf c r σ
      have := h (.coordinate (σ.symm i) (c (σ.symm i)) v)
      omega
  unfold cellTestWithWork
  dsimp only
  apply (andThen_work ..).trans
  rcases D with ⟨b, _ | ⟨c, ⟨lo, hi⟩, r, σ, p, q⟩⟩
  · simp only at *
    nlinarith
  · dsimp only
    refine (Nat.add_le_add_left ((andThen_work ..).trans
      (Nat.add_le_add_left (andThen_work ..) _)) _).trans ?_
    have hl : (lo.elim (true, field) fun a =>
        let check := radiusWithWork run field c a v (List.finRange k)
        (!check.1, check.2 + field)).2 ≤ k * (field + query + 3 * field) + field + field := by
      cases lo with
      | none => exact Nat.le_add_left _ _
      | some a => exact Nat.add_le_add_right (hr c a) field
    have hu : (hi.elim (true, field) fun a =>
        let check := radiusWithWork run field c a v (List.finRange k)
        (check.1, check.2 + field)).2 ≤ k * (field + query + 3 * field) + field + field := by
      cases hi with
      | none => exact Nat.le_add_left _ _
      | some a => exact Nat.add_le_add_right (hr c a) field
    have := hc c r σ
    nlinarith

end Membership

section Masks

variable {V : Type*} [Fintype V] [DecidableEq V] {k : Nat}

/-- Evaluate each vertex once and use its answer both for the mask and
the operation count. The vertex list is the order used by the table. -/
def maskWithWork (run : CellQuery V k → Bool × Nat) (field : Nat)
    (vertices : List V) (D : CellIndex V k) : Finset V × Nat :=
  let tested := vertices.map fun v => (v, cellTestWithWork run field D v)
  let kept := tested.filterMap fun (v, b, _) => if b then some v else none
  (kept.toFinset, (tested.map fun a => a.2.2 + (vertices.length + 3) * field).sum)

theorem maskWithWork_result (run : CellQuery V k → Bool × Nat) (field : Nat)
    (vertices : List V) (hall : ∀ v, v ∈ vertices) (D : CellIndex V k)
    (T : CellTests V k) (h : ∀ q, (run q).1 = q.answer T) :
    (maskWithWork run field vertices D).1 = T.mask D := by
  ext v
  simp [maskWithWork, List.mem_filterMap, cellTestWithWork_result run field T h,
    CellTests.mask, hall]

private theorem sum_bound {α : Type*} (l : List α) (f : α → Nat) (b : Nat)
    (h : ∀ a ∈ l, f a ≤ b) : (l.map f).sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simpa only [List.map_cons, List.sum_cons, Nat.add_comm, Nat.succ_mul, List.length_cons] using
      Nat.add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

omit [Fintype V] in
theorem maskWithWork_work (run : CellQuery V k → Bool × Nat) (field : Nat)
    (vertices : List V) (D : CellIndex V k) {query : Nat} (h : ∀ q, (run q).2 ≤ query) :
    (maskWithWork run field vertices D).2 ≤
      vertices.length * ((6 * k + 1) * (query + 20 * (field + 1)) +
        (vertices.length + 3) * field) := by
  simp only [maskWithWork, List.map_map]
  exact sum_bound _ _ _ (fun v _ => Nat.add_le_add_right
    (cellTestWithWork_work run field h D v) _)

private def dedupMasksWithWork (field : Nat) : List (Finset V) → List (Finset V) × Nat
  | [] => ([], 0)
  | U :: us =>
    let tail := dedupMasksWithWork field us
    if U = ∅ then (tail.1, tail.2 + field)
    else
      let found := countedSearch (fun S =>
        let eq := setRecordProbe U S
        (if eq.1 then some () else none, eq.2 * field)) tail.1
      (if found.1.isSome then tail.1 else U :: tail.1, tail.2 + field + found.2)

omit [Fintype V] in
private theorem dedupMasksWithWork_result (field : Nat) (us : List (Finset V)) :
    (dedupMasksWithWork field us).1 = (dedupMasks us).1 := by
  induction us with
  | nil => rfl
  | cons U us ih =>
    simp only [dedupMasksWithWork, dedupMasks, ih, countedSearch_result, setRecordProbe_result]
    split
    · rfl
    · have h (xs : List (Finset V)) : (xs.findSome? (fun S => if decide (U = S) then
            some () else none)).isSome = decide (U ∈ xs) := by
        rw [Bool.eq_iff_iff, List.findSome?_isSome_iff]
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨S, hS, hyes⟩
          by_cases h : U = S
          · exact h ▸ hS
          · simp [h] at hyes
        · intro hu
          exact ⟨U, hu, by simp⟩
      rw [h]
      by_cases he : U ∈ (dedupMasks us).1 <;> simp only [he, decide_true, decide_false, ite_true,
        Bool.false_eq_true, ite_false]

private theorem dedupMasksWithWork_work (field : Nat) (us : List (Finset V)) :
    (dedupMasksWithWork field us).2 ≤
      (dedupMasks us).2 * ((1 + 2 * Fintype.card V * (Fintype.card V + 1)) * field + 1) := by
  let c := (1 + 2 * Fintype.card V * (Fintype.card V + 1)) * field + 1
  induction us with
  | nil => simp [dedupMasksWithWork, dedupMasks]
  | cons U us ih =>
    have hf : field ≤ c := by
      have h := Nat.mul_le_mul_right field (show 1 ≤ 1 + 2 * Fintype.card V * (Fintype.card V + 1) by omega)
      simp only [Nat.one_mul] at h
      omega
    have hsearch := countedSearch_work
      (fun S =>
        let eq := setRecordProbe U S
        (if eq.1 then some () else none, eq.2 * field)) (dedupMasks us).1
      (c - 1) (fun S _ => by
        have h := setRecordProbe_visits U S (Finset.card_le_univ U) (Finset.card_le_univ S)
        exact (Nat.mul_le_mul_right field h).trans_eq (by simp [c]))
    have hc : c - 1 + 1 = c := by simp [c]
    rw [hc] at hsearch
    change (dedupMasksWithWork field us).2 ≤ (dedupMasks us).2 * c at ih
    simp only [dedupMasksWithWork, dedupMasks, dedupMasksWithWork_result]
    split
    · rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add ih hf
    · by_cases hm : U ∈ (dedupMasks us).1
      all_goals
        simp only [hm, ite_true, ite_false]
        change _ ≤ (_ + _ + 1) * c
        exact (Nat.add_le_add (Nat.add_le_add ih hf) hsearch).trans_eq (by ring)

end Masks

section Generation

variable {V : Type*} [Fintype V] [DecidableEq V] {k : Nat}

/-- Generate the description list and each mask once. The result uses the
same mask comparison as an uninstrumented run. Fixed-width description
records include their box thresholds, center entries, and permutation data. -/
def cellsWithWork (run : CellQuery V k → Bool × Nat) (field : Nat)
    (vertices : List V) : List (Finset V) × Nat :=
  let descriptions := CellEnumeration.descriptionsWithVisits vertices k
  let masks := descriptions.1.map (maskWithWork run field vertices)
  let kept := dedupMasksWithWork field (masks.map Prod.fst)
  (kept.1, descriptions.2 * (24 * (k + 1) ^ 2 * field) +
    (masks.map Prod.snd).sum + kept.2)

theorem cellsWithWork_result (run : CellQuery V k → Bool × Nat) (field : Nat)
    (vertices : List V) (hall : ∀ v, v ∈ vertices) (T : CellTests V k)
    (h : ∀ q, (run q).1 = q.answer T) :
    (cellsWithWork run field vertices).1 = cellsFor T vertices := by
  have hmask : Prod.fst ∘ maskWithWork run field vertices = T.mask :=
    funext fun D => maskWithWork_result run field vertices hall D T h
  simp only [cellsWithWork, CellEnumeration.descriptionsWithVisits_result, cellsFor,
    dedupMasksWithWork_result, List.map_map, hmask]

theorem cellsWithWork_work (run : CellQuery V k → Bool × Nat) (field : Nat)
    (vertices : List V) (hlen : vertices.length = Fintype.card V) (hpos : 1 ≤ vertices.length)
    (hall : ∀ v, v ∈ vertices) (T : CellTests V k) (h : ∀ q, (run q).1 = q.answer T)
    {query : Nat} (hq : ∀ q, (run q).2 ≤ query) :
    let n := Fintype.card V
    let D := 20 * (k + 1) * (n + k + 2) * (24 * (k + 1) ^ 2 * field)
    let M := (6 * k + 1) * (query + 20 * (field + 1)) + (n + 3) * field
    let C := (1 + 2 * n * (n + 1)) * field + 1
    (cellsWithWork run field vertices).2 ≤ cellGenerationSlots T vertices * (D + M + C) := by
  let n := Fintype.card V
  let descriptions := CellEnumeration.descriptions vertices k
  let ds := descriptions.length
  let D := 20 * (k + 1) * (n + k + 2) * (24 * (k + 1) ^ 2 * field)
  let M := (6 * k + 1) * (query + 20 * (field + 1)) + (n + 3) * field
  let C := (1 + 2 * n * (n + 1)) * field + 1
  let cost := D + M + C
  change _ ≤ _ * cost
  have hg := Nat.mul_le_mul_right (24 * (k + 1) ^ 2 * field)
    (CellEnumeration.descriptionsWithVisits_work vertices hpos k)
  rw [hlen] at hg
  have hD : _ ≤ ds * D := hg.trans_eq (by dsimp [D, ds, descriptions, n]; ring)
  have hM : (descriptions.map fun d => (maskWithWork run field vertices d).2).sum ≤ ds * (n * M) := by
    apply sum_bound
    intro d _
    simpa only [hlen, M, n] using maskWithWork_work run field vertices d hq
  have hmask : Prod.fst ∘ maskWithWork run field vertices = T.mask :=
    funext fun D => maskWithWork_result run field vertices hall D T h
  simp only [cellsWithWork, CellEnumeration.descriptionsWithVisits_result, cellGenerationSlots,
    List.map_map, hmask]
  have hC := dedupMasksWithWork_work field (descriptions.map T.mask)
  have hscale : ds * (D + n * M) ≤ ds * (n + 1) * (6 * k + 1) * cost := by
    rw [Nat.mul_assoc ds, Nat.mul_assoc ds]
    apply Nat.mul_le_mul_left
    calc
      D + n * M ≤ (n + 1) * cost := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add (by dsimp [cost]; omega)
          (Nat.mul_le_mul_left n (by dsimp [cost]; omega)) |>.trans_eq (Nat.add_comm _ _)
      _ ≤ _ := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · rw [Nat.mul_add] at hscale
    exact (Nat.add_le_add hD hM).trans hscale
  · have hc : C ≤ cost := by dsimp [cost]; omega
    exact hC.trans (Nat.mul_le_mul_left _ hc)

end Generation

end DSPP.Logarithmic
