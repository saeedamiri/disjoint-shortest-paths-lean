import DSPP.Logarithmic.TableWork

namespace DSPP.Logarithmic

section Lists

variable {α β : Type*}

/-- Track the predicates actually attempted by a short-circuit scan. -/
def anyTrace (test : α → Bool) : List α → Bool × Nat
  | [] => (false, 0)
  | a :: as =>
    if test a then (true, 1)
    else
      let rest := anyTrace test as
      (rest.1, rest.2 + 1)

theorem anyTrace_result (test : α → Bool) (as : List α) :
    (anyTrace test as).1 = as.any test := by
  induction as with
  | nil => rfl
  | cons a as ih => cases h : test a <;> simp [anyTrace, h, ih]

theorem anyTrace_visits (test : α → Bool) (as : List α) :
    (anyTrace test as).2 ≤ as.length := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    unfold anyTrace
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ ih

/-- Use the retained suffix in both the result and work calculation. The
returned count concerns comparisons on that suffix. -/
def dedupTrace [DecidableEq β] (key : α → β) : List α → List α × Nat
  | [] => ([], 0)
  | a :: as =>
    let tail := dedupTrace key as
    let search := anyTrace (fun b => decide (key b = key a)) tail.1
    (if search.1 then tail.1 else a :: tail.1, tail.2 + search.2)

theorem dedupTrace_result [DecidableEq β] (key : α → β) (as : List α) :
    (dedupTrace key as).1 = dedupOn key as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [dedupTrace, dedupOn, anyTrace_result, ih]

theorem dedupTrace_visits [DecidableEq β] (key : α → β) (as : List α) :
    (dedupTrace key as).2 ≤ dedupProbes key as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [dedupTrace, dedupProbes, dedupTrace_result]
    exact Nat.add_le_add ih (anyTrace_visits _ _)

/-- Build each tuple batch once. The middle field is its length, maintained
as records are created. The final field counts tuples across all depths. -/
def tuplesWithWork (alphabet : List α) : Nat → List (List α) × Nat × Nat
  | 0 => ([[]], 1, 1)
  | w + 1 =>
    let tails := tuplesWithWork alphabet w
    let next := alphabet.foldr (fun a out =>
      ((tails.1.map (a :: ·)) ++ out.1, tails.2.1 + out.2)) ([], 0)
    ([] :: next.1, next.2 + 1, tails.2.2 + (next.2 + 1))

private theorem folded_prefixBatch (alphabet : List α) (tails : List (List α)) :
    alphabet.foldr (fun a (out : List (List α) × Nat) =>
        ((tails.map (a :: ·)) ++ out.1, tails.length + out.2)) ([], 0) =
      (alphabet.flatMap (fun a => tails.map (a :: ·)),
        (alphabet.flatMap (fun a => tails.map (a :: ·))).length) := by
  induction alphabet with
  | nil => rfl
  | cons a as ih => simp only [List.foldr_cons, ih, List.flatMap_cons, List.length_append, List.length_map]

theorem tuplesWithWork_eq (alphabet : List α) (w : Nat) :
    tuplesWithWork alphabet w =
      (boundedTuples alphabet w, (boundedTuples alphabet w).length, tupleRecords alphabet w) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [tuplesWithWork, ih, folded_prefixBatch, boundedTuples, List.length_cons, tupleRecords]

end Lists

end DSPP.Logarithmic
