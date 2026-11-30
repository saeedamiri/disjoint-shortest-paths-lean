import DSPP.Logarithmic.PreparedBitScan

namespace DSPP.Logarithmic.Preprocess

open DirectedInput

/-- The order replay follows stable merge sort and invokes the supplied
comparison on the two actual list heads. The field charges cover advancing a
head, copying the chosen node, glue, and a final traversal of any remainder. -/
def preparedMerge {α : Type*} (cmp : α → α → PreparedBitRun Bool)
    (access : Nat) (left right : List α) : PreparedBitRun (List α) :=
  match left, right with
  | [], ys => (ys, (ys.length + 1) * (8 * access))
  | xs, [] => (xs, (xs.length + 1) * (8 * access))
  | x :: xs, y :: ys =>
    let r := cmp x y
    if r.1 then
      let tail := preparedMerge cmp access xs (y :: ys)
      (x :: tail.1, r.2 + tail.2 + 8 * access)
    else
      let tail := preparedMerge cmp access (x :: xs) ys
      (y :: tail.1, r.2 + tail.2 + 8 * access)
termination_by left.length + right.length

theorem preparedMerge_result {α : Type*} (cmp : α → α → PreparedBitRun Bool)
    (access : Nat) (left right : List α) :
    (preparedMerge cmp access left right).1 = left.merge right (fun a b => (cmp a b).1) := by
  cases left with
  | nil => simp [preparedMerge]
  | cons x xs =>
    cases right with
    | nil => simp [preparedMerge]
    | cons y ys =>
      rw [preparedMerge, List.merge]
      cases h : (cmp x y).1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact congrArg (List.cons y) (preparedMerge_result cmp access (x :: xs) ys)
      | true =>
        simp only [↓reduceIte]
        exact congrArg (List.cons x) (preparedMerge_result cmp access xs (y :: ys))
termination_by left.length + right.length

theorem preparedMerge_work {α : Type*} (cmp : α → α → PreparedBitRun Bool)
    (access cap : Nat) (h : ∀ a b, (cmp a b).2 ≤ cap) (left right : List α) :
    (preparedMerge cmp access left right).2 ≤
      (left.length + right.length) * (cap + 8 * access) + 8 * access := by
  cases left with
  | nil => simp [preparedMerge, Nat.mul_add, Nat.add_mul]
  | cons x xs =>
    cases right with
    | nil =>
      simp only [preparedMerge, List.length_cons, List.length_nil, Nat.add_zero, Nat.mul_add,
        Nat.add_mul, Nat.one_mul]
      omega
    | cons y ys =>
      have hc := h x y
      rw [preparedMerge]
      cases he : (cmp x y).1 with
      | false =>
        have ih := preparedMerge_work cmp access cap h (x :: xs) ys
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] at ih ⊢
        have hLen : xs.length + 1 + (ys.length + 1) = xs.length + 1 + ys.length + 1 := by omega
        rw [hLen, Nat.succ_mul (xs.length + 1 + ys.length)]
        omega
      | true =>
        have ih := preparedMerge_work cmp access cap h xs (y :: ys)
        simp only [↓reduceIte, List.length_cons] at ih ⊢
        have hLen : xs.length + 1 + (ys.length + 1) = xs.length + (ys.length + 1) + 1 := by omega
        rw [hLen, Nat.succ_mul (xs.length + (ys.length + 1))]
        omega
termination_by left.length + right.length

open List.MergeSort.Internal in
/-- The split is the one used by `List.mergeSort`. The linear split charge
covers measuring the list, halving its length and copying the left spine in
the bit-addressed list model. -/
def preparedMergeSort {α : Type*} (cmp : α → α → PreparedBitRun Bool) (access : Nat) :
    (xs : List α) → PreparedBitRun (List α)
  | [] => ([], 2 * access)
  | [a] => ([a], 2 * access)
  | a :: b :: xs =>
    let lr := splitInTwo ⟨a :: b :: xs, rfl⟩
    have := by simpa using lr.1.2
    have := by simpa using lr.2.2
    let l := preparedMergeSort cmp access lr.1
    let r := preparedMergeSort cmp access lr.2
    let out := preparedMerge cmp access l.1 r.1
    (out.1, l.2 + r.2 + out.2 + ((a :: b :: xs).length + 1) * (16 * access))
termination_by xs => xs.length

open List.MergeSort.Internal in
theorem preparedMergeSort_result {α : Type*} (cmp : α → α → PreparedBitRun Bool)
    (access : Nat) (xs : List α) :
    (preparedMergeSort cmp access xs).1 = xs.mergeSort (fun a b => (cmp a b).1) := by
  match xs with
  | [] => rw [preparedMergeSort, List.mergeSort]
  | [_] => rw [preparedMergeSort, List.mergeSort]
  | a :: b :: xs =>
    let lr := splitInTwo ⟨a :: b :: xs, rfl⟩
    have := by simpa using lr.1.2
    have := by simpa using lr.2.2
    rw [preparedMergeSort, List.mergeSort, preparedMerge_result]
    change List.merge (preparedMergeSort cmp access lr.1).1 (preparedMergeSort cmp access lr.2).1
      (fun a b => (cmp a b).1) = _
    rw [preparedMergeSort_result cmp access lr.1, preparedMergeSort_result cmp access lr.2]
termination_by xs.length

private theorem preparedMergeSort_sizeBound (l r : Nat) (hl : 1 ≤ l) (hr : 1 ≤ r) :
    (2 * l ^ 2 + 1) + (2 * r ^ 2 + 1) + (l + r + 1) ≤ 2 * (l + r) ^ 2 + 1 := by
  have ha : l ≤ l * r := Nat.le_mul_of_pos_right _ (by omega)
  have hb : r ≤ l * r := Nat.le_mul_of_pos_left _ (by omega)
  have hc : 1 ≤ l * r := by omega
  calc
    _ ≤ 2 * l ^ 2 + 2 * r ^ 2 + 4 * (l * r) + 1 := by omega
    _ = _ := by ring

open List.MergeSort.Internal in
theorem preparedMergeSort_work {α : Type*} (cmp : α → α → PreparedBitRun Bool)
    (access cap : Nat) (h : ∀ a b, (cmp a b).2 ≤ cap) (xs : List α) :
    (preparedMergeSort cmp access xs).2 ≤ (2 * xs.length ^ 2 + 1) * (cap + 40 * access) := by
  match xs with
  | [] => simp [preparedMergeSort]; omega
  | [_] => simp [preparedMergeSort]; omega
  | a :: b :: xs =>
    let entries := a :: b :: xs
    let lr := splitInTwo ⟨a :: b :: xs, rfl⟩
    have hsplitL := lr.1.2
    have hsplitR := lr.2.2
    have hLeft := preparedMergeSort_work cmp access cap h lr.1
    have hRight := preparedMergeSort_work cmp access cap h lr.2
    let l := (preparedMergeSort cmp access lr.1).1
    let r := (preparedMergeSort cmp access lr.2).1
    have hm := preparedMerge_work cmp access cap h l r
    have hl : l.length = lr.1.val.length := by
      dsimp only [l]; rw [preparedMergeSort_result, List.length_mergeSort]
    have hr : r.length = lr.2.val.length := by
      dsimp only [r]; rw [preparedMergeSort_result, List.length_mergeSort]
    rw [hl, hr] at hm
    have hLen : lr.1.val.length + lr.2.val.length = entries.length := by
      change lr.1.val.length = (entries.length + 1) / 2 at hsplitL
      change lr.2.val.length = entries.length / 2 at hsplitR
      omega
    have hL : 1 ≤ lr.1.val.length := by simp only [entries, List.length_cons] at hLen ⊢; omega
    have hR : 1 ≤ lr.2.val.length := by simp only [entries, List.length_cons] at hLen ⊢; omega
    rw [hLen] at hm
    have hsz := preparedMergeSort_sizeBound _ _ hL hR
    rw [hLen] at hsz
    let bnd := cap + 40 * access
    have hMerge : (preparedMerge cmp access l r).2 + (entries.length + 1) * (16 * access) ≤
        (entries.length + 1) * bnd := by
      apply (Nat.add_le_add_right hm _).trans
      rw [show (entries.length + 1) * bnd =
        entries.length * (cap + 8 * access) + (cap + 32 * access) +
          entries.length * (32 * access) + 8 * access by unfold bnd; ring]
      rw [Nat.add_mul, Nat.one_mul]
      have h := Nat.mul_le_mul_left entries.length (show 16 * access ≤ 32 * access by omega)
      omega
    rw [preparedMergeSort]
    change (preparedMergeSort cmp access lr.1).2 + (preparedMergeSort cmp access lr.2).2 +
      (preparedMerge cmp access l r).2 + (entries.length + 1) * (16 * access) ≤ _
    have ht := Nat.add_le_add (Nat.add_le_add hLeft hRight) hMerge
    change _ ≤ (2 * lr.1.val.length ^ 2 + 1) * bnd + (2 * lr.2.val.length ^ 2 + 1) * bnd +
      (entries.length + 1) * bnd at ht
    rw [← Nat.add_mul, ← Nat.add_mul] at ht
    exact (by omega : _ ≤ _).trans ((Nat.mul_le_mul_right bnd hsz) : _ ≤ _)
termination_by xs.length
decreasing_by
  all_goals dsimp only [lr] at hsplitL hsplitR
  all_goals simp only [List.length_cons] at hsplitL hsplitR ⊢
  all_goals omega

end DSPP.Logarithmic.Preprocess
