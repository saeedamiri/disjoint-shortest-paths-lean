import DSPP.Logarithmic.TableWork

namespace DSPP.Sparse.Structural

open Logarithmic

/-- The value and bit work of a replay. Each field operation accounts for the
    address, padded payload and control, as in the graph preparation replay. -/
abbrev Run (α : Type*) := α × ℕ

variable {α β : Type*}

def mapRun (field : ℕ) (f : α → Run β) : List α → Run (List β)
  | [] => ([], field)
  | a :: as =>
    let b := f a
    let bs := mapRun field f as
    (b.1 :: bs.1, b.2 + bs.2 + 5 * field)

@[simp] theorem mapRun_result (field : ℕ) (f : α → Run β) (xs : List α) :
    (mapRun field f xs).1 = xs.map (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [mapRun, List.map_cons, ih]

theorem mapRun_work (field cap : ℕ) (f : α → Run β) (xs : List α)
    (h : ∀ a ∈ xs, (f a).2 ≤ cap) :
    (mapRun field f xs).2 ≤ xs.length * (cap + 5 * field) + field := by
  induction xs with
  | nil => simp [mapRun]
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [mapRun, List.length_cons]
    rw [Nat.succ_mul xs.length (cap + 5 * field)]
    omega

def filterRun (field : ℕ) (test : α → Run Bool) : List α → Run (List α)
  | [] => ([], field)
  | a :: as =>
    let res := test a
    let rest := filterRun field test as
    let out := if res.1 then a :: rest.1 else rest.1
    (out, res.2 + rest.2 + 6 * field)

@[simp] theorem filterRun_result (field : ℕ) (test : α → Run Bool) (xs : List α) :
    (filterRun field test xs).1 = xs.filter (fun x => (test x).1) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [filterRun, List.filter_cons, ih]

theorem filterRun_work (field cap : ℕ) (test : α → Run Bool) (xs : List α)
    (h : ∀ a ∈ xs, (test a).2 ≤ cap) :
    (filterRun field test xs).2 ≤ xs.length * (cap + 6 * field) + field := by
  induction xs with
  | nil => simp [filterRun]
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [filterRun, List.length_cons]
    rw [Nat.succ_mul xs.length (cap + 6 * field)]
    omega

def allRun (field : ℕ) (test : α → Run Bool) : List α → Run Bool
  | [] => (true, field)
  | a :: as =>
    let out := test a
    if out.1 then
      let rest := allRun field test as
      (rest.1, out.2 + rest.2 + 3 * field)
    else (false, out.2 + 3 * field)

@[simp] theorem allRun_result (field : ℕ) (test : α → Run Bool) (xs : List α) :
    (allRun field test xs).1 = xs.all (fun x => (test x).1) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : (test a).1 <;> simp [allRun, h, ih]

theorem allRun_work (field cap : ℕ) (test : α → Run Bool) (xs : List α)
    (h : ∀ a ∈ xs, (test a).2 ≤ cap) :
    (allRun field test xs).2 ≤ xs.length * (cap + 3 * field) + field := by
  induction xs with
  | nil => simp [allRun]
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [allRun, List.length_cons]
    rw [Nat.succ_mul xs.length (cap + 3 * field)]
    split <;> omega

def anyRun (field : ℕ) (test : α → Run Bool) (xs : List α) : Run Bool :=
  let out := allRun field (fun a => (!(test a).1, (test a).2)) xs
  (!out.1, out.2 + field)

@[simp] theorem anyRun_result (field : ℕ) (test : α → Run Bool) (xs : List α) :
    (anyRun field test xs).1 = xs.any (fun x => (test x).1) := by
  simp only [anyRun, allRun_result]
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : (test a).1 <;> simp [h, ih]

theorem anyRun_work (field cap : ℕ) (test : α → Run Bool) (xs : List α)
    (h : ∀ a ∈ xs, (test a).2 ≤ cap) :
    (anyRun field test xs).2 ≤ xs.length * (cap + 3 * field) + 2 * field := by
  have hw := allRun_work field cap (fun a => (!(test a).1, (test a).2)) xs h
  change (allRun field (fun a => (!(test a).1, (test a).2)) xs).2 + field ≤ _
  omega

def memRun [DecidableEq α] (field cost : ℕ) (a : α) (xs : List α) : Run Bool :=
  anyRun field (fun b => (decide (a = b), cost)) xs

@[simp] theorem memRun_result [DecidableEq α] (field cost : ℕ) (a : α) (xs : List α) :
    (memRun field cost a xs).1 = decide (a ∈ xs) := by
  apply Bool.eq_iff_iff.mpr
  simp only [memRun, anyRun_result, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨b, hb, he⟩ => he.symm ▸ hb, fun h => ⟨a, h, rfl⟩⟩

theorem memRun_work [DecidableEq α] (field cost : ℕ) (a : α) (xs : List α) :
    (memRun field cost a xs).2 ≤ xs.length * (cost + 3 * field) + 2 * field :=
  anyRun_work field cost _ xs (fun _ _ => le_rfl)

/-- Full linear scan price for a finite set. Every list representation may
    implement the membership test within this price. The set order is irrelevant
    to the result and to the chosen upper bound. -/
def memFinsetRun [DecidableEq α] (field cost : ℕ) (a : α) (as : Finset α) : Run Bool :=
  (decide (a ∈ as), as.card * (cost + 3 * field) + 2 * field)

@[simp] theorem memFinsetRun_result [DecidableEq α] (field cost : ℕ) (a : α) (as : Finset α) :
    (memFinsetRun field cost a as).1 = decide (a ∈ as) := rfl

theorem memFinsetRun_on_list [DecidableEq α] (field cost : ℕ) (a : α) (xs : List α)
    (h : xs.Nodup) :
    (memRun field cost a xs).1 = (memFinsetRun field cost a ⟨↑xs, h⟩).1 ∧
      (memRun field cost a xs).2 ≤ (memFinsetRun field cost a ⟨↑xs, h⟩).2 := by
  refine ⟨?_, ?_⟩
  · simp [Finset.mem_def]
  · exact memRun_work field cost a xs

def dedupRun (field : ℕ) (eq : α → α → Run Bool) : List α → Run (List α)
  | [] => ([], field)
  | a :: as =>
    let rest := dedupRun field eq as
    let seen := anyRun field (fun b => eq b a) rest.1
    let out := if seen.1 then rest.1 else a :: rest.1
    (out, rest.2 + seen.2 + 4 * field)

theorem dedupRun_result [DecidableEq β] (field : ℕ) (eq : α → α → Run Bool)
    (key : α → β) (h : ∀ a b, (eq a b).1 = decide (key a = key b)) (xs : List α) :
    (dedupRun field eq xs).1 = dedupOn key xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [dedupRun, dedupOn, anyRun_result, h, ih]

theorem dedupRun_work [DecidableEq β] (field cap : ℕ) (eq : α → α → Run Bool)
    (key : α → β) (h : ∀ a b, (eq a b).1 = decide (key a = key b)) (xs : List α)
    (hc : ∀ a ∈ xs, ∀ b ∈ xs, (eq a b).2 ≤ cap) :
    (dedupRun field eq xs).2 ≤
      (xs.length + 1) ^ 2 * (cap + 6 * field) := by
  induction xs with
  | nil => simp [dedupRun]; omega
  | cons a xs ih =>
    let rest := dedupRun field eq xs
    have hr : rest.1 = dedupOn key xs := dedupRun_result field eq key h xs
    have hl : rest.1.length ≤ xs.length := hr ▸ (dedupOn_sublist key xs).length_le
    have hb (b) (hm : b ∈ rest.1) : (eq b a).2 ≤ cap := by
      rw [hr] at hm
      exact hc b (by simp [(dedupOn_sublist key xs).subset hm]) a (by simp)
    have ha := anyRun_work field cap (fun b => eq b a) rest.1 hb
    have hl' := Nat.mul_le_mul_right (cap + 3 * field) hl
    have ht := ih (fun b hb c hc' => hc b (by simp [hb]) c (by simp [hc']))
    simp only [dedupRun, List.length_cons]
    change rest.2 + (anyRun field (fun b => eq b a) rest.1).2 + 4 * field ≤ _
    calc
      _ ≤ (xs.length + 1) ^ 2 * (cap + 6 * field) +
          xs.length * (cap + 3 * field) + 6 * field := by
        change rest.2 ≤ _ at ht
        omega
      _ ≤ (xs.length + 1) ^ 2 * (cap + 6 * field) + (xs.length + 1) * (cap + 6 * field) := by
        rw [Nat.add_mul, Nat.one_mul]
        have := Nat.mul_le_mul_left xs.length (show cap + 3 * field ≤ cap + 6 * field by omega)
        omega
      _ ≤ _ := by
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by nlinarith)

end DSPP.Sparse.Structural
