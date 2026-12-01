import DSPP.Sparse.SolverStructuralCells
import DSPP.Sparse.SolverSlots

namespace DSPP.Sparse.Structural

open Instance Logarithmic

variable {α : Type*}

private def placeRun (field : ℕ) (cmp : α → α → Run Bool) (a : α) :
    List α → Run (List α)
  | [] => ([a], 6 * field)
  | b :: bs =>
    let order := cmp a b
    if order.1 then (a :: b :: bs, order.2 + 8 * field)
    else
      let out := placeRun field cmp a bs
      (b :: out.1, order.2 + out.2 + 8 * field)

private theorem placeRun_result (field : ℕ) (cmp : α → α → Run Bool) (r : α → α → Prop)
    [DecidableRel r] (hr : ∀ a b, (cmp a b).1 = decide (r a b)) (a : α) (xs : List α) :
    (placeRun field cmp a xs).1 = xs.orderedInsert r a := by
  induction xs with
  | nil => rfl
  | cons b bs ih => by_cases h : r a b <;> simp [placeRun, hr, h, ih]

private theorem placeRun_work (field cap : ℕ) (cmp : α → α → Run Bool) (a : α) (xs : List α)
    (hc : ∀ b ∈ xs, (cmp a b).2 ≤ cap) :
    (placeRun field cmp a xs).2 ≤ xs.length * (cap + 8 * field) + 6 * field := by
  induction xs with
  | nil => simp [placeRun]
  | cons b bs ih =>
    have hb := hc b (by simp)
    have ht := ih (fun c hm => hc c (by simp [hm]))
    simp only [placeRun, List.length_cons]
    rw [Nat.succ_mul bs.length (cap + 8 * field)]
    split <;> omega

def sortRun (field : ℕ) (cmp : α → α → Run Bool) : List α → Run (List α)
  | [] => ([], field)
  | a :: as =>
    let tail := sortRun field cmp as
    let out := placeRun field cmp a tail.1
    (out.1, tail.2 + out.2 + 4 * field)

theorem sortRun_result (field : ℕ) (cmp : α → α → Run Bool) (r : α → α → Prop)
    [DecidableRel r] (hr : ∀ a b, (cmp a b).1 = decide (r a b)) (xs : List α) :
    (sortRun field cmp xs).1 = xs.insertionSort r := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [sortRun, placeRun_result field cmp r hr, ih, List.insertionSort_cons]

theorem insertionSort_toFinset [DecidableEq α] (r : α → α → Prop)
    [DecidableRel r] [IsTrans α r] [Std.Antisymm r] [Std.Total r] (xs : List α) (h : xs.Nodup) :
    xs.insertionSort r = xs.toFinset.sort r := by
  rw [← List.mergeSort_eq_insertionSort r]
  unfold Finset.sort
  rw [← List.toFinset_eq h, Multiset.coe_sort]

theorem sortSetRun_result [DecidableEq α] (field : ℕ) (cmp : α → α → Run Bool) (r : α → α → Prop)
    [DecidableRel r] [IsTrans α r] [Std.Antisymm r] [Std.Total r]
    (hr : ∀ a b, (cmp a b).1 = decide (r a b)) (xs : List α) (h : xs.Nodup) :
    (sortRun field cmp xs).1 = xs.toFinset.sort r := by
  rw [sortRun_result field cmp r hr, insertionSort_toFinset r _ h]

theorem sortRun_work (field cap : ℕ) (cmp : α → α → Run Bool) (r : α → α → Prop)
    [DecidableRel r] (hr : ∀ a b, (cmp a b).1 = decide (r a b)) (xs : List α)
    (hc : ∀ a ∈ xs, ∀ b ∈ xs, (cmp a b).2 ≤ cap) :
    (sortRun field cmp xs).2 ≤ (xs.length + 1) ^ 2 * (cap + 10 * field) := by
  induction xs with
  | nil => simp [sortRun]; omega
  | cons a xs ih =>
    let tail := sortRun field cmp xs
    have ht : tail.1 = xs.insertionSort r := sortRun_result field cmp r hr xs
    have hp := placeRun_work field cap cmp a tail.1 fun b h => hc a (by simp) b (by
      rw [ht, List.mem_insertionSort] at h
      simp [h])
    have hl : tail.1.length = xs.length := by rw [ht, List.length_insertionSort]
    rw [hl] at hp
    have hw := ih (fun a ha b hb => hc a (by simp [ha]) b (by simp [hb]))
    change tail.2 ≤ _ at hw
    have hu : xs.length * (cap + 8 * field) + 10 * field ≤
        (xs.length + 1) * (cap + 10 * field) := by
      rw [Nat.add_mul, Nat.one_mul]
      have := Nat.mul_le_mul_left xs.length (show cap + 8 * field ≤ cap + 10 * field by omega)
      omega
    simp only [sortRun, List.length_cons]
    change tail.2 + (placeRun field cmp a tail.1).2 + 4 * field ≤ _
    calc
      _ ≤ (xs.length + 1) ^ 2 * (cap + 10 * field) + (xs.length + 1) * (cap + 10 * field) := by omega
      _ ≤ _ := by
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by nlinarith)

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {G : Instance V k}

def maskKeyRun (field : ℕ) (input : TableInput G) (A : Finset V) : Run (List Bool) :=
  mapRun field (fun v => memFinsetRun field field v A) input.vertices

@[simp] theorem maskKeyRun_result (field : ℕ) (input : TableInput G) (A : Finset V) :
    (maskKeyRun field input A).1 = input.vertices.map (fun v => decide (v ∈ A)) := by
  simp [maskKeyRun]

def maskKeyBudget (field vertices : ℕ) : ℕ :=
  vertices * (vertices * (field + 3 * field) + 2 * field + 5 * field) + field

theorem maskKeyRun_work (field : ℕ) (input : TableInput G) (A : Finset V) :
    (maskKeyRun field input A).2 ≤ maskKeyBudget field (Fintype.card V) := by
  have hA := Finset.card_le_univ A
  have hw := mapRun_work field (Fintype.card V * (field + 3 * field) + 2 * field)
    (fun v => memFinsetRun field field v A) input.vertices fun _ _ =>
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hA) _
  simpa only [maskKeyRun, maskKeyBudget, input.length_vertices] using hw

/-- The two key scans each perform a sequence of vertex membership tests.
    Comparing the resulting words scans at most both full bit spines. -/
def maskCmpRun (field : ℕ) (input : TableInput G) (A B : Finset V) : Run Bool :=
  let a := maskKeyRun field input A
  let b := maskKeyRun field input B
  (decide (a.1 ≤ b.1), a.2 + b.2 + 16 * field * (a.1.length + b.1.length + 1))

theorem maskCmpRun_result (field : ℕ) (input : TableInput G) (A B : Finset V) :
    (maskCmpRun field input A B).1 = decide
      (input.vertices.map (fun v => decide (v ∈ A)) ≤ input.vertices.map (fun v => decide (v ∈ B))) := by
  simp [maskCmpRun]

def maskCmpBudget (field vertices : ℕ) : ℕ :=
  2 * maskKeyBudget field vertices + 16 * field * (vertices + vertices + 1)

theorem maskCmpRun_work (field : ℕ) (input : TableInput G) (A B : Finset V) :
    (maskCmpRun field input A B).2 ≤ maskCmpBudget field (Fintype.card V) := by
  have ha := maskKeyRun_work field input A
  have hb := maskKeyRun_work field input B
  simp only [maskCmpRun, maskCmpBudget, maskKeyRun_result, List.length_map, input.length_vertices]
  omega

def orderedCellsRun (field : ℕ) (input : TableInput G) (T : Comparisons V k) : Run (List (Finset V)) :=
  let cells := cellsRun field input T
  let ordered := sortRun field (maskCmpRun field input) cells.1
  (ordered.1, cells.2 + ordered.2 + 3 * field)

def cellOrder (input : TableInput G) (A B : Finset V) : Prop :=
  input.vertices.map (fun v => decide (v ∈ A)) ≤ input.vertices.map (fun v => decide (v ∈ B))

instance (input : TableInput G) : DecidableRel (cellOrder input) :=
  fun A B => inferInstanceAs (Decidable (input.vertices.map (fun v => decide (v ∈ A)) ≤
    input.vertices.map (fun v => decide (v ∈ B))))

instance (input : TableInput G) : IsTrans (Finset V) (cellOrder input) :=
  ⟨fun _ _ _ a b => le_trans a b⟩

instance (input : TableInput G) : Std.Antisymm (cellOrder input) :=
  ⟨fun A B hab hba => by
    have h : input.vertices.map (fun v => decide (v ∈ A)) =
        input.vertices.map (fun v => decide (v ∈ B)) := le_antisymm hab hba
    ext v
    have hv := List.map_inj_left.mp h v (input.vertices_complete v)
    simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp hv⟩

instance (input : TableInput G) : Std.Total (cellOrder input) :=
  ⟨fun _ _ => le_total _ _⟩

theorem orderedCellsRun_result (field : ℕ) (input : TableInput G) (T : Comparisons V k) :
    (orderedCellsRun field input T).1 = EncodedTable.orderedCells input T := by
  unfold orderedCellsRun
  dsimp only
  rw [sortSetRun_result field _ (cellOrder input) (maskCmpRun_result field input) _ (cellsRun_nodup field input T),
    cellsRun_result]
  rfl

def orderedCellsBudget (field vertices roles : ℕ) : ℕ :=
  cellsBudget field vertices roles + (EncodedTable.rowSlots vertices roles 0 + 1) ^ 2 *
    (maskCmpBudget field vertices + 10 * field) + 3 * field

theorem orderedCellsRun_work (field : ℕ) (input : TableInput G) (T : Comparisons V k) :
    (orderedCellsRun field input T).2 ≤ orderedCellsBudget field (Fintype.card V) k := by
  let cells := cellsRun field input T
  have h := sortRun_work field _ (maskCmpRun field input) (cellOrder input)
    (maskCmpRun_result field input) cells.1 (fun a _ b _ => maskCmpRun_work field input a b)
  have hc : cells.1.length ≤ Fintype.card (CellDescription V k) := by
    rw [← List.toFinset_card_of_nodup (cellsRun_nodup field input T), cellsRun_result]
    exact cells_bound T
  have hb := h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_right hc 1) 2))
  unfold orderedCellsBudget
  rw [← show Fintype.card (CellDescription V k) = EncodedTable.rowSlots (Fintype.card V) k 0 by
    rw [cellDescription_card, EncodedTable.rowSlots, pow_zero, Nat.mul_one]]
  exact Nat.add_le_add_right (Nat.add_le_add (cellsRun_work field input T) hb) _

end DSPP.Sparse.Structural
