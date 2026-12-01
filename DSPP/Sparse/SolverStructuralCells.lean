import DSPP.Sparse.SolverStructuralRows

namespace DSPP.Sparse.Structural

open Logarithmic

theorem product_length {α β : Type*} (as : List α) (bs : List β) :
    (as.product bs).length = as.length * bs.length := List.length_product as bs

private theorem product_mem {α β : Type*} {as : List α} {bs : List β} {a : α} {b : β} :
    (a, b) ∈ as.product bs ↔ a ∈ as ∧ b ∈ bs := List.mem_product

private def vectorRun {α : Type*} (field : ℕ) (as : List α) :
    (k : ℕ) → Run (List (Fin k → α))
  | 0 => ([Fin.elim0], 8 * field)
  | k + 1 =>
    let tail := vectorRun field as k
    let out := (as.product tail.1).map fun (a, f) => Fin.cons a f
    (out, tail.2 + 32 * field * (as.length + out.length + 1))

private theorem vectorRun_length {α : Type*} (field : ℕ) (as : List α) (k : ℕ) :
    (vectorRun field as k).1.length = as.length ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [vectorRun, product_length, ih, pow_succ, Nat.mul_comm]

private theorem vectorRun_work {α : Type*} (field : ℕ) (as : List α) (k : ℕ)
    (h : 0 < as.length) :
    (vectorRun field as k).2 ≤ 32 * field * ((k + 1) * (as.length + as.length ^ k + 1)) := by
  induction k with
  | zero =>
    simp only [vectorRun, pow_zero, Nat.zero_add, Nat.one_mul]
    have := Nat.mul_le_mul_left (32 * field) (show 1 ≤ as.length + 1 + 1 by omega)
    omega
  | succ k ih =>
    have hpow : as.length ^ k ≤ as.length ^ (k + 1) := Nat.pow_le_pow_right h (by omega)
    have hstep : (k + 1) * (as.length + as.length ^ k + 1) ≤
        (k + 1) * (as.length + as.length ^ (k + 1) + 1) := by gcongr
    have hv := ih.trans (Nat.mul_le_mul_left _ hstep)
    simp only [vectorRun, List.length_map, product_length, vectorRun_length]
    rw [show as.length * as.length ^ k = as.length ^ (k + 1) by rw [pow_succ, Nat.mul_comm]]
    refine (Nat.add_le_add_right hv _).trans_eq ?_
    ring

private theorem vectorRun_complete {α : Type*} (field : ℕ) (as : List α)
    (h : ∀ a, a ∈ as) (k : ℕ) (f : Fin k → α) : f ∈ (vectorRun field as k).1 := by
  induction k with
  | zero =>
    have : f = Fin.elim0 := funext (fun i => Fin.elim0 i)
    simp [vectorRun, this]
  | succ k ih =>
    simp only [vectorRun, List.mem_map]
    exact ⟨(f 0, Fin.tail f), product_mem.mpr ⟨h _, ih _⟩, Fin.cons_self_tail f⟩

variable {V : Type*} {k : ℕ}

/-- Cartesian construction of threshold vectors and paired bounds. A field
    stores a closure handle for `Fin.cons`, so dereferencing any coordinate
    can take up to `k + 1` field reads. -/
def boxDescriptionsRun (field : ℕ) (vs : List V) (k : ℕ) : Run (List (BoxDescription V k)) :=
  let sides : List (SideIndex V) := none :: some none :: vs.map (some ∘ some)
  let vectors := vectorRun field sides k
  let boxes := vectors.1.product vectors.1
  (boxes, 16 * field * (vs.length + 2) + vectors.2 +
    32 * field * (vectors.1.length + boxes.length + 1))

theorem boxDescriptionsRun_length (field : ℕ) (vs : List V) (k : ℕ) :
    (boxDescriptionsRun field vs k).1.length = ((vs.length + 2) ^ k) ^ 2 := by
  simp [boxDescriptionsRun, product_length, vectorRun_length, pow_two, Nat.add_assoc]

theorem boxDescriptionsRun_complete (field : ℕ) (vs : List V) (hv : ∀ v, v ∈ vs)
    (D : BoxDescription V k) : D ∈ (boxDescriptionsRun field vs k).1 := by
  let sides : List (SideIndex V) := none :: some none :: vs.map (some ∘ some)
  have hs : ∀ a, a ∈ sides := by
    intro a
    cases a with
    | none => simp [sides]
    | some a => cases a <;> simp [sides, hv]
  exact List.mem_product.mpr ⟨vectorRun_complete field sides hs k D.1,
    vectorRun_complete field sides hs k D.2⟩

/-- Each layer shares its input list. The product charges the left visits
    and the output spine even when a product is empty. -/
def cellDescriptionsRun (field : ℕ) (vs : List V) (k : ℕ) : Run (List (CellDescription V k)) :=
  let boxes := boxDescriptionsRun field vs k
  let removed := none :: boxes.1.map some
  let cells := boxes.1.product removed
  (cells, boxes.2 + 16 * field * (boxes.1.length + 1) +
    32 * field * (boxes.1.length + cells.length + 1))

theorem cellDescriptionsRun_length (field : ℕ) (vs : List V) (k : ℕ) :
    (cellDescriptionsRun field vs k).1.length =
      ((vs.length + 2) ^ k) ^ 2 * (((vs.length + 2) ^ k) ^ 2 + 1) := by
  simp [cellDescriptionsRun, product_length, boxDescriptionsRun_length]

theorem cellDescriptionsRun_complete (field : ℕ) (vs : List V) (hv : ∀ v, v ∈ vs)
    (D : CellDescription V k) : D ∈ (cellDescriptionsRun field vs k).1 := by
  have h (B : BoxDescription V k) := boxDescriptionsRun_complete field vs hv B
  rcases D with ⟨D, _ | E⟩ <;> simp [cellDescriptionsRun, product_mem, h]

theorem boxDescriptionsRun_work (field : ℕ) (vs : List V) (k : ℕ) :
    (boxDescriptionsRun field vs k).2 ≤
      256 * field * ((k + 1) * (vs.length + 3) * ((vs.length + 2) ^ k) ^ 2) := by
  let sides : List (SideIndex V) := none :: some none :: vs.map (some ∘ some)
  let a := (vs.length + 2) ^ k
  let b := vs.length + 3
  have ha : 1 ≤ a := Nat.one_le_pow _ _ (by omega)
  have hb : 1 ≤ b := by unfold b; omega
  have ha₂ : a ≤ a ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ ha
  have hp : a ^ 2 ≤ (k + 1) * b * a ^ 2 := by
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos k) hb)
  have h₁ : vs.length + 2 ≤ (k + 1) * b * a ^ 2 :=
    (show vs.length + 2 ≤ b by unfold b; omega).trans
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos k)).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have h₂ : (k + 1) * (vs.length + 2 + a + 1) ≤ 2 * ((k + 1) * b * a ^ 2) := by
    have hba := Nat.le_mul_of_pos_right b (show 0 < a ^ 2 by positivity)
    have hab := Nat.le_mul_of_pos_left (a ^ 2) hb
    have hba' : vs.length + 2 + 1 ≤ b * a ^ 2 := hba
    have hab' : a ≤ b * a ^ 2 := ha₂.trans hab
    refine (Nat.mul_le_mul_left (k + 1) (show vs.length + 2 + a + 1 ≤
      b * a ^ 2 + b * a ^ 2 by omega)).trans_eq (by ring)
  have h₃ : a + a ^ 2 + 1 ≤ 3 * ((k + 1) * b * a ^ 2) := by omega
  have hw := vectorRun_work field sides k (by simp [sides])
  simp only [sides, List.length_cons, List.length_map] at hw
  change (vectorRun field sides k).2 ≤ 32 * field * ((k + 1) * (vs.length + 2 + a + 1)) at hw
  simp only [boxDescriptionsRun, product_length, vectorRun_length, List.length_cons,
    List.length_map]
  change 16 * field * (vs.length + 2) + (vectorRun field sides k).2 +
    32 * field * (a + a * a + 1) ≤ 256 * field * ((k + 1) * b * a ^ 2)
  rw [← pow_two a]
  have hm₁ := Nat.mul_le_mul_left (16 * field) h₁
  have hm₂ := hw.trans (Nat.mul_le_mul_left (32 * field) h₂)
  have hm₃ := Nat.mul_le_mul_left (32 * field) h₃
  let scale := (k + 1) * b * a ^ 2
  change _ ≤ 16 * field * scale at hm₁
  rw [show 32 * field * (2 * scale) = 64 * field * scale by ring] at hm₂
  rw [show 32 * field * (3 * scale) = 96 * field * scale by ring] at hm₃
  change _ ≤ 256 * field * scale
  rw [show 256 * field * scale = 256 * (field * scale) by ring]
  rw [show 16 * field * scale = 16 * (field * scale) by ring] at hm₁
  rw [show 64 * field * scale = 64 * (field * scale) by ring] at hm₂
  rw [show 96 * field * scale = 96 * (field * scale) by ring] at hm₃
  omega

def cellDescriptionsBudget (field vertices roles : ℕ) : ℕ :=
  let boxes := ((vertices + 2) ^ roles) ^ 2
  let cells := boxes * (boxes + 1)
  256 * field * ((roles + 1) * (vertices + 3) * boxes) +
    16 * field * (boxes + 1) + 32 * field * (boxes + cells + 1)

theorem cellDescriptionsRun_work (field : ℕ) (vs : List V) (k : ℕ) :
    (cellDescriptionsRun field vs k).2 ≤ cellDescriptionsBudget field vs.length k := by
  have h := boxDescriptionsRun_work field vs k
  simp only [cellDescriptionsRun, cellDescriptionsBudget, boxDescriptionsRun_length,
    product_length, List.length_cons, List.length_map]
  exact Nat.add_le_add_right (Nat.add_le_add_right h _) _

variable [Fintype V] [DecidableEq V]

/-- Reuse an already deduplicated list as a finite set. -/
def setOfNodup {α : Type*} (xs : List α) (h : xs.Nodup) : Finset α := ⟨↑xs, h⟩

@[simp] theorem mem_setOfNodup {α : Type*} (xs : List α) (h : xs.Nodup) (a : α) :
    a ∈ setOfNodup xs h ↔ a ∈ xs := by simp [setOfNodup, Finset.mem_def]

private def sideRun (field : ℕ) (T : V → Bool) (a : SideIndex V) : Run Bool :=
  match a with
  | none => (true, 2 * field)
  | some none => (false, 3 * field)
  | some (some bound) => (T bound, 12 * field)

omit [Fintype V] in
private theorem sideRun_result (field : ℕ) (T : V → Bool) (a : SideIndex V) :
    (sideRun field T a).1 = sideTest T a := by rcases a with (_ | _ | _) <;> rfl

private def boxTestRun (field : ℕ) (T : Comparisons V k) (B : BoxDescription V k) (v : V) :
    Run Bool :=
  let out := allRun field (fun j =>
    let lo := sideRun field (fun b => T j b v) (B.1 j)
    let hi := sideRun field (fun b => T j v b) (B.2 j)
    (lo.1 && hi.1, lo.2 + hi.2 + 12 * field * (k + 1))) (List.finRange k)
  (out.1, out.2 + 8 * field * (k + 1))

private theorem boxTestRun_result (field : ℕ) (T : Comparisons V k) (B : BoxDescription V k) (v : V) :
    (boxTestRun field T B v).1 = T.boxTest B v := by
  simp only [boxTestRun, allRun_result, sideRun_result, Comparisons.boxTest, Comparisons.lower, Comparisons.upper]

omit [Fintype V] in
private theorem boxTestRun_work (field : ℕ) (T : Comparisons V k) (B : BoxDescription V k) (v : V) :
    (boxTestRun field T B v).2 ≤
      k * (27 * field + 12 * field * (k + 1)) + field + 8 * field * (k + 1) := by
  unfold boxTestRun
  dsimp only
  apply Nat.add_le_add_right
  have h (a : SideIndex V) (f : V → Bool) : (sideRun field f a).2 ≤ 12 * field := by
    rcases a with (_ | _ | _) <;> simp [sideRun] <;> omega
  have hw := allRun_work field (24 * field + 12 * field * (k + 1))
    (fun j => let lo := sideRun field (fun b => T j b v) (B.1 j)
              let hi := sideRun field (fun b => T j v b) (B.2 j)
              (lo.1 && hi.1, lo.2 + hi.2 + 12 * field * (k + 1))) (List.finRange k)
    (fun j _ => by have h₁ := h (B.1 j) (fun b => T j b v)
                   have h₂ := h (B.2 j) (fun b => T j v b)
                   dsimp only; omega)
  rw [List.length_finRange, show 24 * field + 12 * field * (k + 1) + 3 * field =
    27 * field + 12 * field * (k + 1) by ring] at hw
  exact hw

private def cellTestRun (field : ℕ) (T : Comparisons V k) (D : CellDescription V k) (v : V) :
    Run Bool :=
  let hit := boxTestRun field T D.1 v
  match D.2 with
  | none => (hit.1, hit.2 + 3 * field)
  | some hole =>
    if hit.1 then
      let out := boxTestRun field T hole v
      (!out.1, hit.2 + out.2 + 5 * field)
    else (false, hit.2 + 5 * field)

private theorem cellTestRun_result (field : ℕ) (T : Comparisons V k)
    (D : CellDescription V k) (v : V) :
    (cellTestRun field T D v).1 = decide (v ∈ T.cellMask D) := by
  rcases D with ⟨D, _ | E⟩
  · simp [cellTestRun, boxTestRun_result, Comparisons.cellMask, Comparisons.boxMask]
  · cases h : T.boxTest D v <;>
      simp [cellTestRun, boxTestRun_result, Comparisons.cellMask, Comparisons.boxMask, h]

def cellMembershipBudget (field k : ℕ) : ℕ :=
    2 * (k * (27 * field + 12 * field * (k + 1)) + field + 8 * field * (k + 1)) + 5 * field

private theorem cellTestRun_work (field : ℕ) (T : Comparisons V k)
    (D : CellDescription V k) (v : V) : (cellTestRun field T D v).2 ≤ cellMembershipBudget field k := by
  rcases D with ⟨D, _ | E⟩
  · have := boxTestRun_work field T D v
    simp only [cellTestRun, cellMembershipBudget]
    omega
  · have := boxTestRun_work field T D v
    have := boxTestRun_work field T E v
    simp only [cellTestRun, cellMembershipBudget]
    split <;> omega

def cellMaskRun (field : ℕ) (T : Comparisons V k) (vs : List V) (hv : vs.Nodup)
    (D : CellDescription V k) : Run (Finset V) :=
  let run := filterRun field (cellTestRun field T D) vs
  (setOfNodup run.1 (by rw [filterRun_result]; exact hv.filter _), run.2 + 3 * field)

@[simp] theorem cellMaskRun_result (field : ℕ) (T : Comparisons V k) (vs : List V)
    (hv : vs.Nodup) (complete : ∀ v, v ∈ vs) (D : CellDescription V k) :
    (cellMaskRun field T vs hv D).1 = T.cellMask D := by
  ext v
  simp [cellMaskRun, cellTestRun_result, complete]

theorem cellMaskRun_work (field : ℕ) (T : Comparisons V k) (vs : List V)
    (hv : vs.Nodup) (D : CellDescription V k) :
    (cellMaskRun field T vs hv D).2 ≤
      vs.length * (cellMembershipBudget field k + 6 * field) + 4 * field := by
  have := filterRun_work field (cellMembershipBudget field k) (cellTestRun field T D) vs
    (fun v _ => cellTestRun_work field T D v)
  simp only [cellMaskRun]
  omega

def sameFinsetRun (field cost : ℕ) (a b : Finset V) : Run Bool :=
  let m := max a.card b.card
  (decide (a = b), 2 * m * (m * (cost + 3 * field) + 5 * field) + 3 * field)

omit [Fintype V] in
@[simp] theorem sameFinsetRun_result (field cost : ℕ) (a b : Finset V) :
    (sameFinsetRun field cost a b).1 = decide (a = b) := by
  rfl

omit [Fintype V] in
theorem sameFinsetRun_work (field cost : ℕ) (a b : Finset V) {cap : ℕ}
    (ha : a.card ≤ cap) (hb : b.card ≤ cap) :
    (sameFinsetRun field cost a b).2 ≤
      2 * cap * (cap * (cost + 3 * field) + 5 * field) + 3 * field := by
  have hm : max a.card b.card ≤ cap := max_le ha hb
  simp only [sameFinsetRun]
  gcongr

omit [Fintype V] in
theorem sameFinsetRun_on_lists (field cost : ℕ) (as bs : List V) (ha : as.Nodup) (hb : bs.Nodup) :
    (sameListSetRun field cost as bs).1 = (sameFinsetRun field cost (setOfNodup as ha) (setOfNodup bs hb)).1 ∧
      (sameListSetRun field cost as bs).2 ≤ (sameFinsetRun field cost (setOfNodup as ha) (setOfNodup bs hb)).2 := by
  constructor
  · rw [sameFinsetRun_result, sameListSetRun_result, setOfNodup, setOfNodup, List.toFinset_eq ha, List.toFinset_eq hb]
  · exact sameListSetRun_work field cost as bs (le_max_left _ _) (le_max_right _ _)

def dedupSetRun {α : Type*} [DecidableEq α] (field : ℕ) (eq : α → α → Run Bool)
    (h : ∀ a b, (eq a b).1 = decide (a = b)) (xs : List α) : Run (Finset α) :=
  let out := dedupRun field eq xs
  let set := setOfNodup out.1 (by
    rw [dedupRun_result field eq id h]
    simpa only [List.map_id] using nodup_map_dedupOn id xs)
  (set, out.2 + 3 * field)

@[simp] theorem dedupSetRun_result {α : Type*} [DecidableEq α] (field : ℕ)
    (eq : α → α → Run Bool) (h : ∀ a b, (eq a b).1 = decide (a = b)) (xs : List α) :
    (dedupSetRun field eq h xs).1 = xs.toFinset := by
  ext a
  simp only [dedupSetRun, mem_setOfNodup, dedupRun_result field eq id h, List.mem_toFinset]
  simpa only [List.map_id] using mem_map_dedupOn id xs a

theorem dedupSetRun_work {α : Type*} [DecidableEq α] (field cap : ℕ)
    (eq : α → α → Run Bool) (h : ∀ a b, (eq a b).1 = decide (a = b)) (xs : List α)
    (hc : ∀ a ∈ xs, ∀ b ∈ xs, (eq a b).2 ≤ cap) :
    (dedupSetRun field eq h xs).2 ≤ (xs.length + 1) ^ 2 * (cap + 6 * field) + 3 * field :=
  Nat.add_le_add_right (dedupRun_work field cap eq id h xs hc) _

open Instance

variable {G : Instance V k}

/-- Produce masks in the supplied graph order, drop empty masks, and deduplicate
    by extensional mask equality. No quadratic comparison of descriptions is
    needed. Multiple descriptions may describe the same cell. -/
def cellsRun (field : ℕ) (input : TableInput G) (T : Comparisons V k) : Run (List (Finset V)) :=
  let desc := cellDescriptionsRun field input.vertices k
  let masks := mapRun field (cellMaskRun field T input.vertices input.vertices_nodup) desc.1
  let nonempty := filterRun field (fun A => (decide A.Nonempty, 4 * field)) masks.1
  let out := dedupRun field (sameFinsetRun field field) nonempty.1
  (out.1, desc.2 + masks.2 + nonempty.2 + out.2)

theorem cellsRun_result (field : ℕ) (input : TableInput G) (T : Comparisons V k) :
    (cellsRun field input T).1.toFinset = T.cells := by
  have hdedup (xs : List (Finset V)) (a : Finset V) : a ∈ dedupOn id xs ↔ a ∈ xs := by
    simpa only [List.map_id] using mem_map_dedupOn id xs a
  ext A
  simp only [cellsRun, dedupRun_result field _ id (sameFinsetRun_result field field), filterRun_result, mapRun_result,
    List.mem_toFinset, List.mem_filter, List.mem_map, cellMaskRun_result field T input.vertices
      input.vertices_nodup input.vertices_complete, decide_eq_true_eq, Comparisons.cells,
    Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, Finset.nonempty_iff_ne_empty, hdedup]
  constructor
  · rintro ⟨⟨D, _, hD⟩, hA⟩
    exact ⟨hA, D, hD⟩
  · rintro ⟨hA, D, hD⟩
    exact ⟨⟨D, cellDescriptionsRun_complete field input.vertices input.vertices_complete D, hD⟩, hA⟩

theorem cellsRun_nodup (field : ℕ) (input : TableInput G) (T : Comparisons V k) :
    (cellsRun field input T).1.Nodup := by
  simp only [cellsRun, dedupRun_result field _ id (sameFinsetRun_result field field)]
  simpa only [List.map_id] using nodup_map_dedupOn id _

/-- Work before the final ordering pass. The three terms counted after
    description generation are mask tests, empty checks and dedup probes. -/
def cellsBudget (field vertices roles : ℕ) : ℕ :=
  let boxes := ((vertices + 2) ^ roles) ^ 2
  let descriptions := boxes * (boxes + 1)
  let mask := vertices * (cellMembershipBudget field roles + 6 * field) + 4 * field
  let equal := 2 * vertices * (vertices * (field + 3 * field) + 5 * field) + 3 * field
  cellDescriptionsBudget field vertices roles +
    (descriptions * (mask + 5 * field) + field) +
    (descriptions * (4 * field + 6 * field) + field) +
    (descriptions + 1) ^ 2 * (equal + 6 * field)

theorem cellsRun_work (field : ℕ) (input : TableInput G) (T : Comparisons V k) :
    (cellsRun field input T).2 ≤ cellsBudget field (Fintype.card V) k := by
  let vs := input.vertices
  let N := Fintype.card V
  let C := ((N + 2) ^ k) ^ 2 * (((N + 2) ^ k) ^ 2 + 1)
  let desc := cellDescriptionsRun field vs k
  let masks := mapRun field (cellMaskRun field T vs input.vertices_nodup) desc.1
  let good := filterRun field (fun A => (decide A.Nonempty, 4 * field)) masks.1
  have hN : vs.length = N := input.length_vertices
  have hC : desc.1.length = C := by simp only [desc, cellDescriptionsRun_length, hN, C]
  have hM : masks.1.length = C := by simp only [masks, mapRun_result, List.length_map, hC]
  have hG : good.1.length ≤ C := by
    rw [← hM]
    simp only [good, filterRun_result]
    exact List.length_filter_le _ _
  have hDesc := cellDescriptionsRun_work field vs k
  rw [hN] at hDesc
  have hMasks := mapRun_work field (N * (cellMembershipBudget field k + 6 * field) + 4 * field)
    (cellMaskRun field T vs input.vertices_nodup) desc.1 (fun d _ => by
      have h := cellMaskRun_work field T vs input.vertices_nodup d
      simpa only [hN] using h)
  have hGood := filterRun_work field (4 * field) (fun A => (decide A.Nonempty, 4 * field))
    masks.1 (fun _ _ => le_rfl)
  have hOut := dedupRun_work field _ (sameFinsetRun field field) id (sameFinsetRun_result field field)
    good.1 (fun a _ b _ => sameFinsetRun_work field field a b (Finset.card_le_univ a) (Finset.card_le_univ b))
  unfold cellsRun cellsBudget
  change desc.2 + masks.2 + good.2 + _ ≤ _
  rw [hC] at hMasks
  rw [hM] at hGood
  have hDedup := hOut.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_right hG 1) 2))
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hDesc hMasks) hGood) hDedup

end DSPP.Sparse.Structural
