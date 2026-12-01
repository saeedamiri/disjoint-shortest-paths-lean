import DSPP.Sparse.SolverStructuralOrder

namespace DSPP.Sparse.Structural

open Instance Logarithmic EncodedTable
open scoped List

private def permRun {α : Type*} [DecidableEq α] (field : ℕ) :
    List α → Run (List (Equiv.Perm α))
  | [] => ([1], 8 * field)
  | a :: as =>
    let tail := permRun field as
    let out := tail.1 ++ as.flatMap fun b => tail.1.map fun σ => Equiv.swap a b * σ
    (out, tail.2 + 32 * field * (as.length + out.length + 1))

private theorem permRun_result {α : Type*} [DecidableEq α] (field : ℕ) (as : List α) :
    (permRun field as).1 = permsOfList as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [permRun, permsOfList, ih]

private theorem permRun_work {α : Type*} [DecidableEq α] (field : ℕ) (as : List α) :
    (permRun field as).2 ≤ 32 * field * ((as.length + 1) * (as.length + as.length.factorial + 1)) := by
  induction as with
  | nil => simp [permRun, Nat.factorial]; omega
  | cons a as ih =>
    let F := (as.length + 1).factorial
    have hF : as.length.factorial ≤ F := by
      unfold F
      rw [Nat.factorial_succ]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hstep : (as.length + 1) * (as.length + as.length.factorial + 1) ≤
        (as.length + 1) * (as.length + 1 + F + 1) := by gcongr <;> omega
    have hw := ih.trans (Nat.mul_le_mul_left _ hstep)
    simp only [permRun, permRun_result, List.length_cons]
    change (permRun field as).2 + 32 * field *
      (as.length + (permsOfList (a :: as)).length + 1) ≤ _
    rw [length_permsOfList, List.length_cons]
    change _ ≤ 32 * field * ((as.length + 1 + 1) * (as.length + 1 + F + 1))
    refine (Nat.add_le_add_right hw _).trans ?_
    change 32 * field * ((as.length + 1) * (as.length + 1 + F + 1)) +
      32 * field * (as.length + F + 1) ≤ _
    calc
      _ ≤ 32 * field * ((as.length + 1) * (as.length + 1 + F + 1)) +
          32 * field * (as.length + 1 + F + 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      _ = _ := by ring

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {G : Instance V k}

/-- Produce both kinds of descriptions in Cartesian batches. The priority
    closures reuse a shared permutation tail. -/
def splitDescriptionsRun (field : ℕ) (input : TableInput G) : Run (List (SplitDescription V k)) :=
  let boxes := boxDescriptionsRun field input.vertices k
  let cells := cellDescriptionsRun field input.vertices k
  let perms := permRun field (List.finRange k)
  let binary := (cells.1.product cells.1).map Sum.inl
  let priority := (boxes.1.product perms.1).map Sum.inr
  (binary ++ priority, boxes.2 + cells.2 + perms.2 + 8 * field * (k + 1) +
    48 * field * (cells.1.length + boxes.1.length + binary.length + priority.length + 2))

theorem splitDescriptionsRun_complete (field : ℕ) (input : TableInput G) (d : SplitDescription V k) :
    d ∈ (splitDescriptionsRun field input).1 := by
  have hc := cellDescriptionsRun_complete (k := k) field input.vertices input.vertices_complete
  have hb := boxDescriptionsRun_complete (k := k) field input.vertices input.vertices_complete
  have hp (σ : Equiv.Perm (Fin k)) : σ ∈ permsOfList (List.finRange k) :=
    mem_permsOfList_of_mem (fun _ _ => List.mem_finRange _)
  rcases d with ⟨a, b⟩ | ⟨d, σ⟩
  · simp [splitDescriptionsRun, hc]
  · simp [splitDescriptionsRun, hb, permRun_result, hp]

theorem splitDescriptionsRun_length (field : ℕ) (input : TableInput G) :
    (splitDescriptionsRun field input).1.length = EncodedTable.splitSlots (Fintype.card V) k := by
  unfold splitDescriptionsRun EncodedTable.splitSlots
  simp [cellDescriptionsRun_length, boxDescriptionsRun_length, input.length_vertices, product_length,
    permRun_result, length_permsOfList, pow_two]

private def codeRun (field : ℕ) (T : Comparisons V k)
    (D : BoxDescription V k) (σ : Equiv.Perm (Fin k)) (v : V) : Run (Code k) :=
  -- The bounded rank scan performs at most `k` iterations, and reads the
  -- selected state once more. Evaluating a permutation or threshold-vector
  -- closure traverses at most `k` links, with padded indices at each link.
  (T.codeTest D σ v, 64 * field * (k + 1) ^ 2)

private def codeAlphabet (k : ℕ) : List (Code k) :=
  none :: (List.finRange k).flatMap fun i => [some (i, false), some (i, true)]

private theorem mem_codeAlphabet (z : Code k) : z ∈ codeAlphabet k := by
  rcases z with _ | ⟨i, b⟩
  · simp [codeAlphabet]
  · cases b <;> simp [codeAlphabet]

private theorem codeAlphabet_length : (codeAlphabet k).length = 2 * k + 1 := by
  simp [codeAlphabet, List.length_flatMap, Nat.mul_comm]

private def fiberFromRun (field : ℕ) (codes : List (V × Code k)) (z : Code k) : Run (Finset V) :=
  let selected := filterRun field (fun r => (decide (r.2 = z), 8 * field)) codes
  let vertices := mapRun field (fun r => (r.1, 2 * field)) selected.1
  let set := dedupSetRun field (fun a b : V => (decide (a = b), field)) (fun _ _ => rfl) vertices.1
  (set.1, selected.2 + vertices.2 + set.2)

private theorem fiberFromRun_result (field : ℕ) (input : TableInput G) (U : Finset V)
    (code : V → Code k) (z : Code k) :
    (fiberFromRun field ((input.vertices.filter fun v => decide (v ∈ U)).map fun v => (v, code v)) z).1 =
      fiber U code z := by
  ext v
  simp [fiberFromRun, fiber, input.vertices_complete, and_comm]

private def fibersRun (field : ℕ) (input : TableInput G) (T : Comparisons V k) (U : Finset V)
    (D : BoxDescription V k) (σ : Equiv.Perm (Fin k)) : Run (List (Finset V)) :=
  let inside := filterRun field (fun v => memFinsetRun field field v U) input.vertices
  let codes := mapRun field (fun v => let code := codeRun field T D σ v; ((v, code.1), code.2 + 4 * field)) inside.1
  let masks := mapRun field (fiberFromRun field codes.1) (codeAlphabet k)
  let good := filterRun field (fun A => (decide A.Nonempty, 4 * field)) masks.1
  let out := dedupRun field (sameFinsetRun field field) good.1
  (out.1, inside.2 + codes.2 + masks.2 + good.2 + out.2 + 16 * field * (k + 1))

private theorem dedupId_mem {α : Type*} [DecidableEq α] (ls : List α) (a : α) :
    a ∈ dedupOn id ls ↔ a ∈ ls := by simpa only [List.map_id] using mem_map_dedupOn id ls a

private theorem fibersRun_result (field : ℕ) (input : TableInput G) (T : Comparisons V k) (U : Finset V)
    (D : BoxDescription V k) (σ : Equiv.Perm (Fin k)) :
    (fibersRun field input T U D σ).1.toFinset = fibers U (T.codeTest D σ) := by
  ext A
  simp only [fibersRun, dedupRun_result field _ id (sameFinsetRun_result field field),
    filterRun_result, mapRun_result, codeRun, memFinsetRun_result,
    fiberFromRun_result, List.mem_toFinset, dedupId_mem, List.mem_filter, List.mem_map, decide_eq_true_eq,
    mem_fibers]
  exact ⟨fun ⟨⟨z, _, h⟩, hn⟩ => ⟨hn, z, h⟩,
    fun ⟨hn, z, h⟩ => ⟨⟨z, mem_codeAlphabet z, h⟩, hn⟩⟩

def splitFamilyRun (field : ℕ) (input : TableInput G) (T : Comparisons V k) (U : Finset V) :
    SplitDescription V k → Run (List (Finset V))
  | .inl (a, b) =>
    let x := cellMaskRun field T input.vertices input.vertices_nodup a
    let y := cellMaskRun field T input.vertices input.vertices_nodup b
    let out := dedupRun field (sameFinsetRun field field) [x.1, y.1]
    (out.1, x.2 + y.2 + out.2 + 8 * field)
  | .inr (D, σ) => fibersRun field input T U D σ

theorem splitFamilyRun_result (field : ℕ) (input : TableInput G) (T : Comparisons V k)
    (U : Finset V) (d : SplitDescription V k) :
    (splitFamilyRun field input T U d).1.toFinset = T.splitFamily U d := by
  rcases d with ⟨a, b⟩ | ⟨D, σ⟩
  · ext A
    simp [splitFamilyRun, Comparisons.splitFamily, cellMaskRun_result field T input.vertices
      input.vertices_nodup input.vertices_complete,
      dedupRun_result field _ id (sameFinsetRun_result field field), dedupId_mem]
  · exact fibersRun_result field input T U D σ

private def childFamilyEqRun (field : ℕ) (a b : List (Finset V)) : Run Bool :=
  let compare (x y : Finset V) := sameFinsetRun field field x y
  let subset (xs ys : List (Finset V)) := allRun field
    (fun x => anyRun field (compare x) ys) xs
  let ab := subset a b
  if ab.1 then let ba := subset b a; (ba.1, ab.2 + ba.2 + field)
  else (false, ab.2 + field)

private theorem containsMaskRun_result (field : ℕ) (x : Finset V) (ys : List (Finset V)) :
    (anyRun field (sameFinsetRun field field x) ys).1 = decide (x ∈ ys) := by
  simpa only [anyRun_result, sameFinsetRun_result, memRun] using memRun_result field field x ys

private theorem childFamilyEqRun_result (field : ℕ) (a b : List (Finset V)) :
    (childFamilyEqRun field a b).1 = decide (a.toFinset = b.toFinset) := by
  have hr : (childFamilyEqRun field a b).1 =
      (a.all (fun A => decide (A ∈ b)) && b.all (fun B => decide (B ∈ a))) := by
    unfold childFamilyEqRun
    dsimp only
    cases h : (allRun field (fun x => anyRun field (sameFinsetRun field field x) b) a).1 <;>
      simp_all only [allRun_result, containsMaskRun_result, Bool.false_eq_true, Bool.false_and,
        Bool.true_and, ↓reduceIte]
  apply Bool.eq_iff_iff.mpr
  simp only [hr, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    ext A
    simp only [List.mem_toFinset]
    exact ⟨h.1 A, h.2 A⟩
  · intro h
    exact ⟨fun A ha => List.mem_toFinset.mp (h ▸ List.mem_toFinset.mpr ha),
      fun B hb => List.mem_toFinset.mp (h.symm ▸ List.mem_toFinset.mpr hb)⟩

def splitCandidatesRun (field : ℕ) (input : TableInput G) (T : Comparisons V k) (U : Finset V) :
    Run (List (List (Finset V))) :=
  let desc := splitDescriptionsRun field input
  let built := mapRun field (splitFamilyRun field input T U) desc.1
  let out := dedupRun field (childFamilyEqRun field) built.1
  (out.1, desc.2 + built.2 + out.2)

theorem splitCandidatesRun_result (field : ℕ) (input : TableInput G) (T : Comparisons V k) (U : Finset V) :
    ((splitCandidatesRun field input T U).1.map List.toFinset).toFinset = T.splitCandidates U := by
  ext children
  simp only [splitCandidatesRun, dedupRun_result field _ List.toFinset (childFamilyEqRun_result field),
    List.mem_toFinset]
  rw [mem_map_dedupOn]
  simp only [mapRun_result, List.map_map, List.mem_map, Function.comp_apply,
    splitFamilyRun_result, Comparisons.splitCandidates, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨d, _, h⟩ => ⟨d, h⟩, fun ⟨d, h⟩ => ⟨d, splitDescriptionsRun_complete field input d, h⟩⟩

private theorem splitCandidatesRun_childNodup (field : ℕ) (input : TableInput G)
    (T : Comparisons V k) (U : Finset V) (children : List (Finset V))
    (h : children ∈ (splitCandidatesRun field input T U).1) : children.Nodup := by
  simp only [splitCandidatesRun, dedupRun_result field _ List.toFinset (childFamilyEqRun_result field)] at h
  have h := (dedupOn_sublist List.toFinset _).subset h
  simp only [mapRun_result, List.mem_map] at h
  obtain ⟨d, _, rfl⟩ := h
  rcases d with ⟨a, b⟩ | ⟨d, σ⟩ <;>
    simp only [splitFamilyRun, fibersRun, dedupRun_result field _ id (sameFinsetRun_result field field)] <;>
    simpa only [List.map_id] using nodup_map_dedupOn id _

private theorem splitCandidatesRun_nodup (field : ℕ) (input : TableInput G)
    (T : Comparisons V k) (U : Finset V) : ((splitCandidatesRun field input T U).1.map List.toFinset).Nodup := by
  simp only [splitCandidatesRun, dedupRun_result field _ List.toFinset (childFamilyEqRun_result field)]
  exact nodup_map_dedupOn List.toFinset _

private def subsetRun (field : ℕ) (input : TableInput G) (a b : Finset V) : Run Bool :=
  allRun field (fun v =>
    let l := memFinsetRun field field v a
    let r := memFinsetRun field field v b
    (!l.1 || r.1, l.2 + r.2 + 5 * field)) input.vertices

private theorem subsetRun_result (field : ℕ) (input : TableInput G) (a b : Finset V) :
    (subsetRun field input a b).1 = decide (a ⊆ b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [subsetRun, allRun_result, memFinsetRun_result, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', input.vertices_complete, true_implies, decide_eq_true_eq, decide_eq_false_iff_not]
  exact ⟨fun h a ha => (h a).resolve_left (not_not.mpr ha), fun h a => Classical.or_iff_not_imp_left.mpr (by simpa using @h a)⟩

private def disjointRun (field : ℕ) (input : TableInput G) (a b : Finset V) : Run Bool :=
  allRun field (fun v =>
    let l := memFinsetRun field field v a
    let r := memFinsetRun field field v b
    (!(l.1 && r.1), l.2 + r.2 + 5 * field)) input.vertices

private theorem disjointRun_result (field : ℕ) (input : TableInput G) (a b : Finset V) :
    (disjointRun field input a b).1 = decide (Disjoint a b) := by
  apply Bool.eq_iff_iff.mpr
  simp [disjointRun, List.all_eq_true, Finset.disjoint_left, input.vertices_complete, not_and]
  exact ⟨fun h _ ha => (h _).resolve_left (not_not.mpr ha),
    fun h a => Classical.or_iff_not_imp_left.mpr (fun hn => @h a (not_not.mp hn))⟩

private def properRun (field : ℕ) (input : TableInput G) (U A : Finset V) : Run Bool :=
  let sub := subsetRun field input A U
  let eq := sameFinsetRun field field A U
  (decide A.Nonempty && sub.1 && !eq.1, sub.2 + eq.2 + 8 * field)

private theorem properRun_result (field : ℕ) (input : TableInput G) (U A : Finset V) :
    (properRun field input U A).1 = decide (A.Nonempty ∧ A ⊂ U) := by
  apply Bool.eq_iff_iff.mpr
  simp [properRun, subsetRun_result, Finset.ssubset_iff_subset_ne, and_assoc]

private def twoChildrenRun (field : ℕ) (input : TableInput G) (a b : Finset V) : Run Bool :=
  let eq := sameFinsetRun field field a b
  if eq.1 then (true, eq.2 + field)
  else
    let dis := disjointRun field input a b
    (dis.1, eq.2 + dis.2 + field)

private theorem twoChildrenRun_result (field : ℕ) (input : TableInput G) (a b : Finset V) :
    (twoChildrenRun field input a b).1 = decide (a = b ∨ Disjoint a b) := by
  by_cases h : a = b <;> simp [twoChildrenRun, h, disjointRun_result]

private def coveredRun (field : ℕ) (children : List (Finset V)) (v : V) : Run Bool :=
  anyRun field (fun A => memFinsetRun field field v A) children

private theorem coveredRun_result (field : ℕ) (children : List (Finset V)) (v : V) :
    (coveredRun field children v).1 = decide (v ∈ children.toFinset.biUnion id) := by
  apply Bool.eq_iff_iff.mpr
  simp [coveredRun, List.any_eq_true, Finset.mem_biUnion]

/-- Run the subset, pairwise disjointness and coverage tests as scans. The
    subset test already proves the reverse inclusion for the cover. -/
def partitionRun (field : ℕ) (input : TableInput G) (U : Finset V) (children : List (Finset V)) : Run Bool :=
  let proper := allRun field (properRun field input U) children
  let dis := allRun field (fun A => allRun field (twoChildrenRun field input A) children) children
  let cover := allRun field (fun v =>
    let l := memFinsetRun field field v U
    let r := coveredRun field children v
    (!l.1 || r.1, l.2 + r.2 + 5 * field)) input.vertices
  (decide U.Nonempty && proper.1 && dis.1 && cover.1, proper.2 + dis.2 + cover.2 + 12 * field)

theorem partitionRun_result (field : ℕ) (input : TableInput G) (U : Finset V) (children : List (Finset V)) :
    (partitionRun field input U children).1 = partitionTest U children.toFinset := by
  apply Bool.eq_iff_iff.mpr
  rw [partitionTest_correct]
  simp only [partitionRun, allRun_result, properRun_result, twoChildrenRun_result,
    coveredRun_result, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, memFinsetRun_result,
    Bool.or_eq_true, Bool.not_eq_true', input.vertices_complete, true_implies, decide_eq_false_iff_not]
  constructor
  · intro ⟨⟨⟨hU, hc⟩, hd⟩, hcover⟩
    refine ⟨hU, fun A hA => (hc A (List.mem_toFinset.mp hA)).1,
      fun A hA => (hc A (List.mem_toFinset.mp hA)).2, ?_, ?_⟩
    · intro A hA B hB hn
      exact (hd A (List.mem_toFinset.mp hA) B (List.mem_toFinset.mp hB)).resolve_left hn
    · apply Finset.Subset.antisymm _ (fun v hv => (hcover v).resolve_left (not_not.mpr hv))
      intro v hv
      obtain ⟨A, hA, hvA⟩ := Finset.mem_biUnion.mp hv
      exact (hc A (List.mem_toFinset.mp hA)).2.le hvA
  · intro h
    refine ⟨⟨⟨h.parent_nonempty, fun A hA => ⟨h.child_nonempty A (List.mem_toFinset.mpr hA),
      h.child_proper A (List.mem_toFinset.mpr hA)⟩⟩, ?_⟩, ?_⟩
    swap
    · intro v
      by_cases hv : v ∈ U
      · exact Or.inr (h.cover.symm ▸ hv)
      · exact Or.inl hv
    intro A hA B hB
    by_cases hab : A = B
    · exact Or.inl hab
    · exact Or.inr (h.disjoint (List.mem_toFinset.mpr hA) (List.mem_toFinset.mpr hB) hab)

private def regularCellsRun (field : ℕ) (input : TableInput G) (T : Comparisons V k) :
    Run (List (Finset V)) :=
  let desc := boxDescriptionsRun field input.vertices k
  let masks := mapRun field (fun B => cellMaskRun field T input.vertices input.vertices_nodup (B, none)) desc.1
  let good := filterRun field (fun A => (decide A.Nonempty, 4 * field)) masks.1
  let out := dedupRun field (sameFinsetRun field field) good.1
  (out.1, desc.2 + masks.2 + good.2 + out.2)

private theorem regularCellsRun_result (field : ℕ) (input : TableInput G) (T : Comparisons V k) :
    (regularCellsRun field input T).1.toFinset = T.regularCells := by
  ext A
  simp only [regularCellsRun, dedupRun_result field _ id (sameFinsetRun_result field field),
    filterRun_result, mapRun_result, List.mem_toFinset, dedupId_mem, List.mem_filter, List.mem_map,
    cellMaskRun_result field T input.vertices
      input.vertices_nodup input.vertices_complete, decide_eq_true_eq, Comparisons.regularCells,
    Comparisons.cellMask, Option.elim_none, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨⟨d, _, hd⟩, hA⟩
    exact ⟨hA, d, hd⟩
  · rintro ⟨hA, d, hd⟩
    exact ⟨⟨d, boxDescriptionsRun_complete field input.vertices input.vertices_complete d, hd⟩, hA⟩

private def legalSplitRun (field : ℕ) (input : TableInput G) (regular : List (Finset V)) (U : Finset V)
    (children : List (Finset V)) : Run Bool :=
  let part := partitionRun field input U children
  if !part.1 then (false, part.2 + field)
  else if children.length ≤ 2 then (true, part.2 + 8 * field * (children.length + 1))
  else
    let good := allRun field (fun A => anyRun field (sameFinsetRun field field A) regular) children
    (good.1, part.2 + good.2 + 8 * field * (children.length + 1))

private theorem legalSplitRun_result (field : ℕ) (input : TableInput G) (regular : List (Finset V))
    (U : Finset V) (children : List (Finset V)) (hs : children.Nodup) :
    (legalSplitRun field input regular U children).1 =
      (partitionTest U children.toFinset && decide (children.toFinset.card ≤ 2 ∨
        ∀ A ∈ children.toFinset, A ∈ regular.toFinset)) := by
  have hAll : (allRun field (fun A => anyRun field (sameFinsetRun field field A) regular)
      children).1 = decide (∀ A ∈ children, A ∈ regular) := by
    apply Bool.eq_iff_iff.mpr
    simp [containsMaskRun_result, List.all_eq_true]
  cases hp : partitionTest U children.toFinset <;> by_cases hc : children.length ≤ 2 <;>
    simp only [legalSplitRun, partitionRun_result, hp, hc, hAll, List.toFinset_card_of_nodup hs,
      List.mem_toFinset, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false,
      ↓reduceIte, Bool.false_and, Bool.true_and, false_or, true_or, decide_true]

def inputSplitsRun (field : ℕ) (input : TableInput G) (T : Comparisons V k) (U : Finset V) :
    Run (List (List (Finset V))) :=
  let splits := splitCandidatesRun field input T U
  let regular := regularCellsRun field input T
  let filtered := filterRun field (legalSplitRun field input regular.1 U) splits.1
  (filtered.1, splits.2 + regular.2 + filtered.2)

theorem inputSplitsRun_result (field : ℕ) (input : TableInput G) (T : Comparisons V k) (U : Finset V) :
    ((inputSplitsRun field input T U).1.map List.toFinset).toFinset = T.inputSplits U := by
  let splits := splitCandidatesRun field input T U
  let regular := regularCellsRun field input T
  have hn (children) (h : children ∈ splits.1) : children.Nodup := by
    exact splitCandidatesRun_childNodup field input T U children h
  ext children
  change children ∈ ((filterRun field (legalSplitRun field input regular.1 U) splits.1).1.map List.toFinset).toFinset ↔ _
  simp only [List.mem_toFinset, filterRun_result, List.mem_map, List.mem_filter, Comparisons.inputSplits, Finset.mem_filter]
  rw [← splitCandidatesRun_result field input T U]
  change _ ↔ children ∈ (splits.1.map List.toFinset).toFinset ∧ _
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨cs, ⟨hm, hg⟩, rfl⟩
    rw [legalSplitRun_result field input regular.1 U cs (hn cs hm), regularCellsRun_result] at hg
    exact ⟨⟨cs, hm, rfl⟩, hg⟩
  · rintro ⟨⟨cs, hm, rfl⟩, hg⟩
    refine ⟨cs, ⟨hm, ?_⟩, rfl⟩
    rw [legalSplitRun_result field input regular.1 U cs (hn cs hm), regularCellsRun_result]
    exact hg

private theorem inputSplitsRun_sublist (field : ℕ) (input : TableInput G)
    (T : Comparisons V k) (U : Finset V) :
    (inputSplitsRun field input T U).1 <+ (splitCandidatesRun field input T U).1 := by
  simp only [inputSplitsRun, filterRun_result]
  exact List.filter_sublist

open Lean in
local macro "nativeSplitKey" : term => pure (mkIdent (mkPrivateNameCore `DSPP.Sparse.TableOrder `DSPP.Sparse.splitKey))

open Lean in
local macro "nativeSplitKeyInjective" : term =>
  pure (mkIdent (mkPrivateNameCore `DSPP.Sparse.TableOrder `DSPP.Sparse.splitKey_injective))

private def splitKeyRun (field : ℕ) (input : TableInput G) (cs : List (Finset V)) :
    Run (List (List Bool)) :=
  let ordered := sortRun field (maskCmpRun field input) cs
  let masks := mapRun field (maskKeyRun field input) ordered.1
  (masks.1, ordered.2 + masks.2 + 3 * field)

private theorem splitKeyRun_result (field : ℕ) (input : TableInput G) (cs : List (Finset V))
    (h : cs.Nodup) : (splitKeyRun field input cs).1 = nativeSplitKey input cs.toFinset := by
  simp only [splitKeyRun, sortSetRun_result field _ (cellOrder input) (maskCmpRun_result field input) cs h,
    mapRun_result, maskKeyRun_result]
  rfl

private def splitCmpRun (field : ℕ) (input : TableInput G) (a b : List (Finset V)) : Run Bool :=
  let lhs := splitKeyRun field input a
  let rhs := splitKeyRun field input b
  -- The spine of a nested key includes each vertex bit and a field for
  -- each child, so comparing or stepping over a child is also charged.
  (decide (lhs.1 ≤ rhs.1), lhs.2 + rhs.2 +
    32 * field * ((input.vertices.length + 1) * (a.length + b.length + 1)))

private def splitRelation (input : TableInput G) (a b : Finset (Finset V)) : Prop :=
  nativeSplitKey input a ≤ nativeSplitKey input b

private instance (input : TableInput G) : DecidableRel (splitRelation input) :=
  fun a b => inferInstanceAs (Decidable (nativeSplitKey input a ≤ nativeSplitKey input b))

private instance (input : TableInput G) : IsTrans (Finset (Finset V)) (splitRelation input) :=
  ⟨fun _ _ _ a b => le_trans a b⟩

private instance (input : TableInput G) : Std.Antisymm (splitRelation input) :=
  ⟨fun _ _ h₁ h₂ => nativeSplitKeyInjective input (le_antisymm h₁ h₂)⟩

private instance (input : TableInput G) : Std.Total (splitRelation input) :=
  ⟨fun _ _ => le_total _ _⟩

def orderedSplitsRun (field : ℕ) (input : TableInput G) (T : Comparisons V k) (U : Finset V) :
    Run (List (Finset (Finset V))) :=
  let splits := inputSplitsRun field input T U
  let sorted := sortRun field (splitCmpRun field input) splits.1
  let sets := mapRun field
    (dedupSetRun field (sameFinsetRun field field) (sameFinsetRun_result field field)) sorted.1
  (sets.1, splits.2 + sorted.2 + sets.2)

theorem orderedSplitsRun_result (field : ℕ) (input : TableInput G) (T : Comparisons V k) (U : Finset V) :
    (orderedSplitsRun field input T U).1 = orderedSplits input T U := by
  let splits := inputSplitsRun field input T U
  let r (a b : List (Finset V)) : Prop := (splitKeyRun field input a).1 ≤ (splitKeyRun field input b).1
  letI : DecidableRel r := fun a b =>
    inferInstanceAs (Decidable ((splitKeyRun field input a).1 ≤ (splitKeyRun field input b).1))
  have hN (cs) (hc : cs ∈ splits.1) : cs.Nodup :=
    splitCandidatesRun_childNodup field input T U cs ((inputSplitsRun_sublist field input T U).subset hc)
  have hNd : (splits.1.map List.toFinset).Nodup :=
    ((inputSplitsRun_sublist field input T U).map List.toFinset).nodup
      (splitCandidatesRun_nodup field input T U)
  unfold orderedSplitsRun
  dsimp only
  rw [mapRun_result]
  simp only [dedupSetRun_result]
  change ((sortRun field (splitCmpRun field input) splits.1).1.map List.toFinset) = _
  rw [sortRun_result field _ r (fun _ _ => rfl)]
  rw [List.map_insertionSort r (splitRelation input) List.toFinset splits.1 (fun a ha b hb => by
    unfold r splitRelation
    rw [splitKeyRun_result field input a (hN a ha), splitKeyRun_result field input b (hN b hb)])]
  rw [insertionSort_toFinset _ _ hNd]
  change ((inputSplitsRun field input T U).1.map List.toFinset).toFinset.sort (splitRelation input) = _
  rw [inputSplitsRun_result]
  rfl

def maskEqualityBudget (field vertices : ℕ) : ℕ :=
  2 * vertices * (vertices * (field + 3 * field) + 5 * field) + 3 * field

private theorem maskEquality_work (field : ℕ) (a b : Finset V) :
    (sameFinsetRun field field a b).2 ≤ maskEqualityBudget field (Fintype.card V) :=
  sameFinsetRun_work field field a b (Finset.card_le_univ a) (Finset.card_le_univ b)

def vertexMemBudget (field vertices : ℕ) : ℕ := vertices * (field + 3 * field) + 2 * field

private theorem vertexMem_work (field : ℕ) (v : V) (A : Finset V) :
    (memFinsetRun field field v A).2 ≤ vertexMemBudget field (Fintype.card V) :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (Finset.card_le_univ A)) _

def maskBudget (field vertices roles : ℕ) : ℕ :=
  vertices * (cellMembershipBudget field roles + 6 * field) + 4 * field

private theorem mask_work (field : ℕ) (input : TableInput G) (T : Comparisons V k)
    (D : CellDescription V k) :
    (cellMaskRun field T input.vertices input.vertices_nodup D).2 ≤ maskBudget field (Fintype.card V) k := by
  simpa only [maskBudget, input.length_vertices] using cellMaskRun_work field T input.vertices input.vertices_nodup D

def splitDescriptionsBudget (field vertices roles : ℕ) : ℕ :=
  let boxes := ((vertices + 2) ^ roles) ^ 2
  let cells := rowSlots vertices roles 0
  256 * field * ((roles + 1) * (vertices + 3) * boxes) + cellDescriptionsBudget field vertices roles +
    32 * field * ((roles + 1) * (roles + roles.factorial + 1)) + 8 * field * (roles + 1) +
    48 * field * (cells + boxes + cells * cells + boxes * roles.factorial + 2)

theorem splitDescriptionsRun_work (field : ℕ) (input : TableInput G) :
    (splitDescriptionsRun field input).2 ≤ splitDescriptionsBudget field (Fintype.card V) k := by
  have hb := boxDescriptionsRun_work field input.vertices k
  have hc := cellDescriptionsRun_work field input.vertices k
  have hp := permRun_work field (List.finRange k)
  simp only [input.length_vertices] at hb hc
  simp only [List.length_finRange] at hp
  unfold splitDescriptionsRun splitDescriptionsBudget
  simp only [boxDescriptionsRun_length, cellDescriptionsRun_length, permRun_result, length_permsOfList,
    List.length_map, product_length, List.length_finRange, input.length_vertices, rowSlots, pow_zero, Nat.mul_one]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hb hc) hp) _) _

def fiberBudget (field N : ℕ) : ℕ :=
  (N * (8 * field + 6 * field) + field) + (N * (2 * field + 5 * field) + field) +
    ((N + 1) ^ 2 * (field + 6 * field) + 3 * field)

private theorem fiberFromRun_work (field : ℕ) (codes : List (V × Code k)) (z : Code k)
    {N : ℕ} (h : codes.length ≤ N) : (fiberFromRun field codes z).2 ≤ fiberBudget field N := by
  let good := filterRun field (fun r : V × Code k => (decide (r.2 = z), 8 * field)) codes
  let vs := mapRun field (fun r : V × Code k => (r.1, 2 * field)) good.1
  have hg : good.1.length ≤ N := by
    simp only [good, filterRun_result]
    exact (List.length_filter_le _ _).trans h
  have hv : vs.1.length ≤ N := by simpa only [vs, mapRun_result, List.length_map] using hg
  have h₁ := (filterRun_work field (8 * field) (fun r : V × Code k => (decide (r.2 = z), 8 * field))
    codes (fun _ _ => le_rfl)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _)
  have h₂ := (mapRun_work field (2 * field) (fun r : V × Code k => (r.1, 2 * field)) good.1
    (fun _ _ => le_rfl)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hg) _)
  have h₃ := (dedupSetRun_work field field (fun a b : V => (decide (a = b), field))
    (fun _ _ => rfl) vs.1 (fun _ _ _ _ => le_rfl)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_right hv 1) 2)) _)
  exact Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃

def fibersBudget (field N k : ℕ) : ℕ :=
  let c := 2 * k + 1
  (N * (vertexMemBudget field N + 6 * field) + field) +
    (N * (64 * field * (k + 1) ^ 2 + 4 * field + 5 * field) + field) +
    (c * (fiberBudget field N + 5 * field) + field) +
    (c * (4 * field + 6 * field) + field) +
    (c + 1) ^ 2 * (maskEqualityBudget field N + 6 * field) + 16 * field * (k + 1)

private theorem fibersRun_work (field : ℕ) (input : TableInput G) (T : Comparisons V k)
    (U : Finset V) (D : BoxDescription V k) (σ : Equiv.Perm (Fin k)) :
    (fibersRun field input T U D σ).2 ≤ fibersBudget field (Fintype.card V) k := by
  let inside := filterRun field (fun v => memFinsetRun field field v U) input.vertices
  let codes := mapRun field (fun v => let code := codeRun field T D σ v; ((v, code.1), code.2 + 4 * field)) inside.1
  let masks := mapRun field (fiberFromRun field codes.1) (codeAlphabet k)
  let good := filterRun field (fun A => (decide A.Nonempty, 4 * field)) masks.1
  have hInside : inside.1.length ≤ Fintype.card V := by
    rw [← input.length_vertices]
    simp only [inside, filterRun_result]
    exact List.length_filter_le _ _
  have hCodes : codes.1.length ≤ Fintype.card V := by
    simpa only [codes, mapRun_result, List.length_map] using hInside
  have hMasks : masks.1.length = 2 * k + 1 := by
    simp only [masks, mapRun_result, List.length_map, codeAlphabet_length]
  have hGood : good.1.length ≤ 2 * k + 1 := by
    rw [← hMasks]
    simp only [good, filterRun_result]
    exact List.length_filter_le _ _
  have h₁ := filterRun_work field _ (fun v => memFinsetRun field field v U) input.vertices
    (fun v _ => vertexMem_work field v U)
  rw [input.length_vertices] at h₁
  have h₂ := (mapRun_work field (64 * field * (k + 1) ^ 2 + 4 * field)
    (fun v => let code := codeRun field T D σ v; ((v, code.1), code.2 + 4 * field)) inside.1
    (fun _ _ => le_rfl)).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hInside) _)
  have h₃ := mapRun_work field _ (fiberFromRun field codes.1) (codeAlphabet k)
    (fun z _ => fiberFromRun_work field codes.1 z hCodes)
  rw [codeAlphabet_length] at h₃
  have h₄ := filterRun_work field (4 * field) (fun A => (decide A.Nonempty, 4 * field)) masks.1 (fun _ _ => le_rfl)
  rw [hMasks] at h₄
  have h₅ := (dedupRun_work field _ (sameFinsetRun field field) id (sameFinsetRun_result field field)
    good.1 (fun a _ b _ => maskEquality_work field a b)).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_right hGood 1) 2))
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃) h₄) h₅) _

def splitChildBound (k : ℕ) : ℕ := 2 * k + 2

private theorem splitFamilyRun_length (field : ℕ) (input : TableInput G) (T : Comparisons V k)
    (U : Finset V) (d : SplitDescription V k) :
    (splitFamilyRun field input T U d).1.length ≤ splitChildBound k := by
  have h (xs : List (Finset V)) : (dedupRun field (sameFinsetRun field field) xs).1.length ≤ xs.length := by
    rw [dedupRun_result field _ id (sameFinsetRun_result field field)]
    exact (dedupOn_sublist id xs).length_le
  rcases d with ⟨a, b⟩ | ⟨D, σ⟩
  · simp only [splitFamilyRun, splitChildBound]
    refine (h _).trans ?_
    simp
  · simp only [splitFamilyRun, fibersRun, splitChildBound]
    refine (h _).trans ?_
    simp only [filterRun_result, mapRun_result]
    exact (List.length_filter_le _ _).trans (by simp only [List.length_map, codeAlphabet_length]; omega)

def splitFamilyBudget (field N k : ℕ) : ℕ :=
  (maskBudget field N k + maskBudget field N k +
    9 * (maskEqualityBudget field N + 6 * field) + 8 * field) + fibersBudget field N k

private theorem splitFamilyRun_work (field : ℕ) (input : TableInput G) (T : Comparisons V k)
    (U : Finset V) (d : SplitDescription V k) :
    (splitFamilyRun field input T U d).2 ≤ splitFamilyBudget field (Fintype.card V) k := by
  rcases d with ⟨a, b⟩ | ⟨D, σ⟩
  · let x := cellMaskRun field T input.vertices input.vertices_nodup a
    let y := cellMaskRun field T input.vertices input.vertices_nodup b
    have h := dedupRun_work field _ (sameFinsetRun field field) id (sameFinsetRun_result field field)
      [x.1, y.1] (fun a _ b _ => maskEquality_work field a b)
    change (dedupRun field (sameFinsetRun field field) [x.1, y.1]).2 ≤
      9 * (maskEqualityBudget field (Fintype.card V) + 6 * field) at h
    exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (mask_work field input T a)
      (mask_work field input T b)) h) _).trans (Nat.le_add_right _ _)
  · exact (fibersRun_work field input T U D σ).trans (Nat.le_add_left _ _)

def childFamilyEqualityBudget (field vertices children : ℕ) : ℕ :=
  2 * (children * (children * (maskEqualityBudget field vertices + 3 * field) + 5 * field) + field) + field

private theorem childFamilyEqRun_work (field : ℕ) (a b : List (Finset V)) {c : ℕ}
    (ha : a.length ≤ c) (hb : b.length ≤ c) :
    (childFamilyEqRun field a b).2 ≤ childFamilyEqualityBudget field (Fintype.card V) c := by
  let e := maskEqualityBudget field (Fintype.card V)
  let scan (xs ys : List (Finset V)) := allRun field
    (fun x => anyRun field (sameFinsetRun field field x) ys) xs
  have hs (xs ys : List (Finset V)) (hx : xs.length ≤ c) (hy : ys.length ≤ c) :
      (scan xs ys).2 ≤ c * (c * (e + 3 * field) + 5 * field) + field := by
    refine (allRun_work field (c * (e + 3 * field) + 2 * field) _ xs ?_).trans ?_
    · intro a _
      exact (anyRun_work field e (sameFinsetRun field field a) ys (fun b _ => maskEquality_work field a b)).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hy) _)
    · rw [show c * (e + 3 * field) + 2 * field + 3 * field = c * (e + 3 * field) + 5 * field by omega]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hx) field
  have h₁ := hs a b ha hb
  have h₂ := hs b a hb ha
  unfold childFamilyEqRun childFamilyEqualityBudget
  dsimp only
  change (if (scan a b).1 then ((scan b a).1, (scan a b).2 + (scan b a).2 + field)
    else (false, (scan a b).2 + field)).2 ≤ _
  change _ ≤ 2 * (c * (c * (e + 3 * field) + 5 * field) + field) + field
  split <;> omega

def splitCandidatesBudget (field N k : ℕ) : ℕ :=
  let s := EncodedTable.splitSlots N k
  splitDescriptionsBudget field N k + (s * (splitFamilyBudget field N k + 5 * field) + field) +
    (s + 1) ^ 2 * (childFamilyEqualityBudget field N (splitChildBound k) + 6 * field)

private theorem splitCandidatesRun_work (field : ℕ) (input : TableInput G)
    (T : Comparisons V k) (U : Finset V) :
    (splitCandidatesRun field input T U).2 ≤ splitCandidatesBudget field (Fintype.card V) k := by
  let d := splitDescriptionsRun field input
  let built := mapRun field (splitFamilyRun field input T U) d.1
  have hLength : built.1.length = EncodedTable.splitSlots (Fintype.card V) k := by
    simp only [built, mapRun_result, List.length_map, d, splitDescriptionsRun_length]
  have hShape (xs) (h : xs ∈ built.1) : xs.length ≤ splitChildBound k := by
    simp only [built, mapRun_result, List.mem_map] at h
    obtain ⟨desc, _, rfl⟩ := h
    exact splitFamilyRun_length field input T U desc
  have hDesc := splitDescriptionsRun_work field input
  have hBuilt := mapRun_work field _ (splitFamilyRun field input T U) d.1
    (fun a _ => splitFamilyRun_work field input T U a)
  rw [show d.1.length = EncodedTable.splitSlots (Fintype.card V) k from splitDescriptionsRun_length field input] at hBuilt
  have hOut := dedupRun_work field _ (childFamilyEqRun field) List.toFinset (childFamilyEqRun_result field)
    built.1 (fun a ha b hb => childFamilyEqRun_work field a b (hShape a ha) (hShape b hb))
  rw [hLength] at hOut
  exact Nat.add_le_add (Nat.add_le_add hDesc hBuilt) hOut

private theorem splitCandidatesRun_childLength (field : ℕ) (input : TableInput G)
    (T : Comparisons V k) (U : Finset V) (x : List (Finset V))
    (h : x ∈ (splitCandidatesRun field input T U).1) : x.length ≤ splitChildBound k := by
  simp only [splitCandidatesRun, dedupRun_result field _ List.toFinset (childFamilyEqRun_result field)] at h
  have h := (dedupOn_sublist List.toFinset _).subset h
  simp only [mapRun_result, List.mem_map] at h
  obtain ⟨d, _, rfl⟩ := h
  exact splitFamilyRun_length field input T U d

private theorem splitCandidatesRun_length (field : ℕ) (input : TableInput G)
    (T : Comparisons V k) (U : Finset V) :
    (splitCandidatesRun field input T U).1.length ≤ EncodedTable.splitSlots (Fintype.card V) k := by
  simp only [splitCandidatesRun, dedupRun_result field _ List.toFinset (childFamilyEqRun_result field)]
  refine (dedupOn_sublist List.toFinset _).length_le.trans ?_
  simp only [mapRun_result, List.length_map, splitDescriptionsRun_length]
  exact le_rfl

def regularCellsBudget (field N k : ℕ) : ℕ :=
  let c := ((N + 2) ^ k) ^ 2
  256 * field * ((k + 1) * (N + 3) * c) +
    (c * (maskBudget field N k + 5 * field) + field) +
    (c * (4 * field + 6 * field) + field) +
    (c + 1) ^ 2 * (maskEqualityBudget field N + 6 * field)

private theorem regularCellsRun_work (field : ℕ) (input : TableInput G) (T : Comparisons V k) :
    (regularCellsRun field input T).2 ≤ regularCellsBudget field (Fintype.card V) k := by
  let c := ((Fintype.card V + 2) ^ k) ^ 2
  let desc := boxDescriptionsRun field input.vertices k
  let masks := mapRun field (fun B => cellMaskRun field T input.vertices input.vertices_nodup (B, none)) desc.1
  let good := filterRun field (fun A => (decide A.Nonempty, 4 * field)) masks.1
  have hL : desc.1.length = c := by simp only [desc, boxDescriptionsRun_length, input.length_vertices, c]
  have hM : masks.1.length = c := by simp only [masks, mapRun_result, List.length_map, hL]
  have hG : good.1.length ≤ c := by
    rw [← hM]
    simp only [good, filterRun_result]
    exact List.length_filter_le _ _
  have hd := boxDescriptionsRun_work field input.vertices k
  rw [input.length_vertices] at hd
  have hm := mapRun_work field _ (fun B => cellMaskRun field T input.vertices input.vertices_nodup (B, none))
    desc.1 (fun B _ => mask_work field input T (B, none))
  rw [hL] at hm
  have hg := filterRun_work field (4 * field) (fun A => (decide A.Nonempty, 4 * field)) masks.1 (fun _ _ => le_rfl)
  rw [hM] at hg
  have hOut := (dedupRun_work field _ (sameFinsetRun field field) id (sameFinsetRun_result field field)
    good.1 (fun a _ b _ => maskEquality_work field a b)).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_right hG 1) 2))
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hd hm) hg) hOut

private theorem regularCellsRun_length (field : ℕ) (input : TableInput G) (T : Comparisons V k) :
    (regularCellsRun field input T).1.length ≤ ((Fintype.card V + 2) ^ k) ^ 2 := by
  simp only [regularCellsRun, dedupRun_result field _ id (sameFinsetRun_result field field), filterRun_result]
  refine (dedupOn_sublist id _).length_le.trans ((List.length_filter_le _ _).trans ?_)
  simp only [mapRun_result, List.length_map, boxDescriptionsRun_length, input.length_vertices]
  exact le_rfl

def vertexPairBudget (field N : ℕ) : ℕ := N * (vertexMemBudget field N + vertexMemBudget field N + 8 * field) + field

private theorem subsetRun_work (field : ℕ) (input : TableInput G) (A B : Finset V) :
    (subsetRun field input A B).2 ≤ vertexPairBudget field (Fintype.card V) := by
  unfold subsetRun
  refine (allRun_work field (vertexMemBudget field (Fintype.card V) +
    vertexMemBudget field (Fintype.card V) + 5 * field) _ input.vertices (fun v _ =>
      Nat.add_le_add_right (Nat.add_le_add (vertexMem_work field v A) (vertexMem_work field v B)) _)).trans_eq ?_
  rw [vertexPairBudget, input.length_vertices]
  ring

private theorem disjointRun_work (field : ℕ) (input : TableInput G) (A B : Finset V) :
    (disjointRun field input A B).2 ≤ vertexPairBudget field (Fintype.card V) := by
  unfold disjointRun
  refine (allRun_work field (vertexMemBudget field (Fintype.card V) +
    vertexMemBudget field (Fintype.card V) + 5 * field) _ input.vertices (fun v _ =>
      Nat.add_le_add_right (Nat.add_le_add (vertexMem_work field v A) (vertexMem_work field v B)) _)).trans_eq ?_
  rw [vertexPairBudget, input.length_vertices]
  ring

def partitionBudget (field N c : ℕ) : ℕ :=
  let e := maskEqualityBudget field N
  let p := vertexPairBudget field N
  let m := vertexMemBudget field N
  (c * (p + e + 8 * field + 3 * field) + field) +
    (c * (c * (e + p + field + 3 * field) + field + 3 * field) + field) +
    (N * (m + (c * (m + 3 * field) + 2 * field) + 5 * field + 3 * field) + field) + 12 * field

private theorem partitionRun_work (field : ℕ) (input : TableInput G) (U : Finset V)
    (children : List (Finset V)) {c : ℕ} (h : children.length ≤ c) :
    (partitionRun field input U children).2 ≤ partitionBudget field (Fintype.card V) c := by
  let N := Fintype.card V
  let e := maskEqualityBudget field N
  let p := vertexPairBudget field N
  let m := vertexMemBudget field N
  have hProper (A : Finset V) : (properRun field input U A).2 ≤ p + e + 8 * field :=
    Nat.add_le_add_right (Nat.add_le_add (subsetRun_work field input A U) (maskEquality_work field A U)) _
  have hTwo (A B : Finset V) : (twoChildrenRun field input A B).2 ≤ e + p + field := by
    have h₁ := maskEquality_work field A B
    have h₂ := disjointRun_work field input A B
    change (sameFinsetRun field field A B).2 ≤ e at h₁
    change (disjointRun field input A B).2 ≤ p at h₂
    unfold twoChildrenRun
    dsimp only
    split <;> omega
  have hDis (A : Finset V) : (allRun field (twoChildrenRun field input A) children).2 ≤
      c * (e + p + field + 3 * field) + field :=
    (allRun_work field (e + p + field) _ children (fun B _ => hTwo A B)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _)
  have hCover (v : V) : (coveredRun field children v).2 ≤ c * (m + 3 * field) + 2 * field :=
    (anyRun_work field m _ children (fun A _ => vertexMem_work field v A)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _)
  have h₁ := (allRun_work field _ (properRun field input U) children (fun A _ => hProper A)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _)
  have h₂ := (allRun_work field _ (fun A => allRun field (twoChildrenRun field input A) children)
    children (fun A _ => hDis A)).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _)
  let cover (v : V) :=
    let l := memFinsetRun field field v U
    let r := coveredRun field children v
    (!l.1 || r.1, l.2 + r.2 + 5 * field)
  have h₃ := allRun_work field (m + (c * (m + 3 * field) + 2 * field) + 5 * field) cover
    input.vertices (fun v _ => Nat.add_le_add_right (Nat.add_le_add (vertexMem_work field v U) (hCover v)) _)
  rw [input.length_vertices] at h₃
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃) _

def legalSplitBudget (field N c r : ℕ) : ℕ :=
  partitionBudget field N c + c * (r * (maskEqualityBudget field N + 3 * field) + 2 * field + 3 * field) +
    field + 8 * field * (c + 1)

private theorem legalSplitRun_work (field : ℕ) (input : TableInput G) (regular : List (Finset V))
    (U : Finset V) (children : List (Finset V)) {c r : ℕ} (hc : children.length ≤ c) (hr : regular.length ≤ r) :
    (legalSplitRun field input regular U children).2 ≤ legalSplitBudget field (Fintype.card V) c r := by
  let N := Fintype.card V
  let e := maskEqualityBudget field N
  let hit (A : Finset V) := anyRun field (sameFinsetRun field field A) regular
  have hm (A : Finset V) : (hit A).2 ≤ r * (e + 3 * field) + 2 * field :=
    (anyRun_work field e _ regular (fun B _ => maskEquality_work field A B)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hr) _)
  have hs := (allRun_work field _ hit children (fun A _ => hm A)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) _)
  have hp := partitionRun_work field input U children hc
  change (partitionRun field input U children).2 ≤ partitionBudget field N c at hp
  have hw := Nat.mul_le_mul_left (8 * field) (Nat.add_le_add_right hc 1)
  unfold legalSplitRun legalSplitBudget
  dsimp only
  change ((if !(partitionRun field input U children).1 then _ else _) : Run Bool).2 ≤
    partitionBudget field N c + c * (r * (e + 3 * field) + 2 * field + 3 * field) +
      field + 8 * field * (c + 1)
  split
  · omega
  · split
    · omega
    · change (partitionRun field input U children).2 + (allRun field hit children).2 + _ ≤ _
      omega

def inputSplitsBudget (field N k : ℕ) : ℕ :=
  let s := EncodedTable.splitSlots N k
  let b := ((N + 2) ^ k) ^ 2
  splitCandidatesBudget field N k + regularCellsBudget field N k +
    (s * (legalSplitBudget field N (splitChildBound k) b + 6 * field) + field)

theorem inputSplitsRun_work (field : ℕ) (input : TableInput G) (T : Comparisons V k) (U : Finset V) :
    (inputSplitsRun field input T U).2 ≤ inputSplitsBudget field (Fintype.card V) k := by
  let splits := splitCandidatesRun field input T U
  let regular := regularCellsRun field input T
  have hs := splitCandidatesRun_work field input T U
  have hr := regularCellsRun_work field input T
  have hf := (filterRun_work field _ (legalSplitRun field input regular.1 U) splits.1
    (fun cs h => legalSplitRun_work field input regular.1 U cs (splitCandidatesRun_childLength field input T U cs h)
      (regularCellsRun_length field input T))).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (splitCandidatesRun_length field input T U)) _)
  exact Nat.add_le_add (Nat.add_le_add hs hr) hf

def splitKeyBudget (field N c : ℕ) : ℕ :=
  (c + 1) ^ 2 * (maskCmpBudget field N + 10 * field) +
    (c * (maskKeyBudget field N + 5 * field) + field) + 3 * field

private theorem splitKeyRun_work (field : ℕ) (input : TableInput G) (cs : List (Finset V))
    {c : ℕ} (h : cs.length ≤ c) : (splitKeyRun field input cs).2 ≤ splitKeyBudget field (Fintype.card V) c := by
  let ordered := sortRun field (maskCmpRun field input) cs
  have hOrd := (sortRun_work field _ (maskCmpRun field input) (cellOrder input)
    (maskCmpRun_result field input) cs (fun a _ b _ => maskCmpRun_work field input a b)).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 2))
  have hLen : ordered.1.length ≤ c := by
    simpa only [ordered, sortRun_result field _ (cellOrder input) (maskCmpRun_result field input),
      List.length_insertionSort] using h
  have hMap := (mapRun_work field _ (maskKeyRun field input) ordered.1
    (fun a _ => maskKeyRun_work field input a)).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hLen) _)
  exact Nat.add_le_add_right (Nat.add_le_add hOrd hMap) _

def splitCmpBudget (field N c : ℕ) : ℕ :=
  splitKeyBudget field N c + splitKeyBudget field N c + 32 * field * ((N + 1) * (c + c + 1))

private theorem splitCmpRun_work (field : ℕ) (input : TableInput G) (a b : List (Finset V))
    {c : ℕ} (ha : a.length ≤ c) (hb : b.length ≤ c) :
    (splitCmpRun field input a b).2 ≤ splitCmpBudget field (Fintype.card V) c := by
  unfold splitCmpRun splitCmpBudget
  rw [input.length_vertices]
  exact Nat.add_le_add (Nat.add_le_add (splitKeyRun_work field input a ha) (splitKeyRun_work field input b hb))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add ha hb) 1)))

def orderedSplitsBudget (field N k : ℕ) : ℕ :=
  let s := EncodedTable.splitSlots N k
  let c := splitChildBound k
  inputSplitsBudget field N k + (s + 1) ^ 2 * (splitCmpBudget field N c + 10 * field) +
    (s * ((c + 1) ^ 2 * (maskEqualityBudget field N + 6 * field) + 3 * field + 5 * field) + field)

theorem orderedSplitsRun_work (field : ℕ) (input : TableInput G) (T : Comparisons V k) (U : Finset V) :
    (orderedSplitsRun field input T U).2 ≤ orderedSplitsBudget field (Fintype.card V) k := by
  let splits := inputSplitsRun field input T U
  let sorted := sortRun field (splitCmpRun field input) splits.1
  let r (a b : List (Finset V)) : Prop := (splitKeyRun field input a).1 ≤ (splitKeyRun field input b).1
  letI : DecidableRel r := fun a b =>
    inferInstanceAs (Decidable ((splitKeyRun field input a).1 ≤ (splitKeyRun field input b).1))
  have hr (a b : List (Finset V)) : (splitCmpRun field input a b).1 = decide (r a b) := rfl
  have h₁ := inputSplitsRun_work field input T U
  have hsub := inputSplitsRun_sublist field input T U
  have hLen := hsub.length_le.trans (splitCandidatesRun_length field input T U)
  have hcs (cs) (hc : cs ∈ splits.1) : cs.length ≤ splitChildBound k :=
    splitCandidatesRun_childLength field input T U cs (hsub.subset hc)
  have h₂ := (sortRun_work field _ (splitCmpRun field input) r hr splits.1
    (fun a ha b hb => splitCmpRun_work field input a b (hcs a ha) (hcs b hb))).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_right hLen 1) 2))
  have hs : sorted.1 = splits.1.insertionSort r := sortRun_result field _ r hr _
  have hSorted : sorted.1.length ≤ EncodedTable.splitSlots (Fintype.card V) k := by
    rw [hs, List.length_insertionSort]
    exact hLen
  have hBound (cs) (hm : cs ∈ sorted.1) : cs.length ≤ splitChildBound k := by
    rw [hs, List.mem_insertionSort] at hm
    exact hcs cs hm
  have h₃ := (mapRun_work field _ (dedupSetRun field (sameFinsetRun field field) (sameFinsetRun_result field field))
    sorted.1 (fun cs h => (dedupSetRun_work field _ (sameFinsetRun field field)
      (sameFinsetRun_result field field) cs (fun a _ b _ => maskEquality_work field a b)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_right (hBound cs h) 1) 2)) _))).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hSorted) _)
  exact Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃

end DSPP.Sparse.Structural
