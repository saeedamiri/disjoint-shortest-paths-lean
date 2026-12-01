import DSPP.Sparse.SolverStructuralOrder

namespace DSPP.Sparse.Structural

open Instance Logarithmic EncodedTable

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
    rw [show (as.length + 1 + 1) * (as.length + 1 + F + 1) =
      (as.length + 1) * (as.length + 1 + F + 1) + (as.length + 1 + F + 1) by ring, Nat.mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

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
    (splitDescriptionsRun field input).1.length = splitSlots (Fintype.card V) k := by
  unfold splitDescriptionsRun splitSlots
  simp [cellDescriptionsRun_length, boxDescriptionsRun_length, input.length_vertices,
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
  let matches := filterRun field (fun r => (decide (r.2 = z), 8 * field)) codes
  let vertices := mapRun field (fun r => (r.1, 2 * field)) matches.1
  let set := dedupSetRun field (fun a b : V => (decide (a = b), field)) (fun _ _ => rfl) vertices.1
  (set.1, matches.2 + vertices.2 + set.2)

private theorem fiberFromRun_result (field : ℕ) (U : Finset V) (code : V → Code k) (z : Code k) :
    (fiberFromRun field (U.toList.map fun v => (v, code v)) z).1 = fiber U code z := by
  ext v
  simp [fiberFromRun, fiber, and_comm]

private def fibersRun (field : ℕ) (T : Comparisons V k) (U : Finset V)
    (D : BoxDescription V k) (σ : Equiv.Perm (Fin k)) : Run (Finset (Finset V)) :=
  let codes := mapRun field (fun v => let code := codeRun field T D σ v; ((v, code.1), code.2 + 4 * field)) U.toList
  let masks := mapRun field (fiberFromRun field codes.1) (codeAlphabet k)
  let good := filterRun field (fun A => (decide A.Nonempty, 4 * field)) masks.1
  let out := dedupSetRun field (sameFinsetRun field field) (sameFinsetRun_result field field) good.1
  (out.1, codes.2 + masks.2 + good.2 + out.2 + 16 * field * (k + 1))

private theorem fibersRun_result (field : ℕ) (T : Comparisons V k) (U : Finset V)
    (D : BoxDescription V k) (σ : Equiv.Perm (Fin k)) :
    (fibersRun field T U D σ).1 = fibers U (T.codeTest D σ) := by
  ext A
  simp only [fibersRun, dedupSetRun_result, filterRun_result, mapRun_result, codeRun,
    fiberFromRun_result, List.mem_toFinset, List.mem_filter, List.mem_map, decide_eq_true_eq,
    mem_fibers]
  exact ⟨fun ⟨⟨z, _, h⟩, hn⟩ => ⟨hn, z, h⟩,
    fun ⟨hn, z, h⟩ => ⟨⟨z, mem_codeAlphabet z, h⟩, hn⟩⟩

def splitFamilyRun (field : ℕ) (input : TableInput G) (T : Comparisons V k) (U : Finset V) :
    SplitDescription V k → Run (Finset (Finset V))
  | .inl (a, b) =>
    let x := cellMaskRun field T input.vertices input.vertices_nodup a
    let y := cellMaskRun field T input.vertices input.vertices_nodup b
    let out := dedupSetRun field (sameFinsetRun field field) (sameFinsetRun_result field field) [x.1, y.1]
    (out.1, x.2 + y.2 + out.2 + 8 * field)
  | .inr (D, σ) => fibersRun field T U D σ

theorem splitFamilyRun_result (field : ℕ) (input : TableInput G) (T : Comparisons V k)
    (U : Finset V) (d : SplitDescription V k) :
    (splitFamilyRun field input T U d).1 = T.splitFamily U d := by
  rcases d with ⟨a, b⟩ | ⟨D, σ⟩
  · simp [splitFamilyRun, Comparisons.splitFamily, cellMaskRun_result field T input.vertices
      input.vertices_nodup input.vertices_complete]
  · exact fibersRun_result field T U D σ

private def childFamilyEqRun (field : ℕ) (a b : Finset (Finset V)) : Run Bool :=
  let compare (x y : Finset V) := sameFinsetRun field field x y
  let subset (xs ys : Finset (Finset V)) := allRun field
    (fun x => anyRun field (compare x) ys.toList) xs.toList
  let ab := subset a b
  if ab.1 then let ba := subset b a; (ba.1, ab.2 + ba.2 + field)
  else (false, ab.2 + field)

private theorem childFamilyEqRun_result (field : ℕ) (a b : Finset (Finset V)) :
    (childFamilyEqRun field a b).1 = decide (a = b) := by
  have hm (x : Finset V) (ys : Finset (Finset V)) :
      (anyRun field (sameFinsetRun field field x) ys.toList).1 = decide (x ∈ ys) := by
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true, eq_comm]
  have hr : (childFamilyEqRun field a b).1 =
      (a.toList.all (fun A => decide (A ∈ b)) && b.toList.all (fun B => decide (B ∈ a))) := by
    simp only [childFamilyEqRun, allRun_result, hm]
    split <;> simp_all
  apply Bool.eq_iff_iff.mpr
  simp only [hr, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Finset.mem_toList]
  exact ⟨fun h => Finset.Subset.antisymm h.1 h.2, fun h => h ▸ ⟨fun _ h => h, fun _ h => h⟩⟩

def splitCandidatesRun (field : ℕ) (input : TableInput G) (T : Comparisons V k) (U : Finset V) :
    Run (Finset (Finset (Finset V))) :=
  let desc := splitDescriptionsRun field input
  let built := mapRun field (splitFamilyRun field input T U) desc.1
  let out := dedupSetRun field (childFamilyEqRun field) (childFamilyEqRun_result field) built.1
  (out.1, desc.2 + built.2 + out.2)

theorem splitCandidatesRun_result (field : ℕ) (input : TableInput G) (T : Comparisons V k) (U : Finset V) :
    (splitCandidatesRun field input T U).1 = T.splitCandidates U := by
  ext children
  simp only [splitCandidatesRun, dedupSetRun_result, mapRun_result, splitFamilyRun_result,
    List.mem_toFinset, List.mem_map, Comparisons.splitCandidates, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨d, _, h⟩ => ⟨d, h⟩, fun ⟨d, h⟩ => ⟨d, splitDescriptionsRun_complete field input d, h⟩⟩

end DSPP.Sparse.Structural
