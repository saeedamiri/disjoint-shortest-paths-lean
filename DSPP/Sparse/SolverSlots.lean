import DSPP.Sparse.SolverTable

namespace DSPP.Sparse.EncodedTable

open Instance Logarithmic CrossingPattern

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {G : Instance V k}

def rowSlots (n k width : ℕ) : ℕ :=
  ((n + 2) ^ k) ^ 2 * (((n + 2) ^ k) ^ 2 + 1) * (k * n ^ 2 + 1) ^ width

def splitSlots (n k : ℕ) : ℕ :=
  (((n + 2) ^ k) ^ 2 * (((n + 2) ^ k) ^ 2 + 1)) ^ 2 + ((n + 2) ^ k) ^ 2 * k.factorial

def totalPatternSlots (n k width sparseLimit : ℕ) : ℕ :=
  rowSlots n k width * splitSlots n k *
    (width * (2 * k + 1) ^ 2 + 1) ^ (max (2 * width) sparseLimit)

def candidateRows (input : TableInput G) (T : Comparisons V k) (width : ℕ) :
    List (Finset V × List (Demand V k)) :=
  (orderedCells input T).flatMap fun U => (demandLists input width U).map fun ds => (U, ds)

private theorem flatMap_length_le {α β : Type*} (xs : List α) (f : α → List β) (B : ℕ)
    (h : ∀ a ∈ xs, (f a).length ≤ B) : (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem candidateRows_le (input : TableInput G) (T : Comparisons V k) (width : ℕ) :
    (candidateRows input T width).length ≤ rowSlots (Fintype.card V) k width := by
  refine (flatMap_length_le _ _ ((k * Fintype.card V ^ 2 + 1) ^ width) (fun U _ => ?_)).trans ?_
  · simpa only [List.length_map] using entry_slots input width U
  · rw [orderedCells_length, rowSlots]
    apply Nat.mul_le_mul_right
    rw [← cellDescription_card]
    exact cells_bound T

private theorem candidateRows_demands_le (input : TableInput G) (T : Comparisons V k) (width : ℕ)
    {U : Finset V} {ds : List (Demand V k)} (h : (U, ds) ∈ candidateRows input T width) : ds.length ≤ width := by
  unfold candidateRows at h
  obtain ⟨_, _, hLists⟩ := List.mem_flatMap.mp h
  obtain ⟨es, he, heq⟩ := List.mem_map.mp hLists
  have hds : es = ds := congrArg Prod.snd heq
  rw [← hds]
  exact (demandLists_spec input he).2.1

def candidatePatterns (input : TableInput G) (T : Comparisons V k) (width sparseLimit : ℕ)
    (U : Finset V) (ds : List (Demand V k)) : List (CrossingPattern V k) :=
  ((orderedSplits input T U).filter fun children => decide (children.card ≤ 2 * k + 1)).flatMap fun children =>
    CrossingPattern.enumerate ds (listedChildren input children) (joinLimit children.card width sparseLimit)

theorem candidatePatterns_le (input : TableInput G) (T : Comparisons V k) (width sparseLimit : ℕ)
    (U : Finset V) (ds : List (Demand V k)) (hD : ds.length ≤ width) :
    (candidatePatterns input T width sparseLimit U ds).length ≤
      splitSlots (Fintype.card V) k * (width * (2 * k + 1) ^ 2 + 1) ^ (max (2 * width) sparseLimit) := by
  refine (flatMap_length_le _ _ ((width * (2 * k + 1) ^ 2 + 1) ^ (max (2 * width) sparseLimit))
    (fun children hm => ?_)).trans ?_
  · have hm' := List.mem_filter.mp hm
    have hArity : children.card ≤ 2 * k + 1 := of_decide_eq_true hm'.2
    have hTest := (Finset.mem_filter.mp ((mem_orderedSplits input T U children).mp hm'.1)).2
    rw [Bool.and_eq_true] at hTest
    have hp : Partition U children := (partitionTest_correct U children).mp hTest.1
    have hLimit : joinLimit children.card width sparseLimit ≤ max (2 * width) sparseLimit := by
      unfold joinLimit
      split
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact (pattern_slots _ _ width (2 * k + 1) _ hD ((listedChildren_length input hp).le.trans hArity)).trans
      (Nat.pow_le_pow_right (by positivity) hLimit)
  · refine Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans ?_)
    rw [orderedSplits_length, splitSlots, ← cellDescription_card, ← splitDescription_card]
    exact inputSplits_bound T U

def allCandidatePatterns (input : TableInput G) (T : Comparisons V k) (width sparseLimit : ℕ) :
    List (List (Demand V k) × CrossingPattern V k) :=
  (candidateRows input T width).flatMap fun (U, ds) =>
    (candidatePatterns input T width sparseLimit U ds).map fun p => (ds, p)

theorem allCandidatePatterns_le (input : TableInput G) (T : Comparisons V k) (width sparseLimit : ℕ) :
    (allCandidatePatterns input T width sparseLimit).length ≤ totalPatternSlots (Fintype.card V) k width sparseLimit := by
  refine (flatMap_length_le _ _ (splitSlots (Fintype.card V) k *
    (width * (2 * k + 1) ^ 2 + 1) ^ (max (2 * width) sparseLimit)) (fun row hm => ?_)).trans ?_
  · obtain ⟨U, ds⟩ := row
    simp only [candidateRows, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hm
    obtain ⟨A, _, es, hs, rfl, rfl⟩ := hm
    simpa only [List.length_map] using
      candidatePatterns_le input T width sparseLimit A es (demandLists_spec input hs).2.1
  · unfold totalPatternSlots
    rw [mul_assoc]
    exact Nat.mul_le_mul_right _ (candidateRows_le input T width)

def templateSlots (input : TableInput G) (T : Comparisons V k) (width sparseLimit : ℕ) : ℕ :=
  ((allCandidatePatterns input T width sparseLimit).map fun row => (row.2.templates row.1).length).sum

theorem templateSlots_le (input : TableInput G) (T : Comparisons V k) (width sparseLimit : ℕ) :
    templateSlots input T width sparseLimit ≤ totalPatternSlots (Fintype.card V) k width sparseLimit *
      (width * (max (2 * width) sparseLimit + 1)) := by
  let bound := width * (max (2 * width) sparseLimit + 1)
  have hUnit : ∀ row ∈ allCandidatePatterns input T width sparseLimit, (row.2.templates row.1).length ≤ bound := by
    rintro ⟨ds, p⟩ h
    simp only [allCandidatePatterns, candidatePatterns, List.mem_flatMap, List.mem_map,
      Prod.mk.injEq] at h
    obtain ⟨⟨_, es⟩, hRow, q, ⟨children, _, hq⟩, hEs, hP⟩ := h
    have hLimit : joinLimit children.card width sparseLimit ≤ max (2 * width) sparseLimit := by
      unfold joinLimit
      split
      · exact le_max_left _ _
      · exact le_max_right _ _
    rw [← hEs, ← hP]
    exact (template_slots q es).trans (Nat.mul_le_mul (candidateRows_demands_le input T width hRow)
      (Nat.add_le_add_right ((mem_enumerate.mp hq).1.trans hLimit) 1))
  have hSum (xs : List (List (Demand V k) × CrossingPattern V k))
      (h : ∀ row ∈ xs, (row.2.templates row.1).length ≤ bound) :
      (xs.map fun row => (row.2.templates row.1).length).sum ≤ xs.length * bound := by
    induction xs with
    | nil => simp
    | cons row rest ih =>
      have h₁ := h row (by simp)
      have h₂ := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  exact (hSum _ hUnit).trans (Nat.mul_le_mul_right _ (allCandidatePatterns_le input T width sparseLimit))

private theorem cellSlots_le (n k : ℕ) :
    ((n + 2) ^ k) ^ 2 * (((n + 2) ^ k) ^ 2 + 1) ≤ 2 * (n + 2) ^ (4 * k) := by
  let a := ((n + 2) ^ k) ^ 2
  have ha : 1 ≤ a := Nat.succ_le_of_lt (by dsimp [a]; positivity)
  calc
    a * (a + 1) ≤ a * (a + a) := Nat.mul_le_mul_left _ (Nat.add_le_add_left ha _)
    _ = 2 * (n + 2) ^ (4 * k) := by
      rw [show 4 * k = k * 2 * 2 by omega, pow_mul, pow_mul]
      unfold a
      ring

theorem rowSlots_le (n k width : ℕ) :
    rowSlots n k width ≤ 2 * (k + 1) ^ width * (n + 2) ^ (4 * k + 2 * width) := by
  have hbase : k * n ^ 2 + 1 ≤ (k + 1) * (n + 2) ^ 2 := by
    have h₁ := Nat.mul_le_mul_left k (Nat.pow_le_pow_left (show n ≤ n + 2 by omega) 2)
    have h₂ : 1 ≤ (n + 2) ^ 2 := Nat.succ_le_of_lt (by positivity)
    simpa only [Nat.add_mul, Nat.one_mul] using Nat.add_le_add h₁ h₂
  calc
    _ ≤ (2 * (n + 2) ^ (4 * k)) * ((k + 1) * (n + 2) ^ 2) ^ width :=
      Nat.mul_le_mul (cellSlots_le n k) (Nat.pow_le_pow_left hbase _)
    _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring

theorem splitSlots_le (n k : ℕ) : splitSlots n k ≤ (4 + k.factorial) * (n + 2) ^ (8 * k) := by
  have h₂ := Nat.pow_le_pow_left (cellSlots_le n k) 2
  have hSlot : ((n + 2) ^ k) ^ 2 ≤ (n + 2) ^ (8 * k) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by positivity) (by omega)
  unfold splitSlots
  refine (Nat.add_le_add h₂ (Nat.mul_le_mul_right _ hSlot)).trans_eq ?_
  rw [mul_pow, ← pow_mul, show 4 * k * 2 = 8 * k by omega]
  ring

theorem totalPatternSlots_le_power (n k width sparseLimit : ℕ) :
    totalPatternSlots n k width sparseLimit ≤
      (2 * (k + 1) ^ width * (4 + k.factorial) *
        (width * (2 * k + 1) ^ 2 + 1) ^ (max (2 * width) sparseLimit)) *
      (n + 2) ^ (12 * k + 2 * width) := by
  unfold totalPatternSlots
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul (rowSlots_le n k width) (splitSlots_le n k))).trans_eq ?_
  rw [show 12 * k + 2 * width = (4 * k + 2 * width) + 8 * k by omega, pow_add]
  ring

theorem directAssignments_le (input : TableInput G) (crossings : ℕ) :
    Fintype.card (EndpointQuery.Assignment crossings (arcAlphabet input).length) ≤
      (Fintype.card V + 2) ^ (2 * crossings) := by
  change Fintype.card (Fin crossings → Fin (arcAlphabet input).length) ≤ _
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, length_arcAlphabet, pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) _) _

theorem binaryAssignments_le (input : TableInput G) (crossings width : ℕ) (h : crossings ≤ 2 * width) :
    Fintype.card (EndpointQuery.Assignment crossings (arcAlphabet input).length) ≤
      (Fintype.card V + 2) ^ (4 * width) :=
  (directAssignments_le input crossings).trans (Nat.pow_le_pow_right (by positivity) (by omega))

end DSPP.Sparse.EncodedTable
