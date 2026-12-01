import DSPP.Sparse.SolverPrefixCharge

namespace DSPP.Sparse.EncodedTable

open Instance Logarithmic CrossingPattern

variable {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} {G : Instance V k}
variable (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
variable (T : Comparisons V k) (width sparseLimit : ℕ) (trie : EncodedRowTrie)

abbrev ReplayTrial (V : Type*) (k : ℕ) :=
  List (Demand V k) → Finset (Finset V) → CrossingPattern V k → ℕ

def observeReplayRow (U : Finset V) (D : Finset (Demand V k)) (trial : ReplayTrial V k) :
    Option (List (Demand V k)) × ℕ :=
  countedSearch (fun ds =>
    if ds.toFinset = D then
      let visited := visitEntry M level input index width sparseLimit trie U
        (orderedSplits input T U) ds (trial ds)
      (Option.guard (fun _ => visited.1) ds, visited.2)
    else (none, 0)) (demandLists input width U)

theorem observeReplayRow_result (U : Finset V) (D : Finset (Demand V k)) (trial : ReplayTrial V k) :
    (observeReplayRow M level input index T width sparseLimit trie U D trial).1 =
      (demandLists input width U).find? fun ds => decide (ds.toFinset = D) &&
        entryOn M level input index width sparseLimit trie U (orderedSplits input T U) ds := by
  unfold observeReplayRow
  rw [countedSearch_result, ← List.findSome?_guard]
  congr 1
  funext ds
  by_cases h : ds.toFinset = D <;> simp [h, Option.guard, visitEntry_result]

theorem observeReplayRow_le (U : Finset V) (D : Finset (Demand V k)) (trial : ReplayTrial V k) (B : ℕ)
    (hPrice : ∀ ds ∈ demandLists input width U, ∀ children ∈ orderedSplits input T U,
      children.card ≤ 2 * k + 1 → ∀ p ∈ CrossingPattern.enumerate ds (listedChildren input children)
        (joinLimit children.card width sparseLimit), trial ds children p ≤ B) :
    (observeReplayRow M level input index T width sparseLimit trie U D trial).2 ≤
      (k * (Fintype.card V) ^ 2 + 1) ^ width *
        (2 + splitSlots (Fintype.card V) k * (patternVisitLimit k width sparseLimit B + 1)) := by
  let S := splitSlots (Fintype.card V) k * (patternVisitLimit k width sparseLimit B + 1)
  unfold observeReplayRow
  apply (countedSearch_work (w := 1 + S) _ _ ?_).trans
  · rw [show 1 + S + 1 = 2 + S by omega]
    exact Nat.mul_le_mul_right _ (entry_slots input width U)
  · intro ds hs
    split
    · exact visitEntry_work M level input index T width sparseLimit trie U ds
        (demandLists_spec input hs).2.1 B (trial ds) (hPrice ds hs)
    · exact Nat.zero_le _

def observeReplaySplit (U : Finset V) (ds : List (Demand V k)) (trial : ReplayTrial V k) :
    Option (Finset (Finset V)) × ℕ :=
  countedSearch (fun children =>
    if children.card ≤ 2 * k + 1 then
      let visited := visitJoin M level input index trie ds children width sparseLimit (trial ds children)
      (Option.guard (fun _ => visited.1.isSome) children, visited.2)
    else (none, 0)) (orderedSplits input T U)

theorem observeReplaySplit_result (U : Finset V) (ds : List (Demand V k)) (trial : ReplayTrial V k) :
    (observeReplaySplit M level input index T width sparseLimit trie U ds trial).1 =
      (orderedSplits input T U).find? fun children => decide (children.card ≤ 2 * k + 1) &&
        tryJoin M level input index trie ds children width sparseLimit := by
  unfold observeReplaySplit
  rw [countedSearch_result, ← List.findSome?_guard]
  congr 1
  funext children
  by_cases h : children.card ≤ 2 * k + 1 <;> simp [h, Option.guard, visitJoin_result]

theorem observeReplaySplit_le (U : Finset V) (ds : List (Demand V k)) (hd : ds.length ≤ width)
    (trial : ReplayTrial V k) (B : ℕ)
    (hPrice : ∀ children ∈ orderedSplits input T U,
      children.card ≤ 2 * k + 1 → ∀ p ∈ CrossingPattern.enumerate ds (listedChildren input children)
        (joinLimit children.card width sparseLimit), trial ds children p ≤ B) :
    (observeReplaySplit M level input index T width sparseLimit trie U ds trial).2 ≤
      splitSlots (Fintype.card V) k * (patternVisitLimit k width sparseLimit B + 1) := by
  have hSplits : (orderedSplits input T U).length ≤ splitSlots (Fintype.card V) k := by
    rw [orderedSplits_length, splitSlots, ← cellDescription_card, ← splitDescription_card]
    exact inputSplits_bound T U
  unfold observeReplaySplit
  apply (countedSearch_work (w := patternVisitLimit k width sparseLimit B) _ _ ?_).trans
  · exact Nat.mul_le_mul_right _ hSplits
  · intro children hs
    split
    · rename_i hArity
      have hTest := (Finset.mem_filter.mp ((mem_orderedSplits input T U children).mp hs)).2
      rw [Bool.and_eq_true] at hTest
      have hp := (partitionTest_correct U children).mp hTest.1
      exact visitJoin_work M level input index trie ds width sparseLimit B (trial ds children) hp hArity hd
        (hPrice children hs hArity)
    · exact Nat.zero_le _

def observeReplayCode (degree : ℕ) (ds : List (Demand V k))
    (children : Finset (Finset V)) (trial : ReplayTrial V k) : Option (List (ArcDemand V k)) × ℕ :=
  let tested := visitJoin M level input index trie ds children width sparseLimit (trial ds children)
  match tested.1 with
  | none => (none, tested.2)
  | some p =>
    let prefixRun := observedPrefix M degree level input index width sparseLimit trie ds children p
    let assignment := prefixRun.1.bind fun ys =>
      if h : ys.length = p.length then some (fun j => ys[(Fin.cast h.symm j).val]) else none
    (assignment.map (p.codeOf input), tested.2 + prefixRun.2)

theorem observeReplayCode_result (degree : ℕ) (ds : List (Demand V k))
    (children : Finset (Finset V)) (trial : ReplayTrial V k) :
    (observeReplayCode M level input index width sparseLimit trie degree ds children trial).1 =
      traceJoin M level input index trie ds children width sparseLimit := by
  let cs := listedChildren input children
  let ptest := patternTest M (joinLevel level children.card) input index trie ds cs width
  let pool := CrossingPattern.enumerate ds cs (joinLimit children.card width sparseLimit)
  unfold observeReplayCode traceJoin
  dsimp only
  rw [visitJoin_choice]
  change ((match pool.find? ptest with | none => _ | some p => _) :
      Option (List (ArcDemand V k)) × ℕ).1 =
    (match pool.find? ptest with | none => _ | some p => _)
  cases pool.find? ptest with
  | none => rfl
  | some p =>
    simp only [observedPrefix_result, EncodedFactors.recoverAssignment]
    rfl

theorem observeReplayCode_le (degree : ℕ) (ds : List (Demand V k))
    {U : Finset V} {children : Finset (Finset V)} (trial : ReplayTrial V k) (B C : ℕ)
    (hp : Partition U children) (hArity : children.card ≤ 2 * k + 1) (hd : ds.length ≤ width)
    (hPrice : ∀ p ∈ CrossingPattern.enumerate ds (listedChildren input children)
      (joinLimit children.card width sparseLimit), trial ds children p ≤ B)
    (hPrefix : ∀ p ∈ CrossingPattern.enumerate ds (listedChildren input children)
      (joinLimit children.card width sparseLimit), p.check ds (listedChildren input children) width = true →
      (observedPrefix M degree level input index width sparseLimit trie ds children p).2 ≤ C) :
    (observeReplayCode M level input index width sparseLimit trie degree ds children trial).2 ≤
      patternVisitLimit k width sparseLimit B + C := by
  let tested := visitJoin M level input index trie ds children width sparseLimit (trial ds children)
  have hVisited := visitJoin_work M level input index trie ds width sparseLimit B (trial ds children)
    hp hArity hd hPrice
  unfold observeReplayCode
  dsimp only
  change ((match tested.1 with | none => _ | some p => _) : Option (List (ArcDemand V k)) × ℕ).2 ≤ _
  cases hPattern : tested.1 with
  | none => exact hVisited.trans (Nat.le_add_right _ _)
  | some p =>
    have hFind := (visitJoin_choice M level input index trie ds children width sparseLimit
      (trial ds children)).symm.trans hPattern
    have hm := List.mem_of_find?_eq_some hFind
    have hCheck := List.find?_some hFind
    change (p.check ds (listedChildren input children) width && _) = true at hCheck
    rw [Bool.and_eq_true] at hCheck
    exact Nat.add_le_add hVisited (hPrefix p hm hCheck.1)

/-- Local replay visits the first matching row, its first feasible split, and
    the conditioned assignment of the first feasible code. -/
def observeReplayLocal (degree : ℕ) (U : Finset V) (D : Finset (Demand V k)) (trial : ReplayTrial V k) :
    Option (ReplaySelection V k) × ℕ :=
  let row := observeReplayRow M level input index T width sparseLimit trie U D trial
  match row.1 with
  | none => (none, row.2)
  | some ds =>
    if ds.all (fun d => decide (d.2.1 = d.2.2)) then (some (.leaf fun d => [d.2.1]), row.2)
    else
      let split := observeReplaySplit M level input index T width sparseLimit trie U ds trial
      match split.1 with
      | none => (none, row.2 + split.2)
      | some children =>
        let code := observeReplayCode M level input index width sparseLimit trie degree ds children trial
        (code.1.map (ReplaySelection.join ds children), row.2 + split.2 + code.2)

theorem observeReplayLocal_result (degree : ℕ) (U : Finset V) (D : Finset (Demand V k))
    (trial : ReplayTrial V k)
    (hTrie : trie = stages M level input index T width sparseLimit U.card) :
    (observeReplayLocal M level input index T width sparseLimit trie degree U D trial).1 =
      selectReplay M level input index T width sparseLimit U D := by
  subst trie
  let trie := stages M level input index T width sparseLimit U.card
  let row := observeReplayRow M level input index T width sparseLimit trie U D trial
  unfold observeReplayLocal selectReplay
  dsimp only
  change ((match row.1 with | none => _ | some ds => _) : Option (ReplaySelection V k) × ℕ).1 =
    ((demandLists input width U).find? fun ds => decide (ds.toFinset = D) &&
      entryOn M level input index width sparseLimit trie U (orderedSplits input T U) ds).bind (fun ds =>
      if ds.all (fun d => decide (d.2.1 = d.2.2)) then some (.leaf fun d => [d.2.1])
      else ((orderedSplits input T U).find? fun children => decide (children.card ≤ 2 * k + 1) &&
          tryJoin M level input index trie ds children width sparseLimit).bind fun children =>
        (traceJoin M level input index trie ds children width sparseLimit).bind
          (fun code => some (.join ds children code)))
  rw [← observeReplayRow_result M level input index T width sparseLimit trie U D trial]
  change _ = row.1.bind _
  cases hRow : row.1 with
  | none => rfl
  | some ds =>
    simp only [Option.bind_some]
    split
    · rfl
    · rw [← observeReplaySplit_result M level input index T width sparseLimit trie U ds trial]
      cases hSplit : (observeReplaySplit M level input index T width sparseLimit trie U ds trial).1 with
      | none => rfl
      | some children =>
        simp only [Option.bind_some, observeReplayCode_result]
        exact Option.map_eq_bind

theorem observeReplayLocal_le (degree : ℕ) (U : Finset V) (D : Finset (Demand V k))
    (trial : ReplayTrial V k) (B C : ℕ)
    (hPrice : ∀ ds ∈ demandLists input width U, ∀ children ∈ orderedSplits input T U,
      children.card ≤ 2 * k + 1 → ∀ p ∈ CrossingPattern.enumerate ds (listedChildren input children)
        (joinLimit children.card width sparseLimit), trial ds children p ≤ B)
    (hPrefix : ∀ ds ∈ demandLists input width U, ∀ children ∈ orderedSplits input T U,
      children.card ≤ 2 * k + 1 → ∀ p ∈ CrossingPattern.enumerate ds (listedChildren input children)
        (joinLimit children.card width sparseLimit), p.check ds (listedChildren input children) width = true →
      (observedPrefix M degree level input index width sparseLimit trie ds children p).2 ≤ C) :
    let N := Fintype.card V
    let P := patternVisitLimit k width sparseLimit B
    let S := splitSlots N k * (P + 1)
    (observeReplayLocal M level input index T width sparseLimit trie degree U D trial).2 ≤
      (k * N ^ 2 + 1) ^ width * (2 + S) + S + P + C := by
  let row := observeReplayRow M level input index T width sparseLimit trie U D trial
  have hRow := observeReplayRow_le M level input index T width sparseLimit trie U D trial B hPrice
  unfold observeReplayLocal
  dsimp only
  change ((match row.1 with | none => _ | some ds => _) : Option (ReplaySelection V k) × ℕ).2 ≤ _
  cases h : row.1 with
  | none => dsimp only; omega
  | some ds =>
    dsimp only
    have hDs := List.mem_of_find?_eq_some
      ((observeReplayRow_result M level input index T width sparseLimit trie U D trial).symm.trans h)
    have hd := (demandLists_spec input hDs).2.1
    split
    · omega
    · let splits := observeReplaySplit M level input index T width sparseLimit trie U ds trial
      have hSplit := observeReplaySplit_le M level input index T width sparseLimit trie U ds hd trial B (hPrice ds hDs)
      change ((match splits.1 with | none => _ | some children => _) : Option (ReplaySelection V k) × ℕ).2 ≤ _
      cases hs : splits.1 with
      | none => dsimp only; omega
      | some children =>
        dsimp only
        have hFind := (observeReplaySplit_result M level input index T width sparseLimit trie U ds trial).symm.trans hs
        have hChildren := List.mem_of_find?_eq_some hFind
        have hPassed := List.find?_some hFind
        rw [Bool.and_eq_true, decide_eq_true_eq] at hPassed
        have hTest := (Finset.mem_filter.mp ((mem_orderedSplits input T U children).mp hChildren)).2
        rw [Bool.and_eq_true] at hTest
        have hp := (partitionTest_correct U children).mp hTest.1
        have hCode := observeReplayCode_le M level input index width sparseLimit trie degree ds trial B C
          hp hPassed.1 hd (hPrice ds hDs children hChildren hPassed.1) (hPrefix ds hDs children hChildren hPassed.1)
        omega

theorem observeReplayLocal_le_budget [NeZero k] (e : ℕ → ℝ) (R : ℝ)
    (C₀ C₁ degree preparation : ℕ) (hM : M.Counted e R C₀ C₁) (hR : 0 ≤ R)
    (hPreparation : max 28 (4 * C₁) ≤ preparation) (hn : 0 < n)
    (U : Finset V) (D : Finset (Demand V k)) :
    let W := solverWidth k
    let S := solverCrossings k
    let L := selectedLevel M k
    let rows := stages M L input index T W S U.card
    let B := roundedBitBudget M R n k C₀ C₁ degree preparation
    (observeReplayLocal M L input index T W S rows degree U D
      (bitTrial M degree L input index W S rows U)).2 ≤ replayProbeSlots n k W S B B := by
  let W := solverWidth k
  let S := solverCrossings k
  let L := selectedLevel M k
  let rows := stages M L input index T W S U.card
  let B := roundedBitBudget M R n k C₀ C₁ degree preparation
  let trial := bitTrial M degree L input index W S rows U
  let prefixBudget := (n ^ 2 * max (2 * W) S + 1) * (B + 1)
  have hLocal := observeReplayLocal_le M L input index T W S rows degree U D trial B prefixBudget
    (fun ds hDs children hChildren hArity p hm => by
      unfold trial
      rw [bitTrial_eq_conditioned]
      exact conditionedBitTrial_le_budget M e R C₀ C₁ degree preparation hM hR hPreparation hn
        input index T U.card_le_univ U ds hDs children hChildren hArity p hm [] (by simp))
    (fun ds hDs children hChildren hArity p hm hc =>
      observedPrefix_le M e R C₀ C₁ degree preparation hM hR hPreparation hn input index T
        U.card_le_univ U ds hDs children hChildren hArity p hm hc)
  have hCard : Fintype.card V = n := (Fintype.card_congr index).trans (Fintype.card_fin n)
  rw [hCard] at hLocal
  exact hLocal

/-- Sum the actual pattern and recovery attempts along the selected graph
    traversal. The real-valued exponent is only used to bound this ledger. -/
def observedBitTraversalWork (degree : ℕ) (s t : Fin k → V) : ℕ :=
  let W := solverWidth k
  let S := solverCrossings k
  let L := selectedLevel M k
  bitTraversalWorkOn M degree input index T s t fun U D =>
    let rows := stages M L input index T W S U.card
    (observeReplayLocal M L input index T W S rows degree U D
      (bitTrial M degree L input index W S rows U)).2

theorem observedBitTraversalWork_le [NeZero k] (e : ℕ → ℝ) (R : ℝ) (C₀ C₁ degree preparation : ℕ)
    (hM : M.Counted e R C₀ C₁) (hR : 0 ≤ R) (hPreparation : max 28 (4 * C₁) ≤ preparation)
    (hn : 0 < n) (s t : Fin k → V) (hV : (Finset.univ : Finset V).Nonempty) :
    ((observedBitTraversalWork M input index T degree s t + structuralSlots n k (solverWidth k) : ℕ) : ℝ) ≤
      bitTraversalCoefficient M k C₁ degree * ((n : ℝ) + 2) ^ totalExponent M R k C₀ C₁ (degree + 2) preparation :=
  bitTraversalWorkOn_le M e R C₀ C₁ degree preparation hM hR hPreparation hn input index T s t hV _
    (observeReplayLocal_le_budget M input index T e R C₀ C₁ degree preparation hM hR hPreparation hn)

end DSPP.Sparse.EncodedTable
