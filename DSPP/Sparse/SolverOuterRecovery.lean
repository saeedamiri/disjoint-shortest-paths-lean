import DSPP.Sparse.SolverOuterWitness

namespace DSPP.Sparse.EncodedTable

open Logarithmic Structural

variable {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} {G : Instance V k}

/-- Assemble the witness while following the selected children. The local
selection callback can be the priced table search and grouped caller.
Every child gets a freshly assembled row key. Ropes share their leaves. -/
def recoverEntryWithOuterWork (field : ℕ) (input : TableInput G)
    (select : Finset V → Finset (Demand V k) → Run (Option (ReplaySelection V k))) :
    ℕ → Finset V → Finset (Demand V k) → Run (Option (ReplayPaths V k))
  | 0, _, _ => (none, 0)
  | fuel + 1, U, D =>
    let localRun := select U D
    match localRun.1 with
    | none => (none, localRun.2 + 8 * field)
    | some (.leaf _) => (some .singleton, localRun.2 + 8 * field)
    | some (.join ds children crossings) =>
      let cs := listedChildrenWithWork field input children
      let descendants := visitChildren (fun A =>
        let key := replayChildKeyWithWork field ds crossings A
        let child := recoverEntryWithOuterWork field input select fuel A key.1
        (child.1.map (A, ·), key.2 + child.2 + 8 * field)) cs.1
      match descendants.1 with
      | none => (none, localRun.2 + cs.2 + descendants.2 + 12 * field)
      | some records =>
        let out := concatPathsWithWork field ds cs.1 records crossings
        (some out.1, localRun.2 + cs.2 + descendants.2 + out.2 + 12 * field)

private theorem mapM_project {α β γ : Type*} (f : α → Option β) (g : β → γ) (xs : List α) :
    (xs.mapM f).map (List.map g) = xs.mapM (fun x => (f x).map g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : f a with
    | none => simp [List.mapM_cons, h]
    | some b =>
      cases ht : xs.mapM f with
      | none => simp [List.mapM_cons, h, ← ih, ht]
      | some bs => simp [List.mapM_cons, h, ← ih, ht]

private theorem visitChildren_project {α β γ : Type*} (f : α → Option β × ℕ) (g : β → γ) (xs : List α) :
    (visitChildren f xs).1.map (List.map g) = xs.mapM (fun x => (f x).1.map g) := by
  rw [visitChildren_result]
  exact mapM_project _ _ _

variable (field : ℕ) (M : CountingMachine) (level : Option ℕ)
  (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k) (width sparseLimit : ℕ)
  (select : Finset V → Finset (Demand V k) → Run (Option (ReplaySelection V k)))

theorem recoverEntryWithOuterWork_result
    (hSelect : ∀ U D, (select U D).1 = selectReplay M level input index T width sparseLimit U D)
    (fuel : ℕ) (U : Finset V) (D : Finset (Demand V k)) :
    (recoverEntryWithOuterWork field input select fuel U D).1.map ReplayPaths.witness =
      recoverEntry M level input index T width sparseLimit fuel U D := by
  induction fuel generalizing U D with
  | zero => rfl
  | succ fuel ih =>
    rw [recoverEntry_step, recoverEntryWithOuterWork, hSelect]
    cases hs : selectReplay M level input index T width sparseLimit U D with
    | none => rfl
    | some action =>
      cases action with
      | leaf paths =>
        have he := selectReplay_leaf M level input index T width sparseLimit U D hs
        cases he
        rfl
      | join ds children code =>
        let cs := listedChildren input children
        have hp := selectReplay_partition M level input index T width sparseLimit U D hs
        let visit := fun A =>
          let key := replayChildKeyWithWork field ds code A
          let child := recoverEntryWithOuterWork field input select fuel A key.1
          (child.1.map (A, ·), key.2 + child.2 + 8 * field)
        let visited := visitChildren visit cs
        have hpPaths := visitChildren_project visit (fun (r : Finset V × ReplayPaths V k) =>
          (r.1, r.2.witness)) cs
        have hSteps (A : Finset V) :
            ((visit A).1.map fun r => (r.1, r.2.witness)) =
              (recoverEntry M level input index T width sparseLimit fuel A (replayChildKey ds code A)).map
                (A, ·) := by
          unfold visit
          simp only [replayChildKeyWithWork_result, Option.map_map, Function.comp_def]
          rw [← ih A (replayChildKey ds code A), Option.map_map]
          rfl
        simp only [hSteps] at hpPaths
        simp only [Option.bind_some, finishReplay, listedChildrenWithWork_result field input hp]
        change ((match visited.1 with
          | none => (none, _)
          | some records => (some (concatPathsWithWork field ds cs records code).1, _)) :
          Run (Option (ReplayPaths V k))).1.map ReplayPaths.witness = _
        rw [← hpPaths]
        cases hVisit : visited.1 with
        | none => rfl
        | some records => simp only [Option.map_some, concatPathsWithWork_result] <;> rfl

theorem recoverEntryWithOuterWork_shape
    (hSelect : ∀ U D, (select U D).1 = selectReplay M level input index T width sparseLimit U D)
    (fuel : ℕ) (U : Finset V) (D : Finset (Demand V k))
    {paths : List (Demand V k × Option (PathRope V))}
    (h : (recoverEntryWithOuterWork field input select fuel U D).1 = some (.stored paths)) :
    paths.length ≤ width := by
  cases fuel with
  | zero => simp [recoverEntryWithOuterWork] at h
  | succ fuel =>
    rw [recoverEntryWithOuterWork, hSelect] at h
    cases hLocal : selectReplay M level input index T width sparseLimit U D with
    | none => simp only [hLocal] at h; contradiction
    | some sel =>
      cases sel with
      | leaf paths => simp only [hLocal] at h; cases h
      | join ds children code =>
        simp only [hLocal] at h
        split at h
        · contradiction
        · have hd := (selectReplay_join_bounds M level input index T width sparseLimit U D hLocal).1
          have hEq := Option.some.inj h
          exact (concatPathsWithWork_shape field ds _ _ code hEq).trans_le hd

private theorem visitChildren_records {α β : Type*} (visit : α → Option β × ℕ)
    {as : List α} {bs : List β} (h : (visitChildren visit as).1 = some bs) :
    bs.length = as.length ∧ ∀ b ∈ bs, ∃ a ∈ as, (visit a).1 = some b := by
  induction as generalizing bs with
  | nil =>
    have hs : some ([] : List β) = some bs := h
    cases hs
    simp
  | cons a as ih =>
    unfold visitChildren at h
    cases hVisit : (visit a).1 with
    | none => simp [hVisit] at h
    | some b =>
      simp only [hVisit] at h
      obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hLen, hChild⟩ := ih ht
      refine ⟨by simp [hLen], ?_⟩
      intro res hRes
      rcases List.mem_cons.mp hRes with rfl | hr
      · exact ⟨a, by simp, hVisit⟩
      · obtain ⟨root, hm, hv⟩ := hChild res hr
        exact ⟨root, List.mem_cons_of_mem _ hm, hv⟩

def replayOuterBudget (field vertices roles width sparseLimit localBudget : ℕ) : ℕ :=
  let arity := 2 * roles + 1
  let crossings := max (2 * width) sparseLimit
  localBudget + listedChildrenBudget field vertices arity +
    arity * (replayChildKeyBudget field vertices width crossings + 8 * field) +
    replayConcatBudget field vertices arity width crossings + 12 * field

theorem recoverEntryWithOuterWork_le
    (hSelect : ∀ U D, (select U D).1 = selectReplay M level input index T width sparseLimit U D)
    (localBudget : ℕ) (hLocal : ∀ U D, (select U D).2 ≤ localBudget)
    (fuel : ℕ) (U : Finset V) (D : Finset (Demand V k)) :
    (recoverEntryWithOuterWork field input select fuel U D).2 ≤
      replayVisits (selectedReplayChildren M level input index T width sparseLimit) fuel U D *
        replayOuterBudget field (Fintype.card V) k width sparseLimit localBudget := by
  let next := selectedReplayChildren M level input index T width sparseLimit
  let N := Fintype.card V
  let arity := 2 * k + 1
  let crossings := max (2 * width) sparseLimit
  let B := replayOuterBudget field N k width sparseLimit localBudget
  have hBase : localBudget + 8 * field ≤ B := by
    unfold B replayOuterBudget
    dsimp only
    omega
  induction fuel generalizing U D with
  | zero => simp [recoverEntryWithOuterWork, replayVisits]
  | succ fuel ih =>
    rw [recoverEntryWithOuterWork, hSelect, replayVisits]
    have hHere := hLocal U D
    cases hs : selectReplay M level input index T width sparseLimit U D with
    | none =>
      simp only [selectedReplayChildren, hs, Nat.add_zero, Nat.one_mul]
      exact (Nat.add_le_add_right hHere _).trans hBase
    | some selection =>
      cases selection with
      | leaf paths =>
        simp only [selectedReplayChildren, hs, Nat.add_zero, Nat.one_mul]
        exact (Nat.add_le_add_right hHere _).trans hBase
      | join ds children code =>
        have hp := selectReplay_partition M level input index T width sparseLimit U D hs
        obtain ⟨hd, hc, hcode⟩ := selectReplay_join_bounds M level input index T width sparseLimit U D hs
        have hPartition := (partitionTest_correct U children).mpr hp
        let cs := listedChildrenWithWork field input children
        let keyBudget := replayChildKeyBudget field N width crossings + 8 * field
        let childBudget := listedChildrenBudget field N arity
        let catBudget := replayConcatBudget field N arity width crossings
        let recurse := fun A => recoverEntryWithOuterWork field input select fuel A
          (replayChildKeyWithWork field ds code A).1
        let visit := fun A =>
          ((recurse A).1.map (A, ·), (replayChildKeyWithWork field ds code A).2 + (recurse A).2 + 8 * field)
        let ran := visitChildren visit cs.1
        let recursiveBudget := fun A => replayVisits next fuel A (replayChildKey ds code A) * B
        have hCS : cs.1 = listedChildren input children := listedChildrenWithWork_result field input hp
        have hLength : cs.1.length = children.card := by rw [hCS, listedChildren_length input hp]
        have hList : cs.2 ≤ childBudget := listedChildrenWithWork_le field input children hc
        have hVisit (A : Finset V) : (visit A).2 ≤ keyBudget + recursiveBudget A := by
          have hk := replayChildKeyWithWork_le field ds code A (Finset.card_le_univ A) hd hcode
          change (replayChildKeyWithWork field ds code A).2 ≤ replayChildKeyBudget field N width crossings at hk
          have hRec : (recurse A).2 ≤ recursiveBudget A := by
            unfold recurse recursiveBudget
            rw [replayChildKeyWithWork_result]
            exact ih A (replayChildKey ds code A)
          unfold visit keyBudget
          dsimp only
          omega
        have hRan := visitChildren_work visit cs.1 (fun A => keyBudget + recursiveBudget A) (fun A _ => hVisit A)
        rw [List.sum_map_add] at hRan
        have hSum := List.sum_toFinset recursiveBudget (listedChildren_nodup input children)
        have hKeys := listedChildren_keys input hp
        rw [hKeys, ← Finset.sum_mul] at hSum
        have hSum' : (cs.1.map recursiveBudget).sum =
            (∑ A ∈ children, replayVisits next fuel A (replayChildKey ds code A)) * B := by
          rw [hCS, ← hSum]
        have hSumKey : ((cs.1.map fun _ => keyBudget).sum) ≤ arity * keyBudget := by
          rw [List.map_const', List.sum_replicate_nat, hLength]
          exact Nat.mul_le_mul_right _ hc
        change ran.2 ≤ _ at hRan
        rw [hSum'] at hRan
        simp only [selectedReplayChildren, hs, hPartition, ite_true]
        rw [Nat.add_mul, Nat.one_mul]
        change ((match ran.1 with
          | none => (none, (select U D).2 + cs.2 + ran.2 + 12 * field)
          | some records => (some (concatPathsWithWork field ds cs.1 records code).1,
              (select U D).2 + cs.2 + ran.2 + (concatPathsWithWork field ds cs.1 records code).2 +
                12 * field)) : Run (Option (ReplayPaths V k))).2 ≤ _
        have hB : B = localBudget + childBudget + arity * keyBudget + catBudget + 12 * field := rfl
        change _ ≤ B + (∑ A ∈ children, replayVisits next fuel A (replayChildKey ds code A)) * B
        nth_rw 1 [hB]
        cases hOut : ran.1 with
        | none => dsimp only; omega
        | some records =>
          obtain ⟨hr, hRecords⟩ := visitChildren_records visit hOut
          have hRecLength : records.length ≤ arity := hr.trans_le (hLength.trans_le hc)
          have hCat := concatPathsWithWork_le field N arity width crossings ds cs.1 records code hd hcode
            (hLength.trans_le hc) hRecLength (fun A _ => Finset.card_le_univ A) (by
              intro r hr
              obtain ⟨A, _, hA⟩ := hRecords r hr
              change ((recurse A).1.map (A, ·)) = some r at hA
              obtain ⟨R, hR, hEq⟩ := Option.map_eq_some_iff.mp hA
              have hEqR : (A, R) = r := hEq
              subst r
              refine ⟨Finset.card_le_univ _, ?_⟩
              intro ps hps
              change R = .stored ps at hps
              rw [hps] at hR
              exact recoverEntryWithOuterWork_shape field M level input index T width sparseLimit
                select hSelect fuel A (replayChildKeyWithWork field ds code A).1 hR)
          change (concatPathsWithWork field ds cs.1 records code).2 ≤ catBudget at hCat
          dsimp only
          omega

theorem recoverEntryWithOuterWork_le_vertices
    (hSelect : ∀ U D, (select U D).1 = selectReplay M level input index T width sparseLimit U D)
    (localBudget : ℕ) (hLocal : ∀ U D, (select U D).2 ≤ localBudget)
    (fuel : ℕ) {U : Finset V} (hU : U.Nonempty) (D : Finset (Demand V k)) :
    (recoverEntryWithOuterWork field input select fuel U D).2 ≤
      fuel * U.card * replayOuterBudget field (Fintype.card V) k width sparseLimit localBudget :=
  (recoverEntryWithOuterWork_le field M level input index T width sparseLimit select hSelect localBudget
    hLocal fuel U D).trans (Nat.mul_le_mul_right _ (replayVisits_le _ fuel hU D))

end DSPP.Sparse.EncodedTable
