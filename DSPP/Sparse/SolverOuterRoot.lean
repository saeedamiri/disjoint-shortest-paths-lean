import DSPP.Sparse.SolverOuterRecovery
import DSPP.Logarithmic.PreparedBitScan

namespace DSPP.Sparse.EncodedTable

open Logarithmic Structural

variable {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} {G : Instance V k}

/-- Use the same characteristic word as row insertion. The trie lookup
counts visited nodes on its actual short-circuit path. -/
def rootLookupWithWork (field : ℕ) (index : V ≃ Fin n) (trie : EncodedRowTrie)
    (s t : Fin k → V) : Run Bool :=
  let ds := mapRun field (fun j => ((j, s j, t j), 8 * field)) (List.finRange k)
  let key := keyRun field index Finset.univ ds.1
  let found := trie.lookup key.1
  (found.1, ds.2 + (4 * k + 4) * field + key.2 + found.2 * (8 * field) + 4 * field)

theorem rootLookupWithWork_result (field : ℕ) (index : V ≃ Fin n) (trie : EncodedRowTrie)
    (s t : Fin k → V) :
    (rootLookupWithWork field index trie s t).1 =
      (trie.lookup (key index Finset.univ (rootDemands s t))).1 := by
  simp [rootLookupWithWork, rootDemands]

def rootLookupBudget (field vertices roles : ℕ) : ℕ :=
  (17 * roles + 5) * field + keyBudget field vertices roles roles +
    (vertices + roles * vertices * vertices + 1) * (8 * field) + 4 * field

theorem rootLookupWithWork_le (field : ℕ) (index : V ≃ Fin n) (trie : EncodedRowTrie)
    (s t : Fin k → V) :
    (rootLookupWithWork field index trie s t).2 ≤ rootLookupBudget field n k := by
  let ds := mapRun field (fun j => ((j, s j, t j), 8 * field)) (List.finRange k)
  let encoded := keyRun field index Finset.univ ds.1
  have hD := mapRun_work field (8 * field) (fun j => ((j, s j, t j), 8 * field))
    (List.finRange k) (fun _ _ => le_rfl)
  have hLength : ds.1.length = k := by simp [ds]
  have hKey := keyRun_work field index Finset.univ ds.1 hLength.le
  have hLookup := EncodedRowTrie.lookup_work trie encoded.1
  have hBits : encoded.1.length = n + k * n * n := by
    simp [encoded, key]
  rw [hBits] at hLookup
  have hFind := Nat.mul_le_mul_right (8 * field) hLookup
  rw [List.length_finRange] at hD
  change ds.2 ≤ _ at hD
  change encoded.2 ≤ _ at hKey
  unfold rootLookupWithWork rootLookupBudget
  change ds.2 + (4 * k + 4) * field + encoded.2 + (trie.lookup encoded.1).2 * (8 * field) + 4 * field ≤ _
  calc
    _ ≤ (k * (8 * field + 5 * field) + field) + (4 * k + 4) * field + keyBudget field n k k +
        (n + k * n * n + 1) * (8 * field) + 4 * field := by omega
    _ = _ := by ring

private def rootDemandKeyWithWork (field : ℕ) (s t : Fin k → V) : Run (Finset (Demand V k)) :=
  let ds := mapRun field (fun j => ((j, s j, t j), 8 * field)) (List.finRange k)
  let key := dedupSetRun field (fun a b : Demand V k => (decide (a = b), 8 * field))
    (fun _ _ => rfl) ds.1
  (key.1, ds.2 + key.2 + (4 * k + 4) * field)

omit [Fintype V] in
@[simp] private theorem rootDemandKeyWithWork_result (field : ℕ) (s t : Fin k → V) :
    (rootDemandKeyWithWork field s t).1 = (rootDemands s t).toFinset := by
  simp [rootDemandKeyWithWork, rootDemands]

omit [Fintype V] in
private theorem rootDemandKeyWithWork_le (field : ℕ) (s t : Fin k → V) :
    (rootDemandKeyWithWork field s t).2 ≤ (17 * k + 8) * field + (k + 1) ^ 2 * (14 * field) := by
  let ds := mapRun field (fun j => ((j, s j, t j), 8 * field)) (List.finRange k)
  have hr := mapRun_work field (8 * field) (fun j => ((j, s j, t j), 8 * field)) (List.finRange k)
    (fun _ _ => le_rfl)
  have hk : ds.1.length = k := by simp [ds]
  have hd := dedupSetRun_work field (8 * field)
    (fun a b : Demand V k => (decide (a = b), 8 * field)) (fun _ _ => rfl) ds.1
    (fun _ _ _ _ => le_rfl)
  rw [hk] at hd
  rw [List.length_finRange] at hr
  change ds.2 ≤ _ at hr
  unfold rootDemandKeyWithWork
  calc
    _ ≤ (k * (8 * field + 5 * field) + field) +
        ((k + 1) ^ 2 * (8 * field + 6 * field) + 3 * field) + (4 * k + 4) * field := by
      exact Nat.add_le_add_right (Nat.add_le_add hr hd) _
    _ = _ := by ring

private def rootPathsWithWork (field : ℕ) (s t : Fin k → V) (paths : ReplayPaths V k) :
    Run (Fin k → List V) :=
  let written := Preprocess.preparedRunVector fun i =>
    let rope := paths.read field (i, s i, t i)
    let path := flattenRope field rope.1
    (path.1, rope.2 + path.2 + 8 * field)
  (written.1.get, written.2 + 4 * field)

@[simp] private theorem rootPathsWithWork_result (field : ℕ) (s t : Fin k → V) (paths : ReplayPaths V k) :
    (rootPathsWithWork field s t paths).1 = fun i => paths.witness (i, s i, t i) := by
  funext i
  simp [rootPathsWithWork, ReplayPaths.read_result]

private theorem rootPathsWithWork_le (field vertices width : ℕ)
    (s t : Fin k → V) (paths : ReplayPaths V k)
    (hShape : ∀ ps, paths = .stored ps → ps.length ≤ width)
    (hLen : ∀ i, (paths.witness (i, s i, t i)).length ≤ vertices) :
    (rootPathsWithWork field s t paths).2 ≤
      k * (width * (13 * field) + vertices * (16 * field) + 17 * field) + 4 * field := by
  unfold rootPathsWithWork
  apply Nat.add_le_add_right
  apply Preprocess.preparedRunVector_work
  intro i
  let d : Demand V k := (i, s i, t i)
  let rope := paths.read field d
  have hr := ReplayPaths.read_work field width paths d hShape
  have h := flattenRope_work field rope.1
  rw [ReplayPaths.read_result] at h
  have hv : (paths.witness d).length * (16 * field) ≤ vertices * (16 * field) :=
    Nat.mul_le_mul_right _ (hLen i)
  change rope.2 + (flattenRope field rope.1).2 + 8 * field ≤ _
  change rope.2 ≤ _ at hr
  omega

/-- Run one measured decision sweep, then replay only on a positive
answer. Root lookup, demand-key construction and path materialization
each pay their own measured operations. -/
def readyStageWithWork (field : ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (s t : Fin k → V) (sweep : ℕ → Run EncodedRowTrie)
    (select : Finset V → Finset (Demand V k) → Run (Option (ReplaySelection V k))) :
    Run (Bool × Option (Fin k → List V)) :=
  let fuel := input.vertices.length + 1
  let trie := sweep fuel
  let decision := rootLookupWithWork field index trie.1 s t
  let before := trie.2 + decision.2 + 8 * field
  if decision.1 then
    let key := rootDemandKeyWithWork field s t
    let replay := recoverEntryWithOuterWork field input select fuel Finset.univ key.1
    let cost := before + key.2 + replay.2 + 8 * field
    match replay.1 with
    | none => ((true, none), cost)
    | some paths =>
      let out := rootPathsWithWork field s t paths
      ((true, some out.1), cost + out.2 + 4 * field)
  else ((false, none), before)

theorem readyStageWithWork_result (field : ℕ) (M : CountingMachine) (level : Option ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k) (width sparseLimit : ℕ)
    (s t : Fin k → V) (sweep : ℕ → Run EncodedRowTrie)
    (select : Finset V → Finset (Demand V k) → Run (Option (ReplaySelection V k)))
    (hSweep : ∀ fuel, (sweep fuel).1 = stages M level input index T width sparseLimit fuel)
    (hSelect : ∀ U D, (select U D).1 = selectReplay M level input index T width sparseLimit U D) :
    (readyStageWithWork field input index s t sweep select).1 =
      (decideRoot M level input index T width sparseLimit s t,
        recoverRoot M level input index T width sparseLimit s t) := by
  unfold readyStageWithWork recoverRoot
  dsimp only
  simp only [rootLookupWithWork_result, hSweep, decideRoot, rootDemandKeyWithWork_result]
  split
  · next h =>
    let replay := recoverEntryWithOuterWork field input select (input.vertices.length + 1)
      Finset.univ (rootDemands s t).toFinset
    have hr := recoverEntryWithOuterWork_result field M level input index T width sparseLimit
      select hSelect (input.vertices.length + 1) Finset.univ (rootDemands s t).toFinset
    change replay.1.map ReplayPaths.witness = _ at hr
    rw [← hr]
    cases replay.1 <;> simp [h, rootPathsWithWork_result]
  · next h => simp [h]

def readyStageBudget (field vertices roles width sparseLimit sweep localReplay : ℕ) : ℕ :=
  sweep + rootLookupBudget field vertices roles +
    ((17 * roles + 8) * field + (roles + 1) ^ 2 * (14 * field)) +
    (vertices + 1) * vertices * replayOuterBudget field vertices roles width sparseLimit localReplay +
    (roles * (width * (13 * field) + vertices * (16 * field) + 17 * field) + 4 * field) + 20 * field

theorem readyStageWithWork_le (field : ℕ) (M : CountingMachine) (hM : M.Exact) (level : Option ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k) (width sparseLimit : ℕ)
    (sweep : ℕ → Run EncodedRowTrie)
    (select : Finset V → Finset (Demand V k) → Run (Option (ReplaySelection V k)))
    (hSweep : ∀ fuel, (sweep fuel).1 = stages M level input index T width sparseLimit fuel)
    (hSelect : ∀ U D, (select U D).1 = selectReplay M level input index T width sparseLimit U D)
    (sweepBudget replayBudget : ℕ)
    (hSweepWork : (sweep (input.vertices.length + 1)).2 ≤ sweepBudget)
    (hSelectWork : ∀ U D, (select U D).2 ≤ replayBudget) :
    (readyStageWithWork field input index G.s G.t sweep select).2 ≤
      readyStageBudget field n k width sparseLimit sweepBudget replayBudget := by
  let fuel := input.vertices.length + 1
  let trie := sweep fuel
  let root := rootLookupWithWork field index trie.1 G.s G.t
  let key := rootDemandKeyWithWork field G.s G.t
  let R := recoverEntryWithOuterWork field input select fuel Finset.univ key.1
  have hN := (Fintype.card_congr index).trans (Fintype.card_fin n)
  have hFuel : fuel = n + 1 := by unfold fuel; rw [input.length_vertices, hN]
  have hV : (Finset.univ : Finset V).Nonempty := by
    let j : Fin k := ⟨0, by have := G.two_le_k; omega⟩
    exact ⟨G.s j, Finset.mem_univ _⟩
  have hRoot := rootLookupWithWork_le field index trie.1 G.s G.t
  have hKey := rootDemandKeyWithWork_le field G.s G.t
  have hReplayed := recoverEntryWithOuterWork_le_vertices field M level input index T width sparseLimit
    select hSelect replayBudget hSelectWork fuel hV key.1
  rw [Finset.card_univ, hN] at hReplayed
  have hReplay : R.2 ≤ (n + 1) * n * replayOuterBudget field n k width sparseLimit replayBudget := by
    change R.2 ≤ _ at hReplayed
    exact hReplayed.trans_eq (by rw [hFuel])
  change trie.2 ≤ _ at hSweepWork
  change root.2 ≤ _ at hRoot
  change key.2 ≤ _ at hKey
  unfold readyStageWithWork readyStageBudget
  change ((if root.1 then _ else _) : Run (Bool × Option (Fin k → List V))).2 ≤ _
  split
  · rename_i hTrue
    change ((match R.1 with | none => _ | some _ => _) : Run (Bool × Option (Fin k → List V))).2 ≤ _
    cases hResult : R.1 with
    | none =>
      change trie.2 + root.2 + 8 * field + key.2 + R.2 + 8 * field ≤ _
      omega
    | some paths =>
      have hTest : decideRoot M level input index T width sparseLimit G.s G.t = true := by
        have h := rootLookupWithWork_result field index trie.1 G.s G.t
        change root.1 = _ at h
        rw [hSweep] at h
        exact h.symm.trans hTrue
      have hRec : recoverRoot M level input index T width sparseLimit G.s G.t =
          some (fun i => paths.witness (i, G.s i, G.t i)) := by
        unfold recoverRoot
        rw [ite_eq_left hTest, ← recoverEntryWithOuterWork_result field M level input index T width sparseLimit
          select hSelect fuel Finset.univ (rootDemands G.s G.t).toFinset]
        have he : key.1 = (rootDemands G.s G.t).toFinset := rootDemandKeyWithWork_result field _ _
        rw [← he]
        change ((R.1.map ReplayPaths.witness).map _) = _
        rw [hResult]
        rfl
      have hp := recoverRoot_sound M hM level input index T width sparseLimit hRec
      have hFlat := rootPathsWithWork_le field n width G.s G.t paths
        (fun ps hps => recoverEntryWithOuterWork_shape field M level input index T width sparseLimit
          select hSelect fuel Finset.univ key.1 (hResult.trans (congrArg some hps)))
        (fun i => (hp.1 i).1.2.length_le_card.trans_eq hN)
      change trie.2 + root.2 + 8 * field + key.2 + R.2 + 8 * field +
        (rootPathsWithWork field G.s G.t paths).2 + 4 * field ≤ _
      omega
  · change trie.2 + root.2 + 8 * field ≤ _
    omega

end DSPP.Sparse.EncodedTable
