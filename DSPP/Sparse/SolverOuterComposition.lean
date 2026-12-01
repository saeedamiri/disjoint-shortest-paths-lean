import DSPP.Sparse.SolverOuterDriver
import DSPP.Sparse.SolverOuterJoin
import DSPP.Sparse.SolverOuterRoot
import DSPP.Sparse.SolverStructuralPower

namespace DSPP.Sparse.EncodedTable

open Logarithmic Structural CrossingPattern

variable {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} {G : Instance V k}

variable (field : ℕ) (M : CountingMachine) (degree : ℕ) (level : Option ℕ)
  (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k) (width sparseLimit : ℕ)

def measuredSweep : ℕ → Run EncodedRowTrie :=
  stagesRun field input index T width
    (entryWithWork field (measuredTryJoin field M degree level input index width sparseLimit))

theorem measuredSweep_result (size : ℕ) :
    (measuredSweep field M degree level input index T width sparseLimit size).1 =
      stages M level input index T width sparseLimit size := by
  unfold measuredSweep
  apply stagesRun_result_ordered M level field input index T width sparseLimit
  intro trie U ds
  apply entryWithWork_result
  intro cs hcs _
  exact measuredTryJoin_result field M degree level input index width sparseLimit trie ds
    (orderedSplitPartition input T hcs)

def measuredSelect : Finset V → Finset (Demand V k) → Run (Option (ReplaySelection V k)) :=
  selectReplayWithWork field input T width
    (measuredSweep field M degree level input index T width sparseLimit)
    (measuredTryJoin field M degree level input index width sparseLimit)
    (measuredTraceJoin field M degree level input index width sparseLimit)

theorem measuredSelect_result (U : Finset V) (D : Finset (Demand V k)) :
    (measuredSelect field M degree level input index T width sparseLimit U D).1 =
      selectReplay M level input index T width sparseLimit U D := by
  unfold measuredSelect
  apply selectReplayWithWork_result field M level input index T width sparseLimit
  · exact measuredSweep_result field M degree level input index T width sparseLimit U.card
  · intro ds cs hcs _
    exact measuredTryJoin_result field M degree level input index width sparseLimit _ ds
      (orderedSplitPartition input T hcs)
  · intro ds cs hcs _
    exact measuredTraceJoin_result field M degree level input index width sparseLimit _ ds
      (orderedSplitPartition input T hcs)

def measuredReadyStage (s t : Fin k → V) : Run (Bool × Option (Fin k → List V)) :=
  readyStageWithWork field input index s t (measuredSweep field M degree level input index T width sparseLimit)
    (measuredSelect field M degree level input index T width sparseLimit)

theorem measuredReadyStage_result (s t : Fin k → V) :
    (measuredReadyStage field M degree level input index T width sparseLimit s t).1 =
      (decideRoot M level input index T width sparseLimit s t,
        recoverRoot M level input index T width sparseLimit s t) :=
  readyStageWithWork_result field M level input index T width sparseLimit s t _ _
    (measuredSweep_result field M degree level input index T width sparseLimit)
    (measuredSelect_result field M degree level input index T width sparseLimit)

def measuredSweepBudget (field vertices roles width sparseLimit trialCap : ℕ) : ℕ :=
  stagesBudget field vertices roles width (vertices + 1)
    (entryBudget field vertices roles width (measuredTryJoinBudget field vertices roles width sparseLimit trialCap))

def measuredSelectBudget (field vertices roles width sparseLimit trialCap : ℕ) : ℕ :=
  selectReplayBudget field vertices roles width (measuredSweepBudget field vertices roles width sparseLimit trialCap)
    (measuredTryJoinBudget field vertices roles width sparseLimit trialCap)
    (measuredTraceJoinBudget field vertices roles width sparseLimit trialCap
      ((vertices ^ 2 * max (2 * width) sparseLimit + 1) * (trialCap + 1)))

def measuredReadyBudget (field vertices roles width sparseLimit trialCap : ℕ) : ℕ :=
  readyStageBudget field vertices roles width sparseLimit
    (measuredSweepBudget field vertices roles width sparseLimit trialCap)
    (measuredSelectBudget field vertices roles width sparseLimit trialCap)

theorem measuredSweep_le [NeZero k] (e : ℕ → ℝ) (R : ℝ)
    (C₀ C₁ preparation : ℕ) (hM : M.Counted e R C₀ C₁) (hR : 0 ≤ R)
    (hPreparation : max 28 (4 * C₁) ≤ preparation) (hn : 0 < n)
    (size : ℕ) (hSize : size ≤ n + 1) :
    let W := solverWidth k
    let S := solverCrossings k
    let L := selectedLevel M k
    let B := roundedBitBudget M R n k C₀ C₁ degree preparation
    (measuredSweep field M degree L input index T W S size).2 ≤ measuredSweepBudget field n k W S B := by
  let W := solverWidth k
  let S := solverCrossings k
  let L := selectedLevel M k
  let B := roundedBitBudget M R n k C₀ C₁ degree preparation
  let J := measuredTryJoinBudget field n k W S B
  let E := entryBudget field n k W J
  have hN := (Fintype.card_congr index).trans (Fintype.card_fin n)
  have hPrefix := bitPatternChargeBound M e R C₀ C₁ degree preparation hM hR hPreparation hn input index T
  let tryRun := measuredTryJoin field M degree L input index W S
  let entry := entryWithWork field tryRun
  have hEntry (size' : ℕ) (hs : size' < size) (U : Finset V)
      (hU : U ∈ orderedCells input T) (_hCard : U.card = size')
      (ds : List (Demand V k)) (hDs : ds ∈ demandLists input W U) :
      (entry (stages M L input index T W S size') U (orderedSplits input T U) ds).2 ≤ E := by
    let trie := stages M L input index T W S size'
    have hd := (demandLists_spec input hDs).2.1
    have hStage : size' < input.vertices.length + 1 := by rw [input.length_vertices, hN]; omega
    have hJoin (cs : Finset (Finset V)) (hc : cs ∈ orderedSplits input T U) (ha : cs.card ≤ 2 * k + 1) :
        (tryRun trie U ds cs).2 ≤ J := by
      have hTrial := hPrefix size' hStage U ((mem_orderedCells input T U).mp hU) ds hDs cs hc ha
      have h := measuredTryJoin_le field M degree L input index W S trie ds
        (orderedSplitPartition input T hc) ha hd B hTrial
      rw [hN] at h
      exact h
    have h := entryWithWork_le field input T tryRun trie U ds W hd J hJoin
    rw [hN] at h
    exact h
  have hResult := stagesRun_work_native M L field input index T W S entry
    (fun trie U ds => entryWithWork_result field M L input index W S tryRun trie U ds _
      (fun cs hcs _ => measuredTryJoin_result field M degree L input index W S trie ds
        (orderedSplitPartition input T hcs))) size E hEntry
  unfold measuredSweepBudget
  refine hResult.trans ?_
  unfold stagesBudget
  gcongr

theorem measuredSelect_le [NeZero k] (e : ℕ → ℝ) (R : ℝ)
    (C₀ C₁ preparation : ℕ) (hM : M.Counted e R C₀ C₁) (hR : 0 ≤ R)
    (hPreparation : max 28 (4 * C₁) ≤ preparation) (hn : 0 < n)
    (U : Finset V) (D : Finset (Demand V k)) :
    let W := solverWidth k
    let S := solverCrossings k
    let L := selectedLevel M k
    let B := roundedBitBudget M R n k C₀ C₁ degree preparation
    (measuredSelect field M degree L input index T W S U D).2 ≤ measuredSelectBudget field n k W S B := by
  let W := solverWidth k
  let S := solverCrossings k
  let L := selectedLevel M k
  let B := roundedBitBudget M R n k C₀ C₁ degree preparation
  let sweep := measuredSweep field M degree L input index T W S
  let tryRun := measuredTryJoin field M degree L input index W S
  let traceRun := measuredTraceJoin field M degree L input index W S
  let trie := stages M L input index T W S U.card
  let P := (n ^ 2 * max (2 * W) S + 1) * (B + 1)
  have hN := (Fintype.card_congr index).trans (Fintype.card_fin n)
  have hSize : U.card ≤ n := (Finset.card_le_univ U).trans_eq hN
  have hSweep := measuredSweep_le field M degree input index T e R C₀ C₁ preparation hM hR hPreparation hn
    U.card (hSize.trans (Nat.le_succ n))
  have hTrie : (sweep U.card).1 = trie := measuredSweep_result field M degree L input index T W S U.card
  have hTry (ds : List (Demand V k)) (hd : ds ∈ demandLists input W U)
      (children : Finset (Finset V)) (hc : children ∈ orderedSplits input T U) (ha : children.card ≤ 2 * k + 1) :
      ∀ p ∈ CrossingPattern.enumerate ds (listedChildren input children) (joinLimit children.card W S),
        bitTrial M degree L input index W S trie U ds children p ≤ B := by
    intro p hp
    rw [bitTrial_eq_conditioned]
    exact conditionedBitTrial_le_budget M e R C₀ C₁ degree preparation hM hR hPreparation hn
      input index T U.card_le_univ U ds hd children hc ha p hp [] (by simp)
  have hTest (ds : List (Demand V k)) (hd : ds ∈ demandLists input W U)
      (children : Finset (Finset V)) (hc : children ∈ orderedSplits input T U) (ha : children.card ≤ 2 * k + 1) :
      (tryRun (sweep U.card).1 U ds children).2 ≤ measuredTryJoinBudget field n k W S B := by
    rw [hTrie]
    have h := measuredTryJoin_le field M degree L input index W S trie ds
      (orderedSplitPartition input T hc) ha (demandLists_spec input hd).2.1 B (hTry ds hd children hc ha)
    rw [hN] at h
    exact h
  have hTrace (ds : List (Demand V k)) (hd : ds ∈ demandLists input W U)
      (children : Finset (Finset V)) (hc : children ∈ orderedSplits input T U) (ha : children.card ≤ 2 * k + 1) :
      (traceRun (sweep U.card).1 U ds children).2 ≤ measuredTraceJoinBudget field n k W S B P := by
    rw [hTrie]
    have h := measuredTraceJoin_le field M degree L input index W S trie ds
      (orderedSplitPartition input T hc) ha (demandLists_spec input hd).2.1 B P
      (hTry ds hd children hc ha)
      (fun p hp ht => observedPrefix_le M e R C₀ C₁ degree preparation hM hR hPreparation hn
        input index T U.card_le_univ U ds hd children hc ha p hp ht)
    rw [hN] at h
    exact h
  have h := selectReplayWithWork_le field input T W sweep tryRun traceRun U D _ _ _ hSweep hTest hTrace
  rw [hN] at h
  exact h

theorem measuredReadyStage_le [NeZero k] (e : ℕ → ℝ) (R : ℝ)
    (C₀ C₁ preparation : ℕ) (hM : M.Counted e R C₀ C₁) (hExact : M.Exact) (hR : 0 ≤ R)
    (hPreparation : max 28 (4 * C₁) ≤ preparation) (hn : 0 < n) :
    let W := solverWidth k
    let S := solverCrossings k
    let L := selectedLevel M k
    let B := roundedBitBudget M R n k C₀ C₁ degree preparation
    (measuredReadyStage field M degree L input index T W S G.s G.t).2 ≤ measuredReadyBudget field n k W S B := by
  let W := solverWidth k
  let S := solverCrossings k
  let L := selectedLevel M k
  have hN := (Fintype.card_congr index).trans (Fintype.card_fin n)
  have hSize : input.vertices.length + 1 ≤ n + 1 := by rw [input.length_vertices, hN]
  exact readyStageWithWork_le field M hExact L input index T W S _ _
    (measuredSweep_result field M degree L input index T W S)
    (measuredSelect_result field M degree L input index T W S) _ _
    (measuredSweep_le field M degree input index T e R C₀ C₁ preparation hM hR hPreparation hn _ hSize)
    (measuredSelect_le field M degree input index T e R C₀ C₁ preparation hM hR hPreparation hn)

end DSPP.Sparse.EncodedTable
