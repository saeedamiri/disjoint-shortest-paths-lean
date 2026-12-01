import DSPP.Sparse.SolverTraversal
import DSPP.Sparse.SolverRecovery

namespace DSPP.Sparse.EncodedTable

open Instance Logarithmic
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} {G : Instance V k}

/-- Accumulate the work of the calls made before the first failed child. -/
def visitChildren {α β : Type*} (visit : α → Option β × ℕ) : List α → Option (List β) × ℕ
  | [] => (some [], 0)
  | a :: as =>
    let head := visit a
    match head.1 with
    | none => (none, head.2)
    | some b =>
      let tail := visitChildren visit as
      (tail.1.map (b :: ·), head.2 + tail.2)

theorem visitChildren_result {α β : Type*} (visit : α → Option β × ℕ) (as : List α) :
    (visitChildren visit as).1 = as.mapM fun a => (visit a).1 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases hh : (visit a).1 with
    | none => simp [visitChildren, List.mapM_cons, hh]
    | some b =>
      simp only [visitChildren, hh, List.mapM_cons, ih]
      change Option.map (b :: ·) _ = Option.bind _ (some ∘ (b :: ·))
      exact Option.map_eq_bind

theorem visitChildren_work {α β : Type*} (visit : α → Option β × ℕ) (as : List α) (B : α → ℕ)
    (hB : ∀ a ∈ as, (visit a).2 ≤ B a) : (visitChildren visit as).2 ≤ (as.map B).sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have hHead := hB a (by simp)
    have hTail := ih fun b hb => hB b (List.mem_cons_of_mem _ hb)
    cases hh : (visit a).1 <;> simp only [visitChildren, hh, List.map_cons, List.sum_cons] <;> omega

variable (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (T : Comparisons V k) (width sparseLimit : ℕ)

def selectedReplayChildren (_ : ℕ) (U : Finset V) (D : Finset (Demand V k)) :
    Option (Finset (Finset V) × (Finset V → Finset (Demand V k))) :=
  match selectReplay M level input index T width sparseLimit U D with
  | some (.join ds children code) => some (children, replayChildKey ds code)
  | _ => none

/-- Replay the actual short-circuit child traversals with a charge for the
    complete row, split, code and assembly work at each entered cell. -/
def recoverEntryCounted (charge : Finset V → Finset (Demand V k) → ℕ) :
    ℕ → Finset V → Finset (Demand V k) → Option (TableWitness V k) × ℕ
  | 0, _, _ => (none, 0)
  | fuel + 1, U, D =>
    let here := charge U D
    match selectReplay M level input index T width sparseLimit U D with
    | none => (none, here)
    | some (.leaf paths) => (some paths, here)
    | some (.join ds children code) =>
      let cs := listedChildren input children
      let childrenResult := visitChildren (fun A =>
        let out := recoverEntryCounted charge fuel A (replayChildKey ds code A)
        (out.1.map fun W => (A, W), out.2)) cs
      (childrenResult.1.map (fun records => concatReplayPaths ds cs records code), here + childrenResult.2)

theorem recoverEntryCounted_result (charge : Finset V → Finset (Demand V k) → ℕ) (fuel : ℕ) :
    ∀ U D, (recoverEntryCounted M level input index T width sparseLimit charge fuel U D).1 =
      recoverEntry M level input index T width sparseLimit fuel U D := by
  induction fuel with
  | zero => intro U D; rfl
  | succ fuel ih =>
    intro U D
    rw [recoverEntry_step, recoverEntryCounted]
    cases h : selectReplay M level input index T width sparseLimit U D with
    | none => rfl
    | some step =>
      cases step with
      | leaf paths => rfl
      | join ds children code =>
        simp only [Option.bind_some, visitChildren_result, ih, finishReplay]
        exact Option.map_eq_bind

theorem recoverEntryCounted_work (charge : Finset V → Finset (Demand V k) → ℕ) (B fuel : ℕ)
    (hB : ∀ U D, charge U D ≤ B) (U : Finset V) (D : Finset (Demand V k)) :
    (recoverEntryCounted M level input index T width sparseLimit charge fuel U D).2 ≤
      replayVisits (selectedReplayChildren M level input index T width sparseLimit) fuel U D * B := by
  induction fuel generalizing U D with
  | zero => simp [recoverEntryCounted, replayVisits]
  | succ fuel ih =>
    let next := selectedReplayChildren M level input index T width sparseLimit
    rw [recoverEntryCounted, replayVisits]
    cases hs : selectReplay M level input index T width sparseLimit U D with
    | none => simpa [selectedReplayChildren, hs] using hB U D
    | some selection =>
      cases selection with
      | leaf paths => simpa [selectedReplayChildren, hs] using hB U D
      | join ds children code =>
        have hp := selectReplay_partition M level input index T width sparseLimit U D hs
        let cs := listedChildren input children
        let work := fun A => replayVisits next fuel A (replayChildKey ds code A) * B
        let visit := fun A =>
          let out := recoverEntryCounted M level input index T width sparseLimit charge fuel A (replayChildKey ds code A)
          (out.1.map fun W => (A, W), out.2)
        have hWork := visitChildren_work visit cs work (fun A _ => ih A (replayChildKey ds code A))
        have hSum := List.sum_toFinset work (listedChildren_nodup input children)
        have hKeys := listedChildren_keys input hp
        change cs.toFinset = children at hKeys
        rw [hKeys, ← Finset.sum_mul] at hSum
        have hPartition := (partitionTest_correct U children).mpr hp
        simp only [selectedReplayChildren, hs, hPartition, ite_true]
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add (hB U D) (hWork.trans_eq hSum.symm)

theorem recoverEntryCounted_work_le (charge : Finset V → Finset (Demand V k) → ℕ) (B fuel : ℕ)
    (hB : ∀ U D, charge U D ≤ B) {U : Finset V} (hU : U.Nonempty) (D : Finset (Demand V k)) :
    (recoverEntryCounted M level input index T width sparseLimit charge fuel U D).2 ≤ fuel * U.card * B :=
  (recoverEntryCounted_work M level input index T width sparseLimit charge B fuel hB U D).trans
    (Nat.mul_le_mul_right _ (replayVisits_le _ fuel hU D))

end DSPP.Sparse.EncodedTable
