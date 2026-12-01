import DSPP.Sparse.SolverBitTrials
import DSPP.Sparse.SolverConcrete

namespace DSPP.Sparse.EncodedTable

open Instance Logarithmic CrossingPattern
open Groundwork Groundwork.TM CountingProvider CountingAdapter

variable {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} {G : Instance V k}

theorem preparedSetup_covers (trie : EncodedRowTrie) {width limit groups c x parents : ℕ}
    (hc : c ≤ 2 * k + 1) (hx : x ≤ limit) (hd : parents ≤ width) :
    graphPreparationWork n c x (n ^ 2) parents 1 (n * n + 1) + groups * c +
        PreparedQueries.planWork c x groups x + CountingProvider.positiveKeysPreparation trie ≤
      bitPatternSetup (n := n) (k := k) width limit groups trie :=
  graphWork_le_setup trie hc hx hd ((CountingProvider.positiveKeysPreparation_le trie).trans
    (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (Nat.le_succ _) 2)))

/-- Every checked pattern and every conditioned prefix uses the same
    prepared-tape interface and returns the signed count used by the driver. -/
theorem conditionedPreparedTape (M : CountingMachine) (degree : ℕ) (tape : Host.FrIO)
    (hTape : PreparedTapeAgrees M degree tape) (j : ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (trie : EncodedRowTrie)
    (ds : List (Demand V k)) (p : CrossingPattern V k) {cs : List (Finset V)} {width limit : ℕ}
    (hNodup : cs.Nodup) (hm : p ∈ CrossingPattern.enumerate ds cs limit) (hc : p.check ds cs width = true)
    (conditions : List (Fin p.length × Id input)) :
    let b := arcIdentifierBits input
    let E := encode input index trie p ds cs
    let F := E.setConditions conditions
    let f := groupAssignment (M.groups_pos j) E.childLoads
    let Q := PreparedQueries.ofFactors F f b
    let d := F.queryEnvelope (M.groups j) b
    let N := (Q.plan.countingJoin b F).network
    let I := CountingMachineInput.ofNetwork j Q.budget 1 N
    let out := Q.run M j d
    out.value = N.value ∧
      tape.Within (withIO [] (st (wd (CountingProvider.encode Q, groupingInputOn (M.level j) I) ++ []) [] [] []))
        (preparedBitCharge M j d degree Q)
        (withIO [true] (st (wd (some out.value : Option ℤ) ++ []) [] [] [])) := by
  let b := arcIdentifierBits input
  let E := encode input index trie p ds cs
  let F := E.setConditions conditions
  let f := groupAssignment (M.groups_pos j) E.childLoads
  let Q := PreparedQueries.ofFactors F f b
  let d := F.queryEnvelope (M.groups j) b
  have hFit : Q.plan.Fits F d := F.queryEnvelope_fits f b
  have hb : b ≤ d := by unfold d EncodedFactors.queryEnvelope; omega
  have hValid := (conditioned_network_bounds M j input index trie ds p hNodup hm hc conditions).1
  exact hTape j d Q hFit hb hValid

end DSPP.Sparse.EncodedTable
