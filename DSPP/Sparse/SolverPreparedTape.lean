import DSPP.Sparse.SolverBitBudget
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

def JoinCountExecution {c x a : ℕ} (M : CountingMachine) (degree : ℕ)
    (tape : Host.FrIO) (level : Option ℕ) (b : ℕ) (E F : EncodedFactors n k c x a) : Prop :=
  let out := E.observeBitCount M degree level b F
  out.1 = F.endpointQuery.exactValue ∧
    match level with
    | none => out = F.directScan b
    | some j =>
      let f := groupAssignment (M.groups_pos j) E.childLoads
      let Q := PreparedQueries.ofFactors F f b
      let d := F.queryEnvelope (M.groups j) b
      let req := Q.writeRequest M j
      let ans := wd (some (Q.run M j d).value)
      let tapeSteps := preparedBitCharge M j d degree Q
      (groupAssignmentScans (M.groups_pos j) F.childLoads).1 = f.toList ∧
        tape.Within (withIO [] (st req [] [] [])) tapeSteps (withIO [true] (st ans [] [] [])) ∧
        PreparedQueries.readCount ans = some out.1 ∧
        Q.protocolBitSteps M j d + tapeSteps = out.2

/-- The decoder and the concrete grouping tape are the grouped implementation
    of the observed count call. The input writer uses the actual prepared
    factors and the actual unary metadata from that call. The direct branch
    uses the prefix scans of the same encoded factors. This interface is
    shared by the empty condition list in decision and by every probe in
    witness selection. -/
theorem conditionedJoinExecution (M : CountingMachine) (degree : ℕ)
    (tape : Host.FrIO) (hTape : PreparedTapeAgrees M degree tape) (level : Option ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (trie : EncodedRowTrie)
    (ds : List (Demand V k)) (p : CrossingPattern V k) {cs : List (Finset V)} {width limit : ℕ}
    (hNodup : cs.Nodup) (hm : p ∈ CrossingPattern.enumerate ds cs limit) (hc : p.check ds cs width = true)
    (conditions : List (Fin p.length × Id input)) :
    let b := arcIdentifierBits input
    let E := encode input index trie p ds cs
    let F := E.setConditions conditions
    JoinCountExecution M degree tape level b E F := by
  let b := arcIdentifierBits input
  let E := encode input index trie p ds cs
  let F := E.setConditions conditions
  change JoinCountExecution M degree tape level b E F
  unfold JoinCountExecution
  cases level with
  | none => exact ⟨(F.directScan_value b).trans F.endpointQuery.directCount_exact, rfl⟩
  | some j =>
    let f := groupAssignment (M.groups_pos j) E.childLoads
    let Q := PreparedQueries.ofFactors F f b
    let d := F.queryEnvelope (M.groups j) b
    obtain ⟨hValue, hExec⟩ := conditionedPreparedTape M degree tape hTape j input index trie ds p hNodup hm hc conditions
    have hCounts : (Q.plan.countingJoin b F).network.value = F.endpointQuery.exactValue := by
      apply EncodedGroupPlan.value_eq_exactValue
      · exact (Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)
      · intro v
        obtain ⟨l, r, _, hs⟩ := encode_port_endpoints input index trie ∅ p ds hNodup hm hc v
        exact ⟨l, (hs l).mpr (.inl rfl)⟩
    have hExact : (Q.run M j d).value.toNat = F.endpointQuery.exactValue := by
      rw [hValue, hCounts, Int.toNat_natCast]
    refine ⟨hExact, groupAssignmentScans_result _ _, ?_, PreparedQueries.readCount_word _, rfl⟩
    rw [PreparedQueries.writeRequest_eq]
    simpa only [List.append_nil, PreparedQueries.preparedInput, PreparedQueries.networkInput,
      PreparedQueries.ofFactors] using hExec

theorem conditionedPatternExecution_cost (M : CountingMachine) (degree : ℕ) (level : Option ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (trie : EncodedRowTrie)
    (ds : List (Demand V k)) (cs : List (Finset V)) {width sparseLimit arity : ℕ}
    (p : CrossingPattern V k) (hc : cs.length ≤ 2 * k + 1) (hd : ds.length ≤ width)
    (hm : p ∈ CrossingPattern.enumerate ds cs (joinLimit arity width sparseLimit))
    (hCheck : p.check ds cs width = true) (conditions : List (Fin p.length × Id input)) :
    let selected := joinLevel level arity
    let groups := (selected.map M.groups).getD 1
    let E := encode input index trie p ds cs
    patternGraphBitSteps (n := n) (k := k) width (max (2 * width) sparseLimit) groups
        cs.length p.length ds.length +
      (E.observeBitCount M degree selected (arcIdentifierBits input) (E.setConditions conditions)).2 ≤
      conditionedBitTrial M degree level input index width sparseLimit trie ds cs arity p conditions := by
  have hl : joinLimit arity width sparseLimit ≤ max (2 * width) sparseLimit := by
    unfold joinLimit
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hx := (CrossingPattern.mem_enumerate.mp hm).1.trans hl
  unfold conditionedBitTrial
  simp only [hCheck, ↓reduceIte]
  exact Nat.add_le_add_right (patternGraphBitSteps_le trie hc hx hd) _

/-- Every checked invocation of the sparse join evaluator has a realization
    at the budget used by the initial pattern search and the replay prefix
    search. Both searches pass the same factor records to the count runner. -/
def JoinCallsRealized (M : CountingMachine) (degree : ℕ) (tape : Host.FrIO) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {n k : ℕ} {G : Instance V k}
    (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n) (trie : EncodedRowTrie)
    (ds : List (Demand V k)) (cs : List (Finset V)) (width sparseLimit arity : ℕ)
    (p : CrossingPattern V k) (conditions : List (Fin p.length × Id input)),
    cs.Nodup → cs.length ≤ 2 * k + 1 → ds.length ≤ width →
    p ∈ CrossingPattern.enumerate ds cs (joinLimit arity width sparseLimit) →
    p.check ds cs width = true →
      let selected := joinLevel level arity
      let groups := (selected.map M.groups).getD 1
      let E := encode input index trie p ds cs
      let F := E.setConditions conditions
      JoinCountExecution M degree tape selected (arcIdentifierBits input) E F ∧
        patternGraphBitSteps (n := n) (k := k) width (max (2 * width) sparseLimit) groups
            cs.length p.length ds.length + (E.observeBitCount M degree selected (arcIdentifierBits input) F).2 ≤
          conditionedBitTrial M degree level input index width sparseLimit trie ds cs arity p conditions

theorem joinCallsRealized_of_tape (M : CountingMachine) (degree : ℕ) (tape : Host.FrIO)
    (hTape : PreparedTapeAgrees M degree tape) : JoinCallsRealized M degree tape := by
  intro V _ _ n k G level input index trie ds cs width sparseLimit arity p conditions hn hc hd hm hCheck
  exact ⟨conditionedJoinExecution M degree tape hTape (joinLevel level arity) input index trie ds
    p hn hm hCheck conditions,
    conditionedPatternExecution_cost M degree level input index trie ds cs p hc hd hm hCheck conditions⟩

end DSPP.Sparse.EncodedTable
