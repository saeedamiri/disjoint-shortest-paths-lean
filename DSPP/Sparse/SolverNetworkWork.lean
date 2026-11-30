import DSPP.Sparse.SolverJoin

namespace DSPP.Sparse

open scoped BigOperators

namespace CountingNetwork

variable {g P B : ℕ} (N : CountingNetwork g)

theorem capacity_le (hv : N.Valid P B) {i j : Fin g} (hne : i ≠ j) : N.capacity i j ≤ P :=
  (Finset.single_le_sum (fun t _ => Nat.zero_le (N.capacity i t))
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)).trans (hv.capacityBound i)

private theorem settingLen_of_legal {i : Fin g} {w : List Bool}
    (h : (decide (w.length = N.length i) && N.legal i w) = true) : w.length = N.length i :=
  by
    rw [Bool.and_eq_true] at h
    exact of_decide_eq_true h.1

theorem queryPayload_le (hv : N.Valid P B) (q : CountingQuery g) (hq : (N.answer q).isSome = true) :
    EncodedGroupPlan.queryPayload q ≤ 2 * P := by
  cases q with
  | member i w =>
    simp only [answer] at hq
    split at hq
    next h =>
      change w.length ≤ 2 * P
      rw [h]
      have := hv.lengthBound i
      omega
    next => contradiction
  | weight i w =>
    simp only [answer] at hq
    split at hq
    next h =>
      change w.length ≤ 2 * P
      rw [settingLen_of_legal N h]
      have := hv.lengthBound i
      omega
    next => contradiction
  | interaction i j w v =>
    simp only [answer] at hq
    split at hq
    next h =>
      change w.length + v.length ≤ 2 * P
      rw [settingLen_of_legal N h.2.1, settingLen_of_legal N h.2.2]
      have hi := hv.lengthBound i
      have hj := hv.lengthBound j
      omega
    next => contradiction
  | factor i j w v =>
    simp only [answer] at hq
    split at hq
    next h =>
      change w.length + v.length ≤ 2 * P
      rw [settingLen_of_legal N h.2.1, h.2.2]
      have hi := hv.lengthBound i
      have hj := N.capacity_le hv h.1
      omega
    next => contradiction

end CountingNetwork

namespace EncodedGroupPlan

theorem wireIndices_le {g : ℕ} (w : CountingQuery.Wire) {q : CountingQuery g}
    (hd : CountingQuery.decode w = some q) : wireIndices w ≤ 2 * (g + 1) := by
  rcases w with ⟨i, w⟩ | (⟨i, w⟩ | (⟨⟨i, j⟩, w, v⟩ | ⟨⟨i, j⟩, w, v⟩))
  · by_cases hi : i < g
    · have h := Nat.log2_le_self i
      simp only [wireIndices, indexBits]
      omega
    · simp [CountingQuery.decode, hi] at hd
  · by_cases hi : i < g
    · have h := Nat.log2_le_self i
      simp only [wireIndices, indexBits]
      omega
    · simp [CountingQuery.decode, hi] at hd
  · by_cases hij : i < g ∧ j < g
    · have hi := Nat.log2_le_self i
      have hj := Nat.log2_le_self j
      simp only [wireIndices, indexBits]
      omega
    · simp [CountingQuery.decode, hij] at hd
  · by_cases hij : i < g ∧ j < g
    · have hi := Nat.log2_le_self i
      have hj := Nat.log2_le_self j
      simp only [wireIndices, indexBits]
      omega
    · simp [CountingQuery.decode, hij] at hd

def pricedQueryBound (groups budget dimensions width : ℕ) : ℕ :=
  5 + 2 * budget + 4 * (groups + 1) +
    queryUnitBound dimensions width (2 * budget) *
      (4 * (dimensions + width + 2 * budget + 2 * (groups + 1) + 1) ^ 2)

theorem pricedQueryBound_pos (groups budget dimensions width : ℕ) :
    1 ≤ pricedQueryBound groups budget dimensions width := by unfold pricedQueryBound; omega

theorem wireQueryAnswer_work_valid {n k c x a g b P B : ℕ} {E : EncodedFactors n k c x a}
    {Q : EncodedGroupPlan c x g} (hFit : Q.Fits E b) (width : ℕ)
    (hValid : (Q.countingJoin width E).network.Valid P B) (w : CountingQuery.Wire)
    (hAns : ((Q.countingJoin width E).network.wireAnswer w).isSome = true) :
    (Q.wireQueryAnswer E width b w).2 ≤ pricedQueryBound g P b width := by
  let N := (Q.countingJoin width E).network
  have hDecode : ∃ q : CountingQuery g, CountingQuery.decode w = some q ∧ (N.answer q).isSome = true := by
    change ((CountingQuery.decode w).bind N.answer).isSome = true at hAns
    cases h : CountingQuery.decode (g := g) w with
    | none => simp [h] at hAns
    | some q => exact ⟨q, rfl, by simpa [h] using hAns⟩
  obtain ⟨q, hd, hq⟩ := hDecode
  have hPayload : wirePayload w ≤ 2 * P := (decode_payload hd) ▸ N.queryPayload_le hValid q hq
  have hIndices := wireIndices_le w hd
  have hHeader : headerWork g w ≤ 5 + 2 * P + 4 * (g + 1) := by
    have hg := Nat.log2_le_self g
    unfold headerWork indexBits
    omega
  have hUnit : queryUnitBound b width (wirePayload w) ≤ queryUnitBound b width (2 * P) := by
    unfold queryUnitBound
    gcongr
    exact nodeWork_mono le_rfl hPayload
  have hBit : recordBitWork b width w ≤ 4 * (b + width + 2 * P + 2 * (g + 1) + 1) ^ 2 := by
    unfold recordBitWork
    gcongr
  exact (wireQueryAnswer_work hFit width w).trans (Nat.add_le_add hHeader (Nat.mul_le_mul hUnit hBit))

end EncodedGroupPlan

namespace PreparedQueries

theorem counted_run_bounds {n k c x a : ℕ} (M : CountingMachine) (j : ℕ)
    (e : ℕ → ℝ) (R : ℝ) (C₀ C₁ degree : ℕ) (hM : M.Counted e R C₀ C₁ degree)
    (Q : PreparedQueries n k c x a (M.groups j)) (b encodingBits : ℕ) (hf : Q.plan.Fits Q.factors b)
    (hv : (Q.plan.countingJoin Q.width Q.factors).network.Valid Q.budget 1) :
    let N := (Q.plan.countingJoin Q.width Q.factors).network
    let K := M.level j
    let g := M.groups j
    let P := Q.budget
    let price := EncodedGroupPlan.pricedQueryBound g P b Q.width
    let lam := CountingMachine.labelBits K g P N.totalCapacity
    let outWidth := CountingMachine.cliqueBits K g P 1
    let clique := CountingMachine.cliqueBound (e j) K C₀ lam outWidth
    let out := Q.run M j b
    (out.operations : ℝ) ≤ ((K : ℝ) ^ g + clique * (2 : ℝ) ^ (2 * (g : ℝ) * P / K) * price) *
      ((g : ℝ) * (P + 1)) ^ C₁ ∧
    (out.stateSize : ℝ) ≤ clique + ((g : ℝ) * (P + 1) + (2 * K).size + 1) ^ C₁ ∧
    out.bitSteps ≤ degree * (out.operations + 1) *
      ((CountingMachineInput.ofNetwork j P 1 N).bits + encodingBits + price + out.stateSize + 1) ^ degree := by
  let g := M.groups j
  let N := (Q.plan.countingJoin Q.width Q.factors).network
  let price := EncodedGroupPlan.pricedQueryBound g Q.budget b Q.width
  exact hM.work j Q.budget 1 price encodingBits N (Q.wire b) hv (Q.wire_value b)
    (EncodedGroupPlan.pricedQueryBound_pos _ _ _ _)
    (fun w hw => EncodedGroupPlan.wireQueryAnswer_work_valid hf Q.width hv w hw)

end PreparedQueries

namespace EncodedTable

open Instance Logarithmic CrossingPattern

variable {V : Type*} [Fintype V] [DecidableEq V] {n k g : ℕ} {G : Instance V k}

theorem pattern_network_bounds (input : TableInput G) (index : V ≃ Fin n) (trie : EncodedRowTrie)
    (ds : List (Demand V k)) (p : CrossingPattern V k) {cs : List (Finset V)} {width limit : ℕ}
    (hg : 0 < g) (hn : cs.Nodup) (hm : p ∈ CrossingPattern.enumerate ds cs limit)
    (hc : p.check ds cs width = true) :
    let b := arcIdentifierBits input
    let F := encode input index trie p ds cs
    let f := groupAssignment hg F.childLoads
    let Q := PreparedQueries.ofFactors F f b
    let N := (Q.plan.countingJoin b F).network
    N.Valid Q.budget 1 ∧ g * Q.budget ≤ g + b * (2 * limit + g * (2 * width)) ∧
      N.totalCapacity ≤ 2 * limit * b := by
  let F := encode input index trie p ds cs
  let b := arcIdentifierBits input
  let f := groupAssignment hg F.childLoads
  let Q := PreparedQueries.ofFactors F f b
  have hPorts (v : Fin p.length) : ∃ l r : Fin cs.length,
      ∀ t : Fin cs.length, v ∈ (F.children.get t).ports ↔ t = l ∨ t = r := by
    obtain ⟨l, r, _, hs⟩ := encode_port_endpoints input index trie ∅ p ds hn hm hc v
    exact ⟨l, r, hs⟩
  have hTotal : (List.ofFn F.childLoads).sum ≤ 2 * limit := by
    have h := (query_port_bounds input ∅ p ds hn hm hc).2
    unfold EndpointQuery.totalPorts at h
    rw [← List.ofFn_eq_map] at h
    change (List.ofFn fun i : Fin cs.length => (F.children.get i).ports.length).sum ≤ _
    simpa only [CrossingPattern.query, F, encode, Vector.get_ofFn] using h
  have hMax : ∀ t, F.childLoads t ≤ 2 * width := by
    intro t
    simpa [CrossingPattern.query, F, EncodedFactors.childLoads, encode] using
      (query_port_bounds input ∅ p ds hn hm hc).1 t
  refine ⟨Q.network_valid f rfl hPorts, ?_, ?_⟩
  · exact (PreparedQueries.grouped_budget_mass F hg b (2 * width) hMax).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left b (Nat.add_le_add_right hTotal _)) _)
  · exact (PreparedQueries.grouped_totalCapacity F hg b hPorts).trans (Nat.mul_le_mul_right b hTotal)

end EncodedTable
end DSPP.Sparse
