import DSPP.Sparse.SolverJoinCharge
import DSPP.Sparse.SolverReplay

set_option maxRecDepth 2000

namespace DSPP.Sparse

theorem EncodedGroupPlan.pricedQueryBound_le_power {g P d b : ℕ}
    (hg : g ≤ d) (hP : P ≤ (d + 1) ^ 2) (hb : b ≤ d) :
    pricedQueryBound g P d b ≤ 1000000 * (d + 1) ^ 14 := by
  let X := (d + 1) ^ 2
  have hX : 0 < X := by unfold X; positivity
  have hd : d ≤ X := by unfold X; nlinarith
  have hMono : pricedQueryBound g P d b ≤ pricedQueryBound X X X X := by
    have hg' := hg.trans hd
    have hb' := hb.trans hd
    unfold pricedQueryBound queryUnitBound nodeWork separatorWork EncodedFactors.childWorkBound
      EncodedFactors.childRecordWork EncodedFactors.keyWork
    dsimp only
    gcongr
  have hpow (i : ℕ) (hi : i ≤ 7) : X ^ i ≤ X ^ 7 := Nat.pow_le_pow_right hX hi
  have h₀ : 1 ≤ X ^ 7 := Nat.one_le_pow _ _ hX
  have h₁ : X ≤ X ^ 7 := by simpa using hpow 1 (by decide)
  have h₂ := hpow 2 (by decide)
  have h₃ := hpow 3 (by decide)
  have h₄ := hpow 4 (by decide)
  have h₅ := hpow 5 (by decide)
  have h₆ := hpow 6 (by decide)
  have hEval : pricedQueryBound X X X X ≤ 1000000 * X ^ 7 := by
    unfold pricedQueryBound queryUnitBound nodeWork separatorWork EncodedFactors.childWorkBound
      EncodedFactors.childRecordWork EncodedFactors.keyWork
    nlinarith only [h₀, h₁, h₂, h₃, h₄, h₅, h₆]
  exact hMono.trans (hEval.trans_eq (by unfold X; rw [← pow_mul]))

namespace EncodedFactors

variable {n k c x a : ℕ}

def setConditions (F : EncodedFactors n k c x a) (conditions : List (Fin x × Fin a)) :
    EncodedFactors n k c x a := { F with conditions := conditions }

/-- Observe the operations of the same grouped run used by `patternCounter`.
    The direct case charges the child scans at each completed prefix. -/
def observeCount (M : CountingMachine) (level : Option ℕ) (b : ℕ)
    (base F : EncodedFactors n k c x a) : ℕ × ℕ :=
  match level with
  | none => (F.endpointQuery.directCount, F.directAssignmentWork)
  | some j =>
    let f := groupAssignment (M.groups_pos j) base.childLoads
    let Q := PreparedQueries.ofFactors F f b
    let result := Q.run M j (F.queryEnvelope (M.groups j) b)
    (result.value.toNat, result.operations)

theorem observeCount_result (M : CountingMachine) (level : Option ℕ) (b : ℕ)
    (base F : EncodedFactors n k c x a) : (base.observeCount M level b F).1 =
      EncodedTable.patternCounter M level b base F := by
  cases level <;> rfl

theorem directUnitCharge_le (d : ℕ) : 1 + d * childWorkBound d d d d d d ≤ 256 * (d + 1) ^ 5 := by
  let D := d + 1
  have hD : 0 < D := by unfold D; omega
  have hPow (i : ℕ) (h : i ≤ 5) : D ^ i ≤ D ^ 5 := Nat.pow_le_pow_right hD h
  have h₀ : 1 ≤ D ^ 5 := Nat.one_le_pow _ _ hD
  have h₁ : D ≤ D ^ 5 := by simpa using hPow 1 (by decide)
  have h₂ := hPow 2 (by decide)
  have h₃ := hPow 3 (by decide)
  have h₄ := hPow 4 (by decide)
  calc
    _ ≤ 1 + D * childWorkBound D D D D D D := by
      unfold childWorkBound childRecordWork keyWork
      dsimp only
      have h : d ≤ D := by unfold D; omega
      gcongr
    _ ≤ _ := by
      change 1 + D * childWorkBound D D D D D D ≤ 256 * D ^ 5
      unfold childWorkBound childRecordWork keyWork
      nlinarith only [h₀, h₁, h₂, h₃, h₄]

open DSPP.Logarithmic in
/-- Charge the operations of every conditioned count that the prefix search
    actually tries, retaining the original factor records between attempts. -/
def selectValuesPriced (counter : EncodedFactors n k c x a → ℕ × ℕ) (base : EncodedFactors n k c x a) :
    List (Fin x × Fin a) → List (Fin x) → Option (List (Fin a)) × ℕ
  | conditions, [] =>
    let out := counter (base.setConditions conditions)
    (if 0 < out.1 then some [] else none, out.2 + 1)
  | conditions, j :: js =>
    let probe := fun v =>
      let out := counter (base.setConditions (conditions ++ [(j, v)]))
      (if 0 < out.1 then some v else none, out.2)
    let found := countedSearch probe (List.finRange a)
    match found.1 with
    | none => (none, found.2)
    | some v =>
      let rest := selectValuesPriced counter base (conditions ++ [(j, v)]) js
      (rest.1.map (v :: ·), found.2 + rest.2)

open DSPP.Logarithmic in
theorem selectValuesPriced_result (counter : EncodedFactors n k c x a → ℕ × ℕ) (base : EncodedFactors n k c x a)
    (conditions : List (Fin x × Fin a)) (js : List (Fin x)) :
    (selectValuesPriced counter base conditions js).1 =
      (base.setConditions conditions).selectValues (fun F => (counter F).1) js := by
  induction js generalizing conditions with
  | nil => rfl
  | cons j js ih =>
    let p : Fin a → Bool := fun v => decide (0 < (counter (base.setConditions (conditions ++ [(j, v)]))).1)
    let probe : Fin a → Option (Fin a) × ℕ := fun v =>
      let out := counter (base.setConditions (conditions ++ [(j, v)]))
      (if 0 < out.1 then some v else none, out.2)
    let found := countedSearch probe (List.finRange a)
    have hGuard : (fun v => (probe v).1) = Option.guard p := by
      funext v
      simp [probe, Option.guard, p]
    have hFind : found.1 = (List.finRange a).find? p := by
      unfold found
      rw [countedSearch_result, hGuard, List.findSome?_guard]
    have hFixed (v : Fin a) : (base.setConditions conditions).fix j v =
        base.setConditions (conditions ++ [(j, v)]) := rfl
    rw [selectValuesPriced, selectValues]
    simp only [hFixed]
    change (match found.1 with
      | none => (none, found.2)
      | some v =>
        let rest := selectValuesPriced counter base (conditions ++ [(j, v)]) js
        (rest.1.map (v :: ·), found.2 + rest.2)).1 =
      ((List.finRange a).find? p).bind (fun v =>
        ((base.setConditions (conditions ++ [(j, v)])).selectValues (fun F => (counter F).1) js).bind
          (fun rest => some (v :: rest)))
    rw [← hFind]
    cases h : found.1 with
    | none => rfl
    | some v =>
      rw [Option.bind_some]
      change Option.map (v :: ·) (selectValuesPriced counter base (conditions ++ [(j, v)]) js).1 = _
      rw [ih]
      exact Option.map_eq_bind

open DSPP.Logarithmic in
theorem selectValuesPriced_work (counter : EncodedFactors n k c x a → ℕ × ℕ) (base : EncodedFactors n k c x a)
    (B : ℕ) (hB : ∀ conditions : List (Fin x × Fin a), conditions.length ≤ x →
      (counter (base.setConditions conditions)).2 ≤ B)
    (conditions : List (Fin x × Fin a)) (js : List (Fin x)) (hLen : conditions.length + js.length ≤ x) :
    (selectValuesPriced counter base conditions js).2 ≤ (a * js.length + 1) * (B + 1) := by
  induction js generalizing conditions with
  | nil =>
    have h := hB conditions (by simpa using hLen)
    simpa [selectValuesPriced] using Nat.add_le_add_right h 1
  | cons j js ih =>
    let probe : Fin a → Option (Fin a) × ℕ := fun v =>
      let out := counter (base.setConditions (conditions ++ [(j, v)]))
      (if 0 < out.1 then some v else none, out.2)
    let found := countedSearch probe (List.finRange a)
    have hProbe (v : Fin a) : (probe v).2 ≤ B := hB _ (by simp at hLen ⊢; omega)
    have hFound : found.2 ≤ a * (B + 1) := by
      simpa only [List.length_finRange] using countedSearch_work probe (List.finRange a) B (fun v _ => hProbe v)
    rw [selectValuesPriced]
    change ((match found.1 with | none => _ | some v => _) : Option (List (Fin a)) × ℕ).2 ≤ _
    cases h : found.1 with
    | none =>
      exact hFound.trans (Nat.mul_le_mul_right _ (by simp [Nat.mul_succ]; omega))
    | some v =>
      have hRest := ih (conditions ++ [(j, v)]) (by simp at hLen ⊢; omega)
      calc
        _ ≤ a * (B + 1) + (a * js.length + 1) * (B + 1) := Nat.add_le_add hFound hRest
        _ = _ := by simp only [List.length_cons, Nat.mul_succ]; ring

end EncodedFactors

namespace PreparedQueries

variable {n k c x a g : ℕ}

theorem budget_le_dimension (Q : PreparedQueries n k c x a g) {d : ℕ}
    (hFit : Q.plan.Fits Q.factors d) (hWidth : Q.width ≤ d) : Q.budget ≤ (d + 1) ^ 2 := by
  unfold budget
  have hSup : Finset.univ.sup (fun i => (Q.plan.countingJoin Q.width Q.factors).length i) ≤ d * d := by
    apply Finset.sup_le
    intro i _
    change (Q.plan.scope.get i).length * Q.width ≤ d * d
    exact Nat.mul_le_mul (hFit.scope i) hWidth
  nlinarith only [hSup]

end PreparedQueries

namespace EncodedTable

open Instance Logarithmic CrossingPattern

variable {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} {G : Instance V k}

theorem conditioned_network_bounds (M : CountingMachine) (j : ℕ) (input : TableInput G)
    (index : V ≃ Fin n) (trie : EncodedRowTrie) (ds : List (Demand V k)) (p : CrossingPattern V k)
    {cs : List (Finset V)} {width limit : ℕ} (hn : cs.Nodup)
    (hm : p ∈ CrossingPattern.enumerate ds cs limit) (hc : p.check ds cs width = true)
    (conditions : List (Fin p.length × Id input)) :
    let b := arcIdentifierBits input
    let E := encode input index trie p ds cs
    let F := E.setConditions conditions
    let f := groupAssignment (M.groups_pos j) E.childLoads
    let Q := PreparedQueries.ofFactors F f b
    let N := (Q.plan.countingJoin b F).network
    N.Valid Q.budget 1 ∧ M.groups j * Q.budget ≤ M.groups j + b * (2 * limit + M.groups j * (2 * width)) ∧
      N.totalCapacity ≤ 2 * limit * b := by
  let b := arcIdentifierBits input
  let E := encode input index trie p ds cs
  let F := E.setConditions conditions
  let f := groupAssignment (M.groups_pos j) E.childLoads
  let Q := PreparedQueries.ofFactors F f b
  have hPorts (v : Fin p.length) : ∃ l r : Fin cs.length,
      ∀ t : Fin cs.length, v ∈ (F.children.get t).ports ↔ t = l ∨ t = r := by
    obtain ⟨l, r, _, hs⟩ := encode_port_endpoints input index trie ∅ p ds hn hm hc v
    exact ⟨l, r, hs⟩
  obtain ⟨_, hBudget, hCapacity⟩ := pattern_network_bounds input index trie ds p (M.groups_pos j) hn hm hc
  exact ⟨Q.network_valid f rfl hPorts, hBudget, hCapacity⟩

theorem conditionedCount_signed (M : CountingMachine) (hM : M.Exact) (j : ℕ)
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
    (Q.run M j d).value = F.endpointQuery.exactValue := by
  let b := arcIdentifierBits input
  let E := encode input index trie p ds cs
  let F := E.setConditions conditions
  let f := groupAssignment (M.groups_pos j) E.childLoads
  let Q := PreparedQueries.ofFactors F f b
  let d := F.queryEnvelope (M.groups j) b
  let N := (Q.plan.countingJoin b F).network
  have hv := (conditioned_network_bounds M j input index trie ds p hNodup hm hc conditions).1
  calc
    (Q.run M j d).value = N.value := hM j Q.budget 1 N (Q.wire d) hv (Q.wire_value d)
    _ = _ := by
      apply EncodedGroupPlan.value_eq_exactValue
      · exact (Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)
      · intro v
        obtain ⟨l, r, _, hs⟩ := encode_port_endpoints input index trie ∅ p ds hNodup hm hc v
        exact ⟨l, (hs l).mpr (.inl rfl)⟩

theorem conditioned_dimensions (input : TableInput G) (index : V ≃ Fin n) (trie : EncodedRowTrie)
    (ds : List (Demand V k)) (p : CrossingPattern V k) {cs : List (Finset V)} {width limit g : ℕ}
    (hd : ds.length ≤ width) (hc : cs.length ≤ 2 * k + 1) (hm : p ∈ CrossingPattern.enumerate ds cs limit)
    (conditions : List (Fin p.length × Id input)) (hLen : conditions.length ≤ p.length) :
    let F := (encode input index trie p ds cs).setConditions conditions
    F.queryEnvelope g (arcIdentifierBits input) + 1 ≤
      EncodedFactors.dimensionCoefficient k limit width g * (n + 2) ^ 2 := by
  let F := (encode input index trie p ds cs).setConditions conditions
  have hCross := (CrossingPattern.mem_enumerate.mp hm).1
  have hEq : Fintype.card V = n := (Fintype.card_congr index).trans (Fintype.card_fin n)
  change F.queryEnvelope g (arcIdentifierBits input) + 1 ≤ _
  apply F.queryEnvelope_le_pow (width := width) (limit := limit)
  · rw [length_arcAlphabet, hEq]
  · exact hc
  · exact hCross
  · unfold arcIdentifierBits
    exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  · exact hLen.trans hCross
  · intro i
    simp only [F, EncodedFactors.setConditions, encode, Vector.get_ofFn, CrossingPattern.ports]
    exact (List.length_filter_le _ _).trans (by simpa using hCross)
  · intro i
    simp only [F, EncodedFactors.setConditions, encode, Vector.get_ofFn, List.length_map, CrossingPattern.childTemplates]
    exact (List.length_filter_le _ _).trans ((template_slots p ds).trans
      (Nat.mul_le_mul hd (Nat.add_le_add_right hCross 1)))

theorem graphPreparationWork_le_power {n c x a parents vertexAccess graphRead d : ℕ}
    (hn : n ≤ d) (hc : c ≤ d) (hx : x ≤ d) (ha : a ≤ d) (hp : parents ≤ d)
    (hv : vertexAccess ≤ d) (hr : graphRead ≤ d) :
    graphPreparationWork n c x a parents vertexAccess graphRead ≤ 1000 * (d + 1) ^ 7 := by
  let D := d + 1
  have hD : 0 < D := by unfold D; omega
  have hpowers (e : ℕ) (he : e ≤ 7) : D ^ e ≤ D ^ 7 := Nat.pow_le_pow_right hD he
  have h₀ : 1 ≤ D ^ 7 := Nat.one_le_pow _ _ hD
  have h₁ : D ≤ D ^ 7 := by simpa using hpowers 1 (by decide)
  have h₂ := hpowers 2 (by decide)
  have h₃ := hpowers 3 (by decide)
  have h₄ := hpowers 4 (by decide)
  have h₅ := hpowers 5 (by decide)
  have h₆ := hpowers 6 (by decide)
  calc
    _ ≤ graphPreparationWork D D D D D D D := by
      unfold graphPreparationWork
      dsimp only
      have h := show d ≤ D by unfold D; omega
      gcongr <;> omega
    _ ≤ _ := by
      change graphPreparationWork D D D D D D D ≤ 1000 * D ^ 7
      unfold graphPreparationWork
      nlinarith only [h₀, h₁, h₂, h₃, h₄, h₅, h₆]

theorem conditioned_direct_power (input : TableInput G) (index : V ≃ Fin n) (trie : EncodedRowTrie)
    (ds : List (Demand V k)) (p : CrossingPattern V k) {cs : List (Finset V)} {width sparseLimit arity : ℕ}
    (level : Option ℕ) (hLevel : joinLevel level arity = none)
    (hd : ds.length ≤ width) (hc : cs.length ≤ 2 * k + 1)
    (hm : p ∈ CrossingPattern.enumerate ds cs (joinLimit arity width sparseLimit))
    (conditions : List (Fin p.length × Id input)) (hLen : conditions.length ≤ p.length) :
    let F := (encode input index trie p ds cs).setConditions conditions
    let limit := max (2 * width) sparseLimit
    F.directAssignmentWork ≤ (256 * (EncodedFactors.dimensionCoefficient k limit width 1) ^ 5) *
      (n + 2) ^ (directExponent level width sparseLimit + 10) := by
  let F := (encode input index trie p ds cs).setConditions conditions
  let b := arcIdentifierBits input
  let d := F.queryEnvelope 1 b
  let f : Vector (Fin 1) cs.length := Vector.ofFn fun _ => 0
  let X := n + 2
  let exp := directExponent level width sparseLimit
  let limit := max (2 * width) sparseLimit
  let A := EncodedFactors.dimensionCoefficient k limit width 1
  have hFit : (F.plan f).Fits F d := F.queryEnvelope_fits f b
  have hShape : joinLimit arity width sparseLimit ≤ limit := by
    unfold joinLimit limit
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hMem : p ∈ CrossingPattern.enumerate ds cs limit := by
    obtain ⟨hl, hm⟩ := CrossingPattern.mem_enumerate.mp hm
    exact CrossingPattern.mem_enumerate.mpr ⟨hl.trans hShape, hm⟩
  have hDim : d + 1 ≤ A * X ^ 2 := conditioned_dimensions input index trie ds p hd hc hMem conditions hLen
  have hEq : Fintype.card V = n := (Fintype.card_congr index).trans (Fintype.card_fin n)
  have hCount : Fintype.card (EndpointQuery.Assignment p.length (arcAlphabet input).length) ≤ X ^ exp := by
    simpa only [X, exp, hEq] using directAssignments_at_level_le input level arity width sparseLimit _ hLevel
      (CrossingPattern.mem_enumerate.mp hm).1
  refine (F.directAssignmentWork_le hFit.vertices hFit.roles hFit.children hFit.ports hFit.templates hFit.conditions).trans ?_
  refine (Nat.mul_le_mul hCount ((EncodedFactors.directUnitCharge_le d).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hDim 5)))).trans_eq ?_
  change X ^ exp * (256 * (A * X ^ 2) ^ 5) = 256 * A ^ 5 * X ^ (exp + 10)
  rw [mul_pow, ← pow_mul, pow_add]
  ring

-- Unfolding the dependent prepared request exceeds the binder linter's recursion budget.
set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 450000 in
/-- Bound the native work of a concrete solver query, including every condition
    allowed in a replay prefix. The retained row tape is charged separately. -/
theorem conditioned_native_power [NeZero k] (M : CountingMachine) (e : ℕ → ℝ) (R : ℝ) (C₀ C₁ j : ℕ)
    (hM : M.Counted e R C₀ C₁) (hR : 0 ≤ R) (hLevel : selectedLevel M k = some j)
    (hn : 0 < n) (input : TableInput G) (index : V ≃ Fin n) (trie : EncodedRowTrie)
    (ds : List (Demand V k)) (p : CrossingPattern V k) {cs : List (Finset V)} (hnodup : cs.Nodup)
    (hd : ds.length ≤ solverWidth k) (hc : cs.length ≤ 2 * k + 1)
    (hm : p ∈ CrossingPattern.enumerate ds cs (solverCrossings k))
    (hCheck : p.check ds cs (solverWidth k) = true)
    (conditions : List (Fin p.length × Id input)) (hLen : conditions.length ≤ p.length) :
    let b := arcIdentifierBits input
    let E := encode input index trie p ds cs
    let F := E.setConditions conditions
    let g := M.groups j
    let f := groupAssignment (M.groups_pos j) E.childLoads
    let Q := PreparedQueries.ofFactors F f b
    let out := Q.run M j (F.queryEnvelope g b)
    let A := EncodedFactors.dimensionCoefficient k (solverCrossings k) (solverWidth k) g
    let X := (n : ℝ) + 2
    let K := M.level j
    let growth := groupedExponent R k C₀ C₁
    (out.operations : ℝ) + 1 ≤ (4000000 * (A : ℝ) ^ 14) * X ^ (28 + growth) ∧
      (out.stateSize : ℝ) ≤ 2 * X ^ growth +
        ((g : ℝ) * ((A : ℝ) ^ 2 + 1) + (2 * K).size + 1) ^ C₁ * X ^ (4 * C₁) := by
  let b := arcIdentifierBits input
  let E := encode input index trie p ds cs
  let F := E.setConditions conditions
  let g := M.groups j
  let f := groupAssignment (M.groups_pos j) E.childLoads
  let Q := PreparedQueries.ofFactors F f b
  let d := F.queryEnvelope g b
  let X := (n : ℝ) + 2
  let A := EncodedFactors.dimensionCoefficient k (solverCrossings k) (solverWidth k) g
  let K := M.level j
  let P := Q.budget
  let N := (Q.plan.countingJoin b F).network
  let price := EncodedGroupPlan.pricedQueryBound g P d b
  let out := Q.run M j d
  let growth := groupedExponent R k C₀ C₁
  obtain ⟨hValid, hMass, hCap⟩ := conditioned_network_bounds M j input index trie ds p hnodup hm hCheck conditions
  have hFit : Q.plan.Fits F d := F.queryEnvelope_fits f b
  have hbD : b ≤ d := by unfold d EncodedFactors.queryEnvelope; omega
  have hK : 2 ≤ K := countingLevel_two M.seed hM.positiveSeed j
  have hG : 1 ≤ g := M.groups_pos j
  have hCard : Fintype.card V = n := (Fintype.card_congr index).trans (Fintype.card_fin n)
  have hb : 1 ≤ b := by
    unfold b arcIdentifierBits
    apply Nat.clog_pos (by decide)
    rw [length_arcAlphabet, hCard]
    nlinarith only [hn, Nat.zero_le n]
  have hbLog : (b : ℝ) ≤ 4 * Real.logb 2 X := by
    simpa only [X, hCard] using arcIdentifierBits_log input
  have hDim : d + 1 ≤ A * (n + 2) ^ 2 := conditioned_dimensions input index trie ds p hd hc hm conditions hLen
  have hPrice : price ≤ 1000000 * A ^ 14 * (n + 2) ^ 28 := by
    apply (EncodedGroupPlan.pricedQueryBound_le_power hFit.groups (Q.budget_le_dimension hFit hbD) hbD).trans
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hDim 14)).trans_eq ?_
    rw [mul_pow, ← pow_mul, Nat.mul_assoc]
  obtain ⟨hHeight, hUpper⟩ := (selectedLevel_bounds M hM.positiveSeed k).2 j hLevel
  have hExp : (2 : ℝ) ^ groupedLogCharge K g P N.totalCapacity C₀ C₁ (e j) ≤ X ^ growth :=
    grouped_twoPower_le_vertices hb hbLog hK hValid.positiveLengthBudget hR hHeight hUpper.le rfl hMass hCap (hM.rate j)
  obtain ⟨hOps, hState⟩ := PreparedQueries.counted_run_bounds M j e R C₀ C₁ hM Q d hFit hValid
  obtain ⟨hop, hstate⟩ := grouped_native_exponential (by omega : 1 ≤ K) hG hValid.positiveLengthBudget
    (hM.rate_nonnegative j) (EncodedGroupPlan.pricedQueryBound_pos g P d b) hOps hState
  have hP : (P : ℝ) ≤ (A : ℝ) ^ 2 * X ^ (4 : ℕ) := by
    have p : P ≤ A ^ 2 * (n + 2) ^ 4 := by
      apply (Q.budget_le_dimension hFit hbD).trans
      refine (Nat.pow_le_pow_left hDim 2).trans_eq ?_
      rw [mul_pow, ← pow_mul]
    have h : (P : ℝ) ≤ ((A ^ 2 * (n + 2) ^ 4 : ℕ) : ℝ) := Nat.cast_le.mpr p
    simpa only [X, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using h
  have hX : 1 ≤ X := by unfold X; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hX4 : (1 : ℝ) ≤ X ^ (4 : ℕ) := one_le_pow₀ hX
  have hExtra : (g : ℝ) * (P + 1) + (2 * K).size + 1 ≤
      ((g : ℝ) * ((A : ℝ) ^ 2 + 1) + (2 * K).size + 1) * X ^ (4 : ℕ) := by
    have hQ : (P : ℝ) + 1 ≤ ((A : ℝ) ^ 2 + 1) * X ^ (4 : ℕ) := by
      rw [add_mul, one_mul]
      exact add_le_add hP hX4
    have hSize : ((2 * K).size : ℝ) ≤ ((2 * K).size : ℝ) * X ^ (4 : ℕ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hX4
        (Nat.cast_nonneg ((2 * K).size) : (0 : ℝ) ≤ _)
    rw [add_mul, add_mul, mul_assoc, one_mul]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg g)) hSize) hX4
  change (out.operations : ℝ) + 1 ≤ (4000000 * (A : ℝ) ^ 14) * X ^ (28 + growth) ∧ _
  constructor
  · refine hop.trans ?_
    have hPriceR : (price : ℝ) ≤ 1000000 * (A : ℝ) ^ 14 * X ^ (28 : ℕ) := by
      have h : (price : ℝ) ≤ ((1000000 * A ^ 14 * (n + 2) ^ 28 : ℕ) : ℝ) := Nat.cast_le.mpr hPrice
      simpa only [X, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using h
    calc
      _ ≤ 4 * (1000000 * (A : ℝ) ^ 14 * X ^ (28 : ℕ)) * X ^ growth :=
        mul_le_mul (mul_le_mul_of_nonneg_left hPriceR (by norm_num)) hExp
          (by positivity) (by positivity)
      _ = _ := by
        rw [Real.rpow_add hXpos, Real.rpow_ofNat]
        ring
  · apply hstate.trans
    calc
      _ ≤ 2 * X ^ growth +
          (((g : ℝ) * ((A : ℝ) ^ 2 + 1) + (2 * K).size + 1) * X ^ (4 : ℕ)) ^ C₁ :=
        add_le_add (mul_le_mul_of_nonneg_left hExp (by norm_num))
          (pow_le_pow_left₀ (by positivity) hExtra C₁)
      _ = _ := by rw [mul_pow, ← pow_mul]

/-- Price a real pattern trial, including its endpoint domains and the grouping
    plan when the selected level uses the grouped solver. -/
def observePattern (M : CountingMachine) (level : Option ℕ) (input : TableInput G)
    (index : V ≃ Fin n) (trie : EncodedRowTrie) (ds : List (Demand V k)) (cs : List (Finset V))
    (width : ℕ) (p : CrossingPattern V k) : Bool × ℕ :=
  let build := graphPreparationWork n cs.length p.length (arcAlphabet input).length ds.length 1 (n * n + 1)
  if p.check ds cs width then
    let E := encode input index trie p ds cs
    let out := E.observeCount M level (arcIdentifierBits input) E
    let grouping := match level with
      | none => 0
      | some j => M.groups j * cs.length + PreparedQueries.planWork cs.length p.length (M.groups j) p.length
    (decide (0 < out.1), build + grouping + out.2 + 1)
  else (false, build + 1)

theorem observePattern_result (M : CountingMachine) (level : Option ℕ) (input : TableInput G)
    (index : V ≃ Fin n) (trie : EncodedRowTrie) (ds : List (Demand V k)) (cs : List (Finset V))
    (width : ℕ) (p : CrossingPattern V k) :
    (observePattern M level input index trie ds cs width p).1 = patternTest M level input index trie ds cs width p := by
  cases hc : p.check ds cs width <;> simp [observePattern, patternTest, hc, EncodedFactors.observeCount_result]

def operationTrials (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (width : ℕ) (trie : EncodedRowTrie) (_ : Finset V) (ds : List (Demand V k)) (children : Finset (Finset V))
    (p : CrossingPattern V k) : ℕ :=
  (observePattern M (joinLevel level children.card) input index trie ds (listedChildren input children) width p).2

end EncodedTable
end DSPP.Sparse
