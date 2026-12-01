import DSPP.Sparse.SolverBitTrials

namespace DSPP.Sparse

noncomputable def localBitExponent (M : CountingMachine) (R : ℝ)
    (k C₀ C₁ degree preparation : ℕ) : ℝ :=
  let w := solverWidth k
  let u := groupedExponent R k C₀ C₁
  let d := directExponent (selectedLevel M k) w (solverCrossings k)
  let payload := max preparation (2 * EncodedTable.rowBitExponent k w)
  preparation + max (d : ℝ) u + (degree + 2 : ℝ) * max (payload : ℝ) u

theorem localBitExponent_nonnegative (M : CountingMachine) (R : ℝ)
    (k C₀ C₁ degree preparation : ℕ) :
    0 ≤ localBitExponent M R k C₀ C₁ degree preparation := by
  unfold localBitExponent
  dsimp only
  have h₁ := (show (0 : ℝ) ≤ directExponent (selectedLevel M k) (solverWidth k) (solverCrossings k) by positivity)
  have h₀ := (show (0 : ℝ) ≤ (max preparation (2 * EncodedTable.rowBitExponent k (solverWidth k)) : ℕ) by positivity)
  exact add_nonneg (add_nonneg (by positivity) (h₁.trans (le_max_left _ _)))
    (mul_nonneg (by positivity) (h₀.trans (le_max_left _ _)))

theorem structural_add_localBitExponent (M : CountingMachine) (R : ℝ)
    (k C₀ C₁ degree preparation : ℕ) :
    (structuralExponent k (solverWidth k) : ℝ) + localBitExponent M R k C₀ C₁ degree preparation =
      totalExponent M R k C₀ C₁ (degree + 2) preparation := by
  unfold localBitExponent totalExponent
  push_cast
  ring

namespace EncodedTable

open Instance Logarithmic CrossingPattern

variable {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} {G : Instance V k}

def solverGroupBound (M : CountingMachine) (k : ℕ) : ℕ :=
  ((selectedLevel M k).map M.groups).getD 1

def directBitCoefficient (k degree : ℕ) : ℕ :=
  let w := solverWidth k
  let a := EncodedFactors.dimensionCoefficient k (max (2 * w) (solverCrossings k)) w 1
  (degree + 2) * (256 * a ^ 5 + 1) * (EncodedFactors.directRetainedCoefficient a (rowBitCoefficient k w)) ^ (degree + 2)

def groupedBitCoefficient (M : CountingMachine) (k C₁ degree j : ℕ) : ℕ :=
  let w := solverWidth k
  let g := M.groups j
  let a := EncodedFactors.dimensionCoefficient k (solverCrossings k) w g
  let state := (g * (a ^ 2 + 1) + (2 * M.level j).size + 1) ^ C₁
  (degree + 2) * (4000000 * a ^ 14) *
    (PreparedQueries.retainedCoefficient j g a (rowBitCoefficient k w) + state + 2) ^ (degree + 2)

def localBitCoefficient (M : CountingMachine) (k C₁ degree : ℕ) : ℕ :=
  let w := solverWidth k
  setupCoefficient k w (max (2 * w) (solverCrossings k)) (solverGroupBound M k) (rowBitCoefficient k w) +
    directBitCoefficient k degree + ((selectedLevel M k).map (groupedBitCoefficient M k C₁ degree)).getD 0

def conditionedBitTrial (M : CountingMachine) (degree : ℕ) (level : Option ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (width sparseLimit : ℕ) (trie : EncodedRowTrie)
    (ds : List (Demand V k)) (cs : List (Finset V)) (arity : ℕ) (p : CrossingPattern V k)
    (conditions : List (Fin p.length × Id input)) : ℕ :=
  let selected := joinLevel level arity
  let groups := (selected.map M.groups).getD 1
  bitPatternSetup (n := n) (k := k) width (max (2 * width) sparseLimit) groups trie +
    if p.check ds cs width then
      let E := encode input index trie p ds cs
      (E.observeBitCount M degree selected (arcIdentifierBits input) (E.setConditions conditions)).2
    else 0

theorem bitTrial_eq_conditioned (M : CountingMachine) (degree : ℕ) (level : Option ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (width sparseLimit : ℕ) (trie : EncodedRowTrie)
    (U : Finset V) (ds : List (Demand V k)) (children : Finset (Finset V)) (p : CrossingPattern V k) :
    bitTrial M degree level input index width sparseLimit trie U ds children p =
      conditionedBitTrial M degree level input index width sparseLimit trie ds (listedChildren input children)
        children.card p [] := rfl

private theorem naturalPower_le_real {N a b : ℕ} {r : ℝ} (h : a ≤ b) (hr : (b : ℝ) ≤ r) :
    ((N : ℝ) + 2) ^ a ≤ ((N : ℝ) + 2) ^ r := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N])
    ((show (a : ℝ) ≤ b by exact_mod_cast h).trans hr)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 450000 in
theorem conditionedBitTrial_le [NeZero k] (M : CountingMachine) (e : ℕ → ℝ) (R : ℝ)
    (C₀ C₁ degree preparation : ℕ) (hM : M.Counted e R C₀ C₁) (hR : 0 ≤ R)
    (hPreparation : max 28 (4 * C₁) ≤ preparation) (hn : 0 < n)
    (input : TableInput G) (index : V ≃ Fin n) (trie : EncodedRowTrie)
    (hRows : trie.bits + 1 ≤ rowBitCoefficient k (solverWidth k) * (n + 2) ^ rowBitExponent k (solverWidth k))
    (ds : List (Demand V k)) (p : CrossingPattern V k) {cs : List (Finset V)} {arity : ℕ}
    (hNodup : cs.Nodup) (hd : ds.length ≤ solverWidth k) (hc : cs.length ≤ 2 * k + 1)
    (hm : p ∈ CrossingPattern.enumerate ds cs (joinLimit arity (solverWidth k) (solverCrossings k)))
    (conditions : List (Fin p.length × Id input)) (hLen : conditions.length ≤ p.length) :
    (conditionedBitTrial M degree (selectedLevel M k) input index (solverWidth k) (solverCrossings k)
      trie ds cs arity p conditions : ℝ) ≤
      localBitCoefficient M k C₁ degree * ((n : ℝ) + 2) ^ localBitExponent M R k C₀ C₁ degree preparation := by
  let W := solverWidth k
  let S := solverCrossings k
  let L := max (2 * W) S
  let level := selectedLevel M k
  let d := directExponent level W S
  let u := groupedExponent R k C₀ C₁
  let g := solverGroupBound M k
  let setup := setupCoefficient k W L g (rowBitCoefficient k W)
  let direct := directBitCoefficient k degree
  let grouped := (level.map (groupedBitCoefficient M k C₁ degree)).getD 0
  let r := rowBitExponent k W
  let payload := max preparation (2 * r)
  let eta := localBitExponent M R k C₀ C₁ degree preparation
  let X := (n : ℝ) + 2
  let b := arcIdentifierBits input
  let E := encode input index trie p ds cs
  let F := E.setConditions conditions
  let actual := joinLevel level arity
  have hX : 1 ≤ X := by unfold X; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hgroup : 1 ≤ g := by
    unfold g solverGroupBound
    cases selectedLevel M k with
    | none => exact le_rfl
    | some j => exact M.groups_pos j
  have hActual (j : ℕ) (hj : actual = some j) : level = some j ∧ 2 < arity := by
    unfold actual joinLevel at hj
    split at hj
    · contradiction
    · exact ⟨hj, by omega⟩
  have hActualGroups : (actual.map M.groups).getD 1 ≤ g := by
    cases ha : actual with
    | none => exact hgroup
    | some j =>
      have h := (hActual j ha).1
      change M.groups j ≤ (level.map M.groups).getD 1
      rw [h]
      exact le_rfl
  have hPrep28 : 28 ≤ preparation := (le_max_left _ _).trans hPreparation
  have hPrepState : 4 * C₁ ≤ preparation := (le_max_right _ _).trans hPreparation
  have hEta : eta = (preparation : ℝ) + max (d : ℝ) u + (degree + 2 : ℝ) * max (payload : ℝ) u := rfl
  have hDegreeTerm : 0 ≤ (degree + 2 : ℝ) * max (payload : ℝ) u :=
    mul_nonneg (by positivity) ((Nat.cast_nonneg payload : (0 : ℝ) ≤ payload).trans (le_max_left _ _))
  have hCandidates : 0 ≤ max (d : ℝ) u :=
    (Nat.cast_nonneg d : (0 : ℝ) ≤ d).trans (le_max_left _ _)
  have hSetupExp : (max 18 (2 * r) : ℕ) ≤ payload := by
    unfold payload
    exact max_le ((by omega : 18 ≤ preparation).trans (le_max_left _ _)) (le_max_right _ _)
  have hPayEta : (payload : ℝ) ≤ eta := by
    have h : (payload : ℝ) ≤ (degree + 2 : ℝ) * max (payload : ℝ) u := by
      calc
        _ ≤ (degree + 2 : ℝ) * payload := by
          simpa using mul_le_mul_of_nonneg_right
            (show (1 : ℝ) ≤ degree + 2 by linarith [show (0 : ℝ) ≤ degree from Nat.cast_nonneg degree])
            (show (0 : ℝ) ≤ payload from Nat.cast_nonneg payload)
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    rw [hEta]
    linarith only [h, hCandidates, show (0 : ℝ) ≤ preparation from Nat.cast_nonneg preparation]
  have hSetup : (bitPatternSetup (n := n) (k := k) W L ((actual.map M.groups).getD 1) trie : ℝ) ≤
      setup * X ^ eta := by
    have h := (Nat.cast_le (α := ℝ)).mpr
      (bitPatternSetup_le (n := n) (k := k) (width := W) (limit := L) trie hActualGroups hRows)
    have hCast : (bitPatternSetup (n := n) (k := k) W L ((actual.map M.groups).getD 1) trie : ℝ) ≤
        (setup : ℝ) * X ^ max 18 (2 * r) := by
      simpa only [X, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using h
    apply hCast.trans
    exact mul_le_mul_of_nonneg_left (naturalPower_le_real (N := n) hSetupExp hPayEta) (by positivity)
  have hCount : ((if p.check ds cs W then (E.observeBitCount M degree actual b F).2 else 0 : ℕ) : ℝ) ≤
      ((direct : ℝ) + grouped) * X ^ eta := by
    split
    next hCheck =>
      cases ha : actual with
      | none =>
        have hLimit : joinLimit arity W S ≤ L := by
          unfold joinLimit L
          split <;> first | exact le_max_left _ _ | exact le_max_right _ _
        have hPattern : p ∈ CrossingPattern.enumerate ds cs L := by
          obtain ⟨hl, hm'⟩ := CrossingPattern.mem_enumerate.mp hm
          exact CrossingPattern.mem_enumerate.mpr ⟨hl.trans hLimit, hm'⟩
        let a := EncodedFactors.dimensionCoefficient k L W 1
        have hDim : F.queryEnvelope 1 b + 1 ≤ a * (n + 2) ^ 2 :=
          conditioned_dimensions input index trie ds p hd hc hPattern conditions hLen
        have hOps : F.directAssignmentWork ≤ 256 * a ^ 5 * (n + 2) ^ (d + 10) :=
          conditioned_direct_power input index trie ds p level ha hd hc hm conditions hLen
        let exponent := d + 10 + (degree + 2) * max 8 (2 * r)
        have hBound : F.directBitCharge b (degree + 2) ≤ direct * (n + 2) ^ exponent :=
          EncodedFactors.directBitCharge_le (degree := degree + 2) F hDim hRows hOps
        have hTime : (exponent : ℝ) ≤ eta := by
          have h₁ : (max 8 (2 * r) : ℕ) ≤ payload := by
            unfold payload
            exact max_le ((by omega : 8 ≤ preparation).trans (le_max_left _ _)) (le_max_right _ _)
          have h₂ : (degree + 2 : ℝ) * (max 8 (2 * r) : ℕ) ≤ (degree + 2 : ℝ) * max (payload : ℝ) u :=
            mul_le_mul_of_nonneg_left ((show (max 8 (2 * r) : ℕ) ≤ (payload : ℝ) by exact_mod_cast h₁).trans
              (le_max_left _ _)) (by positivity)
          rw [hEta]
          unfold exponent
          push_cast
          push_cast at h₂
          linarith only [h₂, le_max_left (d : ℝ) u,
            show (10 : ℝ) ≤ preparation by exact_mod_cast (show 10 ≤ preparation by omega)]
        have hCast : (F.directBitCharge b (degree + 2) : ℝ) ≤ direct * X ^ exponent := by
          simpa only [X, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using
            (Nat.cast_le (α := ℝ)).mpr hBound
        change ((F.directScan b).2 : ℝ) ≤ _
        refine ((Nat.cast_le (α := ℝ)).mpr (F.directScan_work b degree)).trans (hCast.trans ?_)
        exact mul_le_mul (le_add_of_nonneg_right (by positivity))
          (naturalPower_le_real (N := n) le_rfl hTime) (by positivity) (by positivity)
      | some j =>
        obtain ⟨hj, hArity⟩ := hActual j ha
        have hPattern : p ∈ CrossingPattern.enumerate ds cs S := by
          simpa only [joinLimit, ite_eq_right (by omega : ¬arity ≤ 2)] using hm
        let a := EncodedFactors.dimensionCoefficient k S W (M.groups j)
        let f := groupAssignment (M.groups_pos j) E.childLoads
        let Q := PreparedQueries.ofFactors F f b
        let dimension := F.queryEnvelope (M.groups j) b
        let state := ((M.groups j : ℝ) * ((a : ℝ) ^ 2 + 1) + (2 * M.level j).size + 1) ^ C₁
        have hFit : Q.plan.Fits F dimension := F.queryEnvelope_fits f b
        have hWidth : Q.width ≤ dimension := by
          change b ≤ F.queryEnvelope (M.groups j) b
          unfold EncodedFactors.queryEnvelope
          omega
        have hDim : dimension + 1 ≤ a * (n + 2) ^ 2 :=
          conditioned_dimensions input index trie ds p hd hc hPattern conditions hLen
        obtain ⟨hOps, hState⟩ :=
          conditioned_native_power M e R C₀ C₁ j hM hR hj hn input index trie ds p hNodup hd hc hPattern hCheck conditions hLen
        have hOps' : ((Q.run M j dimension).operations : ℝ) + 1 ≤ (4000000 * (a : ℝ) ^ 14) * X ^ (u + 28) := by
          rw [add_comm u]
          exact hOps
        have hBound := preparedBitCharge_le_growth (degree := degree + 2) (rows := rowBitCoefficient k W)
          (C₁ := C₁) M Q hFit hWidth hDim hRows (u := u) (E := state) (by positivity) (by positivity) hOps' hState
        let extra := max (max 8 (2 * r)) (4 * C₁)
        have hTime : u + 28 + ((degree + 2 : ℕ) : ℝ) * max (extra : ℝ) u ≤ eta := by
          push_cast
          have hp : extra ≤ payload := by
            unfold payload
            exact max_le (max_le ((by omega : 8 ≤ preparation).trans (le_max_left _ _)) (le_max_right _ _))
              (hPrepState.trans (le_max_left _ _))
          have hm' : max (extra : ℝ) u ≤ max (payload : ℝ) u :=
            max_le_max (by exact_mod_cast hp) le_rfl
          have hProd := mul_le_mul_of_nonneg_left hm' (show (0 : ℝ) ≤ degree + 2 by positivity)
          rw [hEta]
          linarith only [hProd, le_max_right (d : ℝ) u,
            show (28 : ℝ) ≤ preparation by exact_mod_cast hPrep28]
        have hValue : (Q.run M j dimension).value = F.endpointQuery.exactValue :=
          conditionedCount_signed M hM.exact j input index trie ds p hNodup hPattern hCheck conditions
        have hProtocol := (Nat.cast_le (α := ℝ)).mpr (Q.protocol_and_tape_le M j degree hFit hWidth hValue)
        change ((Q.protocolBitSteps M j dimension + preparedBitCharge M j dimension degree Q : ℕ) : ℝ) ≤ _
        have hGroupEq : grouped = groupedBitCoefficient M k C₁ degree j := by simp [grouped, hj]
        have hCoeff :
            ((degree + 2 : ℕ) : ℝ) * (4000000 * (a : ℝ) ^ 14) *
                ((PreparedQueries.retainedCoefficient j (M.groups j) a (rowBitCoefficient k W) : ℝ) + state + 2) ^ (degree + 2) =
              (grouped : ℝ) := by rw [hGroupEq]; unfold groupedBitCoefficient state; push_cast; rfl
        refine hProtocol.trans (hBound.trans ?_)
        rw [hCoeff]
        exact mul_le_mul (le_add_of_nonneg_left (by positivity)) (Real.rpow_le_rpow_of_exponent_le hX hTime)
          (by positivity) (by positivity)
    next _ => exact mul_nonneg (by positivity) (by positivity)
  unfold conditionedBitTrial
  change ((bitPatternSetup (n := n) (k := k) W L ((actual.map M.groups).getD 1) trie +
    if p.check ds cs W then (E.observeBitCount M degree actual b F).2 else 0 : ℕ) : ℝ) ≤
    ((setup + direct + grouped : ℕ) : ℝ) * X ^ eta
  push_cast
  push_cast at hCount
  rw [add_assoc, add_mul]
  exact add_le_add hSetup hCount

end EncodedTable

end DSPP.Sparse
