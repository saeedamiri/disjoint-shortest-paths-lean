import DSPP.Sparse.SolverBitTraversal

namespace DSPP.Sparse.EncodedTable

open Instance Logarithmic CrossingPattern

variable {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} {G : Instance V k}

/-- Take the same first accepted prefix as recovery, charging each attempted
    conditioned count and the last query for the completed assignment. -/
def observedPrefix (M : CountingMachine) (degree : ℕ) (level : Option ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (width sparseLimit : ℕ) (trie : EncodedRowTrie)
    (ds : List (Demand V k)) (children : Finset (Finset V)) (p : CrossingPattern V k) :
    Option (List (Id input)) × ℕ :=
  let cs := listedChildren input children
  let a := joinLevel level children.card
  let E := encode input index trie p ds cs
  let setup := bitPatternSetup (n := n) (k := k) width (max (2 * width) sparseLimit) ((a.map M.groups).getD 1) trie
  let price := fun F =>
    let out := E.observeBitCount M degree a (arcIdentifierBits input) F
    (out.1, setup + out.2)
  EncodedFactors.selectValuesPriced price E [] (List.finRange p.length)

theorem observedPrefix_result (M : CountingMachine) (degree : ℕ) (level : Option ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (width sparseLimit : ℕ) (trie : EncodedRowTrie)
    (ds : List (Demand V k)) (children : Finset (Finset V)) (p : CrossingPattern V k) :
    (observedPrefix M degree level input index width sparseLimit trie ds children p).1 =
      let E := encode input index trie p ds (listedChildren input children)
      E.selectValues (patternCounter M (joinLevel level children.card) (arcIdentifierBits input) E) (List.finRange p.length) := by
  unfold observedPrefix
  rw [EncodedFactors.selectValuesPriced_result]
  simp only [EncodedFactors.observeBitCount_result]
  rfl

theorem observedPrefix_le [NeZero k] (M : CountingMachine) (e : ℕ → ℝ) (R : ℝ)
    (C₀ C₁ degree preparation : ℕ) (hM : M.Counted e R C₀ C₁) (hR : 0 ≤ R)
    (hPreparation : max 28 (4 * C₁) ≤ preparation) (hn : 0 < n)
    (input : TableInput G) (index : V ≃ Fin n) (T : Comparisons V k)
    {size : ℕ} (hSize : size ≤ Fintype.card V) (U : Finset V)
    (ds : List (Demand V k)) (hDs : ds ∈ demandLists input (solverWidth k) U)
    (children : Finset (Finset V)) (hChildren : children ∈ orderedSplits input T U)
    (hArity : children.card ≤ 2 * k + 1) (p : CrossingPattern V k)
    (hm : p ∈ CrossingPattern.enumerate ds (listedChildren input children)
      (joinLimit children.card (solverWidth k) (solverCrossings k)))
    (hCheck : p.check ds (listedChildren input children) (solverWidth k) = true) :
    let W := solverWidth k
    let S := solverCrossings k
    let level := selectedLevel M k
    let trie := stages M level input index T W S size
    let B := roundedBitBudget M R n k C₀ C₁ degree preparation
    (observedPrefix M degree level input index W S trie ds children p).2 ≤
      (n ^ 2 * max (2 * W) S + 1) * (B + 1) := by
  let W := solverWidth k
  let S := solverCrossings k
  let level := selectedLevel M k
  let trie := stages M level input index T W S size
  let B := roundedBitBudget M R n k C₀ C₁ degree preparation
  let cs := listedChildren input children
  let a := joinLevel level children.card
  let E := encode input index trie p ds cs
  let setup := bitPatternSetup (n := n) (k := k) W (max (2 * W) S) ((a.map M.groups).getD 1) trie
  let price := fun F =>
    let out := E.observeBitCount M degree a (arcIdentifierBits input) F
    (out.1, setup + out.2)
  have hB (conditions : List (Fin p.length × Id input)) (hLen : conditions.length ≤ p.length) :
      (price (E.setConditions conditions)).2 ≤ B := by
    have h := conditionedBitTrial_le_budget M e R C₀ C₁ degree preparation hM hR hPreparation hn
      input index T hSize U ds hDs children hChildren hArity p hm conditions hLen
    change (setup + if p.check ds cs W then
      (E.observeBitCount M degree a (arcIdentifierBits input) (E.setConditions conditions)).2 else 0) ≤ B at h
    simpa only [price, show p.check ds cs W = true from hCheck, ↓reduceIte] using h
  have hCount := EncodedFactors.selectValuesPriced_work price E B hB [] (List.finRange p.length) (by simp)
  have hCard : Fintype.card V = n := (Fintype.card_congr index).trans (Fintype.card_fin n)
  have hLimit : joinLimit children.card W S ≤ max (2 * W) S := by
    unfold joinLimit
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  change (EncodedFactors.selectValuesPriced price E [] (List.finRange p.length)).2 ≤ _
  refine hCount.trans (Nat.mul_le_mul_right _ ?_)
  rw [List.length_finRange, length_arcAlphabet, hCard]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ((CrossingPattern.mem_enumerate.mp hm).1.trans hLimit)) _

end DSPP.Sparse.EncodedTable
