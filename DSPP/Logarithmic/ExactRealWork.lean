import DSPP.Logarithmic.ExactRealSolver
import DSPP.Logarithmic.RationalSolverWork

namespace DSPP.Logarithmic.ExactReal

open DirectedInput

noncomputable section

variable [DecidableLE ℝ]
variable {V E : Type*} [Fintype V] [DecidableEq V] {n k : ℕ}
variable {G : Instance V k} {index : V ≃ Fin n} {weight : Weights n}

-- The compare-and-relax, DAG construction, and centering nests are the same
-- as in the integer preprocessing. Each exact-real arithmetic visit uses a
-- constant number of scalar operations.
def normalizedRealSlots (index : V ≃ Fin n) (weight : Weights n)
    (h : Represents G index weight) : ℕ :=
  let p := prepare weight (index ∘ G.s) (index ∘ G.t)
  Preprocess.prepareVisits n k +
    if p.reachable then (n + 1) ^ 2 +
      normalizedSlots (preparedInput G.s G.t p h rfl rfl rfl) (cellTests p index)
    else 0

theorem normalizedRealSlots_le (h : Represents G index weight) :
    normalizedRealSlots index weight h ≤ Preprocess.prepareVisits n k + (n + 1) ^ 2 +
      60 * slotCoefficient k ^ 9 * (Fintype.card V + 1) ^ (27270 * (k * (k + 1).log2)) := by
  let p := prepare weight (index ∘ G.s) (index ∘ G.t)
  let input : TableInput G := preparedInput G.s G.t p h rfl rfl rfl
  let tests := cellTests p index
  have hs := normalizedSlots_le input tests
  change Preprocess.prepareVisits n k +
    (if p.reachable then (n + 1) ^ 2 + normalizedSlots input tests else 0) ≤ _
  split
  · rw [Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.add_le_add_left hs _) _
  · omega

theorem normalizedRealDSPP (h : Represents G index weight) :
    ((solveNormalizedReal index weight G.s G.t h rfl rfl).isSome = true ↔ G.HasSolution) ∧
    (∀ P, solveNormalizedReal index weight G.s G.t h rfl rfl = some P → G.IsSolution P) ∧
    normalizedRealSlots index weight h ≤ Preprocess.prepareVisits n k + (n + 1) ^ 2 +
      60 * slotCoefficient k ^ 9 * (Fintype.card V + 1) ^ (27270 * (k * (k + 1).log2)) :=
  ⟨solveNormalizedReal_correct h, fun _ => solveNormalizedReal_sound h, normalizedRealSlots_le h⟩

variable [Fintype E] (I : DirectedInput V E k) (index : Vertex V k ≃ Fin n)
variable (arcs : List E) (complete : ∀ e, e ∈ arcs)

def realSlots : ℕ :=
  if k = 0 then 1
  else
    let check := 1 + 5 * k ^ 2
    if I.terminalConflict then check
    else
      let labels := realLabels I index arcs
      let weights := realWeights I labels
      check + n * n + (Preprocess.augmentedArcList (k := k) arcs).length +
        normalizedRealSlots index weights (realWeights_spec I index arcs complete) +
        pairCount k * (n + solverWidth (pairCount k) + 1)

private theorem normalizedRealSlots_original (hk : 0 < k) :
    normalizedRealSlots index (realWeights I (realLabels I index arcs))
      (realWeights_spec I index arcs complete) ≤
      Preprocess.prepareVisits n (pairCount k) + (n + 1) ^ 2 +
        Preprocess.originalCoefficient k * (Fintype.card V + 1) ^ Preprocess.originalExponent k := by
  let labels := realLabels I index arcs
  let G := realModel I index labels
  let w := realWeights I labels
  let h := realWeights_spec I index arcs complete
  let p := prepare w (index ∘ G.s) (index ∘ G.t)
  let input : TableInput G := preparedInput G.s G.t p h rfl rfl rfl
  let tests := cellTests p index
  have hs := Preprocess.normalizedSlots_original_le input tests hk
  change Preprocess.prepareVisits n (pairCount k) +
    (if p.reachable then (n + 1) ^ 2 + normalizedSlots input tests else 0) ≤ _
  split
  · rw [Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.add_le_add_left hs _) _
  · omega

theorem realSlots_le :
    realSlots I index arcs complete ≤
      1 + 5 * k ^ 2 + n * n + (Preprocess.augmentedArcList (k := k) arcs).length +
        (Preprocess.prepareVisits n (pairCount k) + (n + 1) ^ 2 +
          Preprocess.originalCoefficient k * (Fintype.card V + 1) ^ Preprocess.originalExponent k) +
        pairCount k * (n + solverWidth (pairCount k) + 1) := by
  unfold realSlots
  split
  · omega
  · rename_i hk
    try dsimp only
    split
    · omega
    · try dsimp only
      have hs := normalizedRealSlots_original I index arcs complete (Nat.pos_of_ne_zero hk)
      exact Nat.add_le_add_right (Nat.add_le_add_left hs _) _

theorem realDSPP :
    ((solveReal I index arcs complete).isSome = true ↔ I.HasSolution) ∧
    (∀ P, solveReal I index arcs complete = some P → I.graph.IsVertexSolution I.s I.t P) ∧
    realSlots I index arcs complete ≤
      1 + 5 * k ^ 2 + n * n + (Preprocess.augmentedArcList (k := k) arcs).length +
        (Preprocess.prepareVisits n (pairCount k) + (n + 1) ^ 2 +
          Preprocess.originalCoefficient k * (Fintype.card V + 1) ^ Preprocess.originalExponent k) +
        pairCount k * (n + solverWidth (pairCount k) + 1) :=
  ⟨solveReal_correct I index arcs complete, fun _ => solveReal_sound I index arcs complete,
    realSlots_le I index arcs complete⟩

end

end DSPP.Logarithmic.ExactReal
