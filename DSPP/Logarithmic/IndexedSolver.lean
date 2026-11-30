import DSPP.Logarithmic.RationalSolverWork

namespace DSPP.Logarithmic.Preprocess

open DirectedInput

/-- The binary input uses dense vertex and arc indices and explicit vectors. -/
structure IndexedBinaryInput (n m k : ℕ) where
  tails : Vector (Fin n) m
  heads : Vector (Fin n) m
  sources : Vector (Fin n) k
  targets : Vector (Fin n) k
  numerators : Vector ℕ m
  denominators : Vector ℕ m
  numerator_pos : ∀ e, 0 < numerators.get e
  denominator_pos : ∀ e, 0 < denominators.get e

namespace IndexedBinaryInput

variable {n m k : ℕ} (B : IndexedBinaryInput n m k)

def weights : BinaryWeights (Fin m) :=
  ⟨B.numerators.get, B.denominators.get, B.numerator_pos, B.denominator_pos⟩

def normalizedIndex (n k : ℕ) : Vertex (Fin n) k ≃ Fin (n + (pairCount k + pairCount k)) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

noncomputable def graphInput : DirectedInput (Fin n) (Fin m) k :=
  B.weights.input B.tails.get B.heads.get B.sources.get B.targets.get

/-- Materialize the returned list for every pair in its input order. -/
def solve : Option (Vector (List (Fin m × Fin n)) k) :=
  (solveRational B.weights B.tails.get B.heads.get B.sources.get B.targets.get
    (normalizedIndex n k) (List.finRange m) List.mem_finRange).map Vector.ofFn

theorem solve_sound {P : Vector (List (Fin m × Fin n)) k} (h : B.solve = some P) :
    B.graphInput.graph.IsVertexSolution B.sources.get B.targets.get P.get := by
  obtain ⟨Q, hQ, rfl⟩ := Option.map_eq_some_iff.mp h
  have hs := solveRational_sound B.weights B.tails.get B.heads.get B.sources.get B.targets.get
    (normalizedIndex n k) (List.finRange m) List.mem_finRange hQ
  have he : (Vector.ofFn Q).get = Q := by funext i; simp
  rw [he]
  exact hs

theorem solve_correct : B.solve.isSome = true ↔ B.graphInput.HasSolution := by
  unfold solve graphInput
  rw [Option.isSome_map]
  exact solveRational_correct B.weights B.tails.get B.heads.get B.sources.get B.targets.get
    (normalizedIndex n k) (List.finRange m) List.mem_finRange

/-- The indexed entry builds the dense arc list before dispatch and materializes
the results in input pair order. Charge the arc list even on early exits. -/
def slots : ℕ :=
  m + rationalSlots B.weights B.tails.get B.heads.get B.sources.get B.targets.get
    (normalizedIndex n k) (List.finRange m) List.mem_finRange + k

theorem indexedRationalDSPP :
    (B.solve.isSome = true ↔ B.graphInput.HasSolution) ∧
    (∀ P, B.solve = some P →
      B.graphInput.graph.IsVertexSolution B.sources.get B.targets.get P.get) ∧
    B.slots ≤
      m + (1 + 5 * k ^ 2 + binaryPrepareVisits (n + (pairCount k + pairCount k)) k m +
        (n + (pairCount k + pairCount k) + 1) ^ 2 +
        pairCount k * (n + (pairCount k + pairCount k) + solverWidth (pairCount k) + 1) +
        originalCoefficient k * (n + 1) ^ originalExponent k) + k := by
  refine ⟨B.solve_correct, fun _ => B.solve_sound, ?_⟩
  simpa only [slots, List.length_finRange, Fintype.card_fin] using
    Nat.add_le_add_right
      (Nat.add_le_add_left
        (rationalSlots_le B.weights B.tails.get B.heads.get B.sources.get B.targets.get
          (normalizedIndex n k) (List.finRange m) List.mem_finRange) m) k

/-- Each explicit vertex, arc and pair occupies a record in the input, in addition
to the encoded weight fields. This is a lower bound on its ordinary bit length. -/
def explicitInputBits : ℕ :=
  n + m + k + 1 + B.weights.numeratorBits + B.weights.denominatorBits

private theorem size_le_value (a : ℕ) : a.size ≤ a := by
  apply Nat.size_le.mpr
  induction a with
  | zero => decide
  | succ a ih =>
    have h : 0 < 2 ^ a := by positivity
    rw [pow_succ]
    omega

/-- The precision needed for the comparison keys is polynomial in the length of
the explicit binary input. This bound includes one sign bit and the extra bit
needed when subtracting two centered coordinates. -/
theorem centeredPrecision_le :
    coordinateBits B.weights (n + (pairCount k + pairCount k)) k + 2 ≤
      45 * B.explicitInputBits ^ 2 := by
  let L := B.explicitInputBits
  have hL : 1 ≤ L := by unfold L explicitInputBits; omega
  have hn : n ≤ L := by unfold L explicitInputBits; omega
  have hk : k ≤ L := by unfold L explicitInputBits; omega
  have hb : B.weights.numeratorBits + B.weights.denominatorBits ≤ L := by
    unfold L explicitInputBits
    omega
  have hp : pairCount k ≤ 3 * L := by have := pairCount_le k; omega
  have hN : n + (pairCount k + pairCount k) - 1 ≤ 7 * L := by omega
  have hsize : (pairCount k * (2 * (n + (pairCount k + pairCount k) - 1))).size ≤
      42 * L ^ 2 := by
    exact (size_le_value _).trans (calc
      _ ≤ (3 * L) * (2 * (7 * L)) :=
        Nat.mul_le_mul hp (Nat.mul_le_mul_left 2 hN)
      _ = _ := by ring)
  have hsq : L ≤ L ^ 2 := by
    simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left L hL
  unfold coordinateBits
  change _ ≤ 45 * L ^ 2
  omega


end IndexedBinaryInput

end DSPP.Logarithmic.Preprocess
