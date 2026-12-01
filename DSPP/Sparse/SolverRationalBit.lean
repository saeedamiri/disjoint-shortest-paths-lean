import DSPP.Sparse.SolverRationalCache
import DSPP.Sparse.SolverReplayCharge

namespace DSPP.Logarithmic.Preprocess.IndexedBinaryInput

open DirectedInput Sparse

variable {n m k : ℕ} (B : IndexedBinaryInput n m k)

/-- Exact preparation, caching the Boolean tables, and indexed witness
    reconstruction pay a square in the binary word envelope per operation. -/
def sparseBitPreparation : ℕ :=
  let K := pairCount k
  let N := n + (K + K)
  let L := B.explicitInputBits
  (B.sparsePreparationVisits + 4 * (K + 1) * (N + 1) ^ 3) * (64 * L ^ 2) ^ 2

theorem sparsePreparationWordBounds (i : Fin (pairCount k)) (v : Vertex (Fin n) k) :
    let index := normalizedIndex n k
    let b := prepareBinary B.weights B.tails.get B.heads.get B.sources.get B.targets.get index (List.finRange m)
    coordinateBits B.weights (n + (pairCount k + pairCount k)) k + 2 ≤ 64 * B.explicitInputBits ^ 2 ∧
      (cappedDistance b.data.table (index (source i)) (index (sink i)) (index v)).size ≤
        64 * B.explicitInputBits ^ 2 := by
  let L := B.explicitInputBits
  have hL : 0 < L := by unfold L explicitInputBits; omega
  have hSq : L ≤ L ^ 2 := by simpa only [pow_one] using Nat.pow_le_pow_right hL (by decide : 1 ≤ 2)
  refine ⟨B.centeredPrecision_le.trans (Nat.mul_le_mul_right _ (by decide)), ?_⟩
  exact (B.sparsePositionBits_le i v).trans (Nat.mul_le_mul (by decide) hSq)

theorem sparseBitPreparation_le : B.sparseBitPreparation ≤ 60000000 * B.explicitInputBits ^ 8 := by
  let K := pairCount k
  let N := n + (K + K)
  let L := B.explicitInputBits
  have hK : K + 1 ≤ 4 * L := by
    have := pairCount_le k
    unfold K L explicitInputBits
    omega
  have hN : N + 1 ≤ 8 * L := by
    have := pairCount_le k
    unfold N K L explicitInputBits
    omega
  have hCache : 4 * (K + 1) * (N + 1) ^ 3 ≤ 8192 * L ^ 4 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hK) (Nat.pow_le_pow_left hN 3)).trans_eq ?_
    ring
  have hVisits := B.sparsePreparationVisits_le
  unfold sparseBitPreparation
  change (B.sparsePreparationVisits + 4 * (K + 1) * (N + 1) ^ 3) * (64 * L ^ 2) ^ 2 ≤ _
  calc
    _ ≤ (5000 * L ^ 4 + 8192 * L ^ 4) * (64 * L ^ 2) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.add_le_add hVisits hCache)
    _ = 54034432 * L ^ 8 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

def retainedTraversalScale (N k : ℕ) : ℕ :=
  let w := Sparse.solverWidth k
  EncodedTable.structuralCoefficient k w * (N + 2) ^ structuralExponent k w

/-- Work envelope for the eager rational driver. Grouped queries use the
    represented provider tape. The graph and table records retained by the
    caller receive a separate sequential scan factor. -/
def sparseBitWork (M : CountingMachine) (degree : ℕ) : ℕ :=
  let index := normalizedIndex n k
  let arcs := List.finRange m
  let b := prepareBinary B.weights B.tails.get B.heads.get B.sources.get B.targets.get index arcs
  B.sparseBitPreparation + if b.data.reachable then
    let input := (binaryTableInput B.weights B.tails.get B.heads.get B.sources.get B.targets.get
      index arcs List.mem_finRange b rfl).cacheTests index
    let T := cacheComparisons (cappedComparisons b.data.table index source sink) index
    let K := pairCount k
    let N := n + (K + K)
    (EncodedTable.observedBitTraversalWork M input index T degree source sink +
      EncodedTable.structuralSlots N K (Sparse.solverWidth K)) * retainedTraversalScale N K
  else 0

noncomputable def indexedBitExponent (M : CountingMachine) (R : ℝ) (k C₀ C₁ degree preparation : ℕ) : ℝ :=
  totalExponent M R k C₀ C₁ (degree + 2) preparation + structuralExponent k (Sparse.solverWidth k)

def indexedBitCoefficient (M : CountingMachine) (k C₁ degree : ℕ) : ℕ :=
  EncodedTable.bitTraversalCoefficient M k C₁ degree * EncodedTable.structuralCoefficient k (Sparse.solverWidth k)

theorem indexedBitExponent_nonnegative (M : CountingMachine) (R : ℝ) (k C₀ C₁ degree preparation : ℕ) :
    0 ≤ indexedBitExponent M R k C₀ C₁ degree preparation := by
  unfold indexedBitExponent
  rw [← structural_add_localBitExponent]
  exact add_nonneg
    (add_nonneg (by positivity) (localBitExponent_nonnegative M R k C₀ C₁ degree preparation))
    (by positivity)

theorem sparseBitWork_le (M : CountingMachine) (e : ℕ → ℝ) (R : ℝ) (C₀ C₁ degree preparation : ℕ)
    (hM : M.Counted e R C₀ C₁) (hR : 0 ≤ R) (hPreparation : max 28 (4 * C₁) ≤ preparation) :
    let K := pairCount k
    let N := n + (K + K)
    (B.sparseBitWork M degree : ℝ) ≤
      60000000 * (B.explicitInputBits : ℝ) ^ 8 +
        indexedBitCoefficient M K C₁ degree * ((N : ℝ) + 2) ^ indexedBitExponent M R K C₀ C₁ degree preparation := by
  let index := normalizedIndex n k
  let arcs := List.finRange m
  let b := prepareBinary B.weights B.tails.get B.heads.get B.sources.get B.targets.get index arcs
  let input := (binaryTableInput B.weights B.tails.get B.heads.get B.sources.get B.targets.get
    index arcs List.mem_finRange b rfl).cacheTests index
  let T := cacheComparisons (cappedComparisons b.data.table index source sink) index
  let K := pairCount k
  let N := n + (K + K)
  let X := (N : ℝ) + 2
  have hXcast : X = (n : ℝ) + ((K : ℝ) + K) + 2 := by simp only [X, N, Nat.cast_add]
  let I := indexedBitCoefficient M K C₁ degree
  let E := indexedBitExponent M R K C₀ C₁ degree preparation
  have hk : 2 ≤ K := two_le_pairCount k
  let : NeZero K := ⟨by omega⟩
  have hN : 0 < N := by unfold N; omega
  have hV : (Finset.univ : Finset (Vertex (Fin n) k)).Nonempty :=
    ⟨source ⟨0, by omega⟩, Finset.mem_univ _⟩
  have hPrep : (B.sparseBitPreparation : ℝ) ≤ 60000000 * (B.explicitInputBits : ℝ) ^ 8 := by
    exact_mod_cast B.sparseBitPreparation_le
  have hw := EncodedTable.observedBitTraversalWork_le M input index T e R C₀ C₁ degree preparation
    hM hR hPreparation hN source sink hV
  unfold sparseBitWork
  dsimp only
  push_cast
  apply add_le_add hPrep
  split
  · have hScale : (retainedTraversalScale N K : ℝ) =
        EncodedTable.structuralCoefficient K (Sparse.solverWidth K) * X ^ (structuralExponent K (Sparse.solverWidth K) : ℝ) := by
      unfold retainedTraversalScale
      push_cast
      rw [Real.rpow_natCast]
    rw [hScale]
    have hScaleNonneg : 0 ≤ (EncodedTable.structuralCoefficient K (Sparse.solverWidth K) : ℝ) *
        X ^ (structuralExponent K (Sparse.solverWidth K) : ℝ) := by positivity
    have hWork :
        (EncodedTable.observedBitTraversalWork M input index T degree source sink : ℝ) +
            EncodedTable.structuralSlots N K (Sparse.solverWidth K) ≤
          EncodedTable.bitTraversalCoefficient M K C₁ degree *
            X ^ totalExponent M R K C₀ C₁ (degree + 2) preparation := by
      simpa only [Nat.cast_add, hXcast] using hw
    refine (mul_le_mul_of_nonneg_right hWork hScaleNonneg).trans_eq ?_
    rw [← hXcast]
    change _ = (I : ℝ) * X ^ E
    unfold I E indexedBitCoefficient indexedBitExponent
    rw [Real.rpow_add (by unfold X; positivity)]
    push_cast
    ring
  · positivity

noncomputable def indexedExponentFactor (M : CountingMachine) (R : ℝ) (C₀ C₁ degree preparation : ℕ) : ℝ :=
  totalExponentCoefficient M R C₀ C₁ (degree + 2) preparation + 64038

theorem indexedBitExponent_le (M : CountingMachine) (hSeed : 1 ≤ M.seed) (R : ℝ) (hR : 0 ≤ R)
    (k C₀ C₁ degree preparation : ℕ) [NeZero k] :
    indexedBitExponent M R k C₀ C₁ degree preparation ≤
      indexedExponentFactor M R C₀ C₁ degree preparation * sparseExponent k := by
  have h := totalExponent_le M hSeed R hR k C₀ C₁ (degree + 2) preparation
  have hLinear := linear_le_sparseExponent k
  have hWidth := width_le_sparseExponent k
  have hOne : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hStructural : (structuralExponent k (Sparse.solverWidth k) : ℝ) ≤ 64038 * sparseExponent k := by
    unfold structuralExponent
    push_cast
    linarith only [hLinear, hWidth, hOne]
  unfold indexedBitExponent indexedExponentFactor
  rw [add_mul]
  exact add_le_add h hStructural

def sparseParameterFactor (M : CountingMachine) (C₁ degree C k : ℕ) : ℕ :=
  let K := pairCount k
  indexedBitCoefficient M K C₁ degree * (K + 1) ^ (C * K ^ 2)

/-- Pull back the normalized bound to the original graph. The normalized
    pair count handles zero and one requested pair. -/
theorem sparseBitWork_le_manuscript (M : CountingMachine) (e : ℕ → ℝ) (R : ℝ)
    (C₀ C₁ degree preparation C : ℕ) (hM : M.Counted e R C₀ C₁) (hR : 0 ≤ R)
    (hPreparation : max 28 (4 * C₁) ≤ preparation)
    (hC : indexedExponentFactor M R C₀ C₁ degree preparation ≤ C) :
    (B.sparseBitWork M degree : ℝ) ≤
      60000000 * (B.explicitInputBits : ℝ) ^ 8 +
        sparseParameterFactor M C₁ degree C k * ((n : ℝ) + 2) ^ (2 * C * manuscriptExponent (pairCount k)) := by
  let K := pairCount k
  let N := n + (K + K)
  let E := indexedBitExponent M R K C₀ C₁ degree preparation
  have hk : 2 ≤ K := two_le_pairCount k
  let : NeZero K := ⟨by omega⟩
  have hPair : pairCount K = K := by rw [pairCount_eq_max, max_eq_right hk]
  have hQ : 0 ≤ sparseExponent K := (Nat.cast_nonneg K : 0 ≤ (K : ℝ)).trans (linear_le_sparseExponent K)
  have hRate : E ≤ (C : ℝ) * sparseExponent (pairCount K) := by
    rw [hPair]
    exact (indexedBitExponent_le M hM.positiveSeed R hR K C₀ C₁ degree preparation).trans
      (mul_le_mul_of_nonneg_right hC hQ)
  have hOrig := originalVertexPower_le n K C hk (indexedBitExponent_nonnegative M R K C₀ C₁ degree preparation) hRate
  rw [hPair] at hOrig
  have hScale : ((N : ℝ) + 2) ^ E ≤
      (((K + 1) ^ (C * K ^ 2) : ℕ) : ℝ) * ((n : ℝ) + 2) ^ (2 * C * manuscriptExponent K) := by
    simpa only [N, Nat.cast_add, Nat.cast_ofNat] using hOrig
  refine (B.sparseBitWork_le M e R C₀ C₁ degree preparation hM hR hPreparation).trans (add_le_add le_rfl ?_)
  change (indexedBitCoefficient M K C₁ degree : ℝ) * ((N : ℝ) + 2) ^ E ≤ _
  calc
    _ ≤ (indexedBitCoefficient M K C₁ degree : ℝ) *
        ((((K + 1) ^ (C * K ^ 2) : ℕ) : ℝ) * ((n : ℝ) + 2) ^ (2 * C * manuscriptExponent K)) :=
      mul_le_mul_of_nonneg_left hScale (by positivity)
    _ = _ := by unfold sparseParameterFactor; push_cast; ring

end DSPP.Logarithmic.Preprocess.IndexedBinaryInput
