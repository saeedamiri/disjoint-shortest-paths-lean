import DSPP.Sparse.SolverOuterExtract
import DSPP.Sparse.SolverOuterFront

namespace DSPP.Logarithmic.Preprocess.IndexedBinaryInput

open DirectedInput Sparse Groundwork

variable {n m k : ℕ} (B : IndexedBinaryInput n m k)

local notation "N₀" => preparedDimension n k
local notation "K₀" => pairCount k
local notation "ι₀" => normalizedIndex n k

abbrev SparseReadyOutput (n k : ℕ) := Bool × Option (Fin (pairCount k) → List (Vertex (Fin n) k))

abbrev SparseReadyRun :=
  ∀ (p : BinaryPrepared (Fin m) N₀ k) (hp : p = B.preparedForInput),
    B.SparsePrepared p hp → (Option ℕ × ℕ × ℕ) → PreparedBitRun (SparseReadyOutput n k)

/-- Specify the two results of the ready stage. The stage can retain the
decision to avoid running it again as part of the recovery interface. -/
def sparseReadyResult (M : CountingMachine) (p : BinaryPrepared (Fin m) N₀ k)
    (hp : p = B.preparedForInput) (prep : B.SparsePrepared p hp) (setup : Option ℕ × ℕ × ℕ) :
    SparseReadyOutput n k :=
  let (level, width, cap) := setup
  (EncodedTable.decideRoot M level prep.1 ι₀ prep.2 width cap source sink,
    EncodedTable.recoverRoot M level prep.1 ι₀ prep.2 width cap source sink)

def SparseReadyAgrees (M : CountingMachine) (run : B.SparseReadyRun) : Prop :=
  ∀ p hp prep setup, (run p hp prep setup).1 = B.sparseReadyResult M p hp prep setup

/-- Execute the prepared outer driver using a supplied priced ready stage. -/
def runSparseWithOuterWork (M : CountingMachine) (solve : B.SparseReadyRun) :
    PreparedBitRun (Bool × Option (Vector (List (Fin m × Fin n)) k)) :=
  let front := B.sparseOuterFrontWithWork M
  match front.1.ready with
  | none => ((false, none), front.2 + 4 * B.preparedAccess)
  | some (prepared, setup) =>
    let rows := solve front.1.data front.1.agrees prepared setup
    let beforeOutput := front.2 + rows.2 + 8 * B.preparedAccess
    match rows.1.2 with
    | none => ((rows.1.1, none), beforeOutput)
    | some Q =>
      let out := recoverWithWork B.preparedAccess ι₀ front.1.data.labels Q
      ((rows.1.1, some out.1), beforeOutput + out.2 + 4 * B.preparedAccess)

theorem runSparseWithOuterWork_result (M : CountingMachine) (solve : B.SparseReadyRun)
    (hSolve : B.SparseReadyAgrees M solve) :
    (B.runSparseWithOuterWork M solve).1 = B.runSparse M := by
  let b := B.preparedForInput
  let table := (B.preparedTableForInput b rfl).cacheTests ι₀
  let comparisons := cacheComparisons (cappedComparisons b.data.table ι₀ source sink) ι₀
  let setup := (selectedLevel M K₀, Sparse.solverWidth K₀, solverCrossings K₀)
  let chosen := B.sparseReadyResult M b rfl (table, comparisons) setup
  have hNative : B.runSparse M = if b.data.reachable then
      (chosen.1, (chosen.2.map (ArcScan.recoverWithTable ι₀ b.labels)).map Vector.ofFn)
    else (false, none) := rfl
  unfold SparseReadyAgrees at hSolve
  rw [hNative]
  unfold runSparseWithOuterWork
  dsimp only
  simp only [B.sparseOuterFrontWithWork_result]
  by_cases h : b.data.reachable = true
  · have hb : B.preparedForInput.data.reachable = true := h
    simp only [h, hb, ↓reduceIte, hSolve]
    rw [show B.sparseReadyResult M B.preparedForInput rfl (table, comparisons) setup = chosen from rfl]
    cases hR : chosen.2 with
    | none => rfl
    | some Q => simp [recoverWithWork_result]
  · have hb : ¬B.preparedForInput.data.reachable = true := h
    simp only [h, hb, ↓reduceIte]

theorem runSparseWithOuterWork_le (M : CountingMachine) (hM : M.Exact) (solve : B.SparseReadyRun)
    (hSolve : B.SparseReadyAgrees M solve) (readyBudget : ℕ)
    (hBudget : ∀ p hp prep,
      (solve p hp prep (selectedLevel M K₀, Sparse.solverWidth K₀, solverCrossings K₀)).2 ≤ readyBudget) :
    (B.runSparseWithOuterWork M solve).2 ≤
      32000 * B.preparedSizeBound ^ 8 + (solverSetupWithWork M K₀).2 + readyBudget := by
  let x := B.preparedSizeBound
  let front := B.sparseOuterFrontWithWork M
  have hFront := B.sparseOuterFrontWithWork_le M
  change front.2 ≤ 30000 * x ^ 8 + (solverSetupWithWork M K₀).2 at hFront
  have h2 : x ^ 2 ≤ x ^ 8 := Nat.pow_le_pow_right B.preparationDimensions_le.1 (by decide)
  have h6 : x ^ 6 ≤ x ^ 8 := Nat.pow_le_pow_right B.preparationDimensions_le.1 (by decide)
  unfold runSparseWithOuterWork
  dsimp only
  rw [show B.sparseOuterFrontWithWork M = front from rfl]
  cases hReady : front.1.ready with
  | none =>
    dsimp only
    change front.2 + 4 * (32 * x ^ 2) ≤ 32000 * x ^ 8 + _ + _
    omega
  | some ready =>
    obtain ⟨prepared, setup⟩ := ready
    obtain ⟨level, width, cap⟩ := setup
    let ran := solve front.1.data front.1.agrees prepared (level, width, cap)
    have hSetup : (level, width, cap) = (selectedLevel M K₀, Sparse.solverWidth K₀, solverCrossings K₀) := by
      have h := congrArg (fun s : B.SparseOuterFront => s.ready.map Prod.snd) (B.sparseOuterFrontWithWork_result M)
      dsimp only at h
      rw [show B.sparseOuterFrontWithWork M = front from rfl, hReady] at h
      split at h
      · exact Option.some.inj h
      · contradiction
    have hRan : ran.2 ≤ readyBudget := by
      unfold ran
      rw [hSetup]
      exact hBudget _ _ _
    dsimp only
    rw [show solve front.1.data front.1.agrees prepared (level, width, cap) = ran from rfl]
    cases hQ : ran.1.2 with
    | none =>
      dsimp only
      change front.2 + ran.2 + 8 * (32 * x ^ 2) ≤ 32000 * x ^ 8 + _ + _
      omega
    | some Q =>
      have hR : EncodedTable.recoverRoot M level prepared.1 ι₀ prepared.2 width cap source sink = some Q := by
        unfold ran at hQ
        rw [hSolve] at hQ
        exact hQ
      have hSol := EncodedTable.recoverRoot_sound M hM level prepared.1 ι₀ prepared.2 width cap hR
      have hWork := B.sparseExtract_le front.1.data.labels Q (sparseSolutionLengths hSol)
      change (recoverWithWork B.preparedAccess ι₀ front.1.data.labels Q).2 ≤ 712 * x ^ 6 at hWork
      dsimp only
      change front.2 + ran.2 + 8 * (32 * x ^ 2) +
        (recoverWithWork B.preparedAccess ι₀ front.1.data.labels Q).2 + 4 * (32 * x ^ 2) ≤
        32000 * x ^ 8 + _ + _
      omega

/-- Decode and encode the first-order graph interface around the same work
valued run used by the typed driver. -/
def runSparseWireWithOuterWork (M : CountingMachine)
    (solve : ∀ {n m k}, (input : IndexedBinaryInput n m k) → input.SparseReadyRun)
    (wire : GraphWire) : PreparedBitRun (Option ResultWire) :=
  let decoded := decodeGraphWireWithWork (graphWireFieldWork wire) wire
  match decoded.1 with
  | none => (none, decoded.2 + 4 * graphWireFieldWork wire)
  | some input =>
    let rows := input.runSparseWithOuterWork M (solve input)
    let work := decoded.2 + rows.2 + 8 * graphWireFieldWork wire
    match rows.1.2 with
    | none => (some (rows.1.1, none), work)
    | some witness =>
      let out := witnessWireWithWork input.preparedAccess witness
      (some (rows.1.1, some out.1), work + out.2 + 4 * graphWireFieldWork wire)

theorem runSparseWireWithOuterWork_result (M : CountingMachine)
    (solve : ∀ {n m k}, (input : IndexedBinaryInput n m k) → input.SparseReadyRun)
    (hSolve : ∀ {n m k} (input : IndexedBinaryInput n m k), input.SparseReadyAgrees M (solve input))
    (wire : GraphWire) : (runSparseWireWithOuterWork M solve wire).1 = runSparseWire M wire := by
  unfold runSparseWireWithOuterWork runSparseWire
  dsimp only
  rw [decodeGraphWireWithWork_result]
  cases h : fromGraphWire wire with
  | none => rfl
  | some input =>
    dsimp only
    rw [input.runSparseWithOuterWork_result M _ (hSolve input)]
    cases hr : (input.runSparse M).2 <;> simp [witnessWireWithWork_result, hr]

private theorem runSparse_pathLengths (M : CountingMachine) (hM : M.Exact)
    {paths : Vector (List (Fin m × Fin n)) k} (h : (B.runSparse M).2 = some paths) :
    ∀ path ∈ paths.toList, path.length ≤ n := by
  have hSolution := B.solveSparse_sound M hM (by simpa only [B.runSparse_result] using h)
  intro path hm
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hm
  let i : Fin k := Fin.cast paths.length_toList j
  rw [List.get_eq_getElem, Vector.getElem_toList]
  change (paths.get i).length ≤ n
  have hVertices := (hSolution.1 i).1.2.length_le_card
  simp only [MGraph.verts, List.length_cons, List.length_map, Fintype.card_fin] at hVertices
  omega

theorem runSparseWireWithOuterWork_le (M : CountingMachine) (hM : M.Exact)
    (solve : ∀ {n m k}, (input : IndexedBinaryInput n m k) → input.SparseReadyRun)
    (hSolve : B.SparseReadyAgrees M (solve B)) (readyBudget : ℕ)
    (hBudget : ∀ p hp prep,
      (solve B p hp prep (selectedLevel M K₀, Sparse.solverWidth K₀, solverCrossings K₀)).2 ≤ readyBudget) :
    (runSparseWireWithOuterWork M solve B.toGraphWire).2 ≤
      (33000 * 32 ^ 8 + 9000) * (len B.toGraphWire) ^ 8 +
        (solverSetupWithWork M K₀).2 + readyBudget := by
  let wire := B.toGraphWire
  let x := B.preparedSizeBound
  let L := len wire
  let pad := graphWireFieldWork wire
  let prep := decodeGraphWireWithWork pad wire
  let rows := B.runSparseWithOuterWork M (solve B)
  let setup := (solverSetupWithWork M K₀).2
  have hdec : prep.1 = some B := (decodeGraphWireWithWork_result pad wire).trans B.fromGraphWire_toGraphWire
  have hx := B.preparationDimensions_le.1
  have h2 : x ^ 2 ≤ x ^ 4 := Nat.pow_le_pow_right hx (by decide)
  have h3 : x ^ 3 ≤ x ^ 4 := Nat.pow_le_pow_right hx (by decide)
  have h4 : x ^ 4 ≤ x ^ 8 := Nat.pow_le_pow_right hx (by decide)
  have hRow := B.runSparseWithOuterWork_le M hM (solve B) hSolve readyBudget hBudget
  have hReady : rows.2 ≤ 32000 * x ^ 8 + setup + readyBudget := hRow
  have hDecode := decodeGraphWireWithWork_le wire
  have hSize : B.explicitInputBits ≤ L := B.explicitInputBits_le_len_toGraphWire
  have hL : 0 < L := by unfold explicitInputBits at hSize; omega
  have hPrep : 33000 * x ^ 8 ≤ 33000 * 32 ^ 8 * L ^ 8 := by
    unfold x preparedSizeBound
    rw [Nat.mul_pow, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSize 8)
  have hDecode8 : prep.2 + 12 * pad ≤ 9000 * L ^ 8 := by
    have hCub : (L + 1) ^ 3 ≤ 8 * L ^ 8 := by
      calc
        _ ≤ (2 * L) ^ 3 := Nat.pow_le_pow_left (by omega) _
        _ = 8 * L ^ 3 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (by decide))
    have hPad : pad ≤ 16 * L ^ 8 := by
      have h := Nat.pow_le_pow_right hL (show 1 ≤ 8 by decide)
      simp only [pow_one] at h
      change 8 * (L + 1) ≤ 16 * L ^ 8
      omega
    have hD : 1024 * (L + 1) ^ 3 ≤ 8192 * L ^ 8 := Nat.mul_le_mul_left 1024 hCub
    change prep.2 ≤ 1024 * (L + 1) ^ 3 at hDecode
    exact (Nat.add_le_add (hDecode.trans hD) (Nat.mul_le_mul_left 12 hPad)).trans
      (by rw [← Nat.mul_assoc, ← Nat.add_mul]; gcongr <;> decide)
  have hEncode (paths : Vector (List (Fin m × Fin n)) k)
      (hPaths : (B.runSparse M).2 = some paths) :
      (witnessWireWithWork B.preparedAccess paths).2 ≤ 672 * x ^ 4 := by
    have hn : n ≤ x := (Nat.le_succ _).trans B.preparationDimensions_le.2.1
    have hk : k ≤ x := (Nat.le_add_right _ _).trans B.preparationDimensions_le.2.2.2.1
    calc
      _ ≤ (k * (8 * n + 11) + 2) * B.preparedAccess :=
        witnessWireWithWork_le _ n _ (B.runSparse_pathLengths M hM hPaths)
      _ ≤ (x * (8 * x + 11) + 2) * (32 * x ^ 2) := by
        unfold preparedAccess
        gcongr
      _ = 256 * x ^ 4 + 352 * x ^ 3 + 64 * x ^ 2 := by ring
      _ ≤ _ := by omega
  unfold runSparseWireWithOuterWork
  dsimp only
  rw [show decodeGraphWireWithWork (graphWireFieldWork wire) wire = prep from rfl, hdec]
  dsimp only
  rw [show B.runSparseWithOuterWork M (solve B) = rows from rfl]
  rw [Nat.add_mul]
  cases hp : rows.1.2 with
  | none => dsimp only; omega
  | some paths =>
    have hr := B.runSparseWithOuterWork_result M (solve B) hSolve
    change rows.1 = B.runSparse M at hr
    have hOut := hEncode paths (by rwa [← hr])
    dsimp only
    omega

end DSPP.Logarithmic.Preprocess.IndexedBinaryInput
