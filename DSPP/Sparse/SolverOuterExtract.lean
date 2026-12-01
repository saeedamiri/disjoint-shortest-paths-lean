import DSPP.Sparse.SolverOuterPrep
import DSPP.Sparse.SolverWire

namespace DSPP.Logarithmic.Preprocess

open DirectedInput

variable {N m p n : Nat}

/-- Read an address, inspect the label tag and project a base-arc step in
one pass. The fixed field operations cover the normalized index conversions,
list traversal, label reads and union tags. Discard synthetic arcs by tag. -/
def projectStepsWithWork (field : Nat) (index : Vertex (Fin N) p ≃ Fin n)
    (labels : ArcScan.Table (Arc (Fin m) p) n) :
    Vertex (Fin N) p → List (Vertex (Fin N) p) → List (Fin m × Fin N) × Nat
  | _, [] => ([], field)
  | u, v :: vs =>
    let addr := arcIndexArithmetic (index u) (index v)
    let work := (addr.2.map ArithmeticStep.bitWork).sum + 17 * field
    match ArcScan.get labels ⟨addr.1, (finProdFinEquiv (index u, index v)).isLt⟩ with
    | none => ([], work)
    | some e =>
      let tail := projectStepsWithWork field index labels v vs
      match e, v with
      | .inl a, .inl w => ((a, w) :: tail.1, tail.2 + work + field)
      | _, _ => (tail.1, tail.2 + work)

theorem projectStepsWithWork_result (field : Nat) (index : Vertex (Fin N) p ≃ Fin n)
    (labels : ArcScan.Table (Arc (Fin m) p) n) (u : Vertex (Fin N) p)
    (vs : List (Vertex (Fin N) p)) :
    (projectStepsWithWork field index labels u vs).1 =
      projectSteps (ArcScan.readSteps (ArcScan.lookup index labels) u vs) := by
  induction vs generalizing u with
  | nil => rfl
  | cons v vs ih =>
    have he : (⟨(arcIndexArithmetic (index u) (index v)).1,
      (finProdFinEquiv (index u, index v)).isLt⟩ : Fin (n * n)) =
        finProdFinEquiv (index u, index v) :=
      Fin.ext (arcIndexArithmetic_result ..)
    cases h : ArcScan.get labels (finProdFinEquiv (index u, index v)) with
    | none => simp only [projectStepsWithWork, ArcScan.lookup, ArcScan.readSteps, he, h]; rfl
    | some e =>
      simp only [projectStepsWithWork, ArcScan.lookup, ArcScan.readSteps, he, h]
      cases e <;> cases v <;> simp [projectSteps, ih]

theorem projectStepsWithWork_work (field : Nat) (index : Vertex (Fin N) p ≃ Fin n)
    (labels : ArcScan.Table (Arc (Fin m) p) n) (u : Vertex (Fin N) p)
    (vs : List (Vertex (Fin N) p)) :
    (projectStepsWithWork field index labels u vs).2 ≤
      field + vs.length * (2 * ((n * n).size + 1) ^ 2 + 18 * field) := by
  induction vs generalizing u with
  | nil => simp [projectStepsWithWork]
  | cons v vs ih =>
    have haddr := arcIndexArithmetic_bitWork (index u) (index v)
    unfold projectStepsWithWork
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    dsimp only
    split
    · omega
    · rename_i e _
      have ht := ih v
      cases e <;> cases v <;> dsimp only <;> omega

/-- Each output pair stores its list header, its projected arc/vertex
records, and the dense label lookups that were reached. -/
def recoverWithWork (field : Nat) (index : Vertex (Fin N) p ≃ Fin n)
    (labels : ArcScan.Table (Arc (Fin m) p) n)
    (Q : Fin (pairCount p) → List (Vertex (Fin N) p)) :
    Vector (List (Fin m × Fin N)) p × Nat :=
  let runs := Vector.ofFn fun i : Fin p =>
    let j := originalPair i
    projectStepsWithWork field index labels (source j) (Q j).tail
  (runs.map Prod.fst, ((List.finRange p).map (fun i => (runs.get i).2 + 3 * field)).sum)

theorem recoverWithWork_result (field : Nat) (index : Vertex (Fin N) p ≃ Fin n)
    (labels : ArcScan.Table (Arc (Fin m) p) n)
    (Q : Fin (pairCount p) → List (Vertex (Fin N) p)) :
    (recoverWithWork field index labels Q).1 = Vector.ofFn (ArcScan.recoverWithTable index labels Q) := by
  ext i
  simp [recoverWithWork, projectStepsWithWork_result, ArcScan.recoverWithTable, projectSolution]

theorem recoverWithWork_le (field : Nat) (index : Vertex (Fin N) p ≃ Fin n)
    (labels : ArcScan.Table (Arc (Fin m) p) n) (Q : Fin (pairCount p) → List (Vertex (Fin N) p))
    (hQ : ∀ i, (Q i).length ≤ n) :
    (recoverWithWork field index labels Q).2 ≤
      p * (4 * field + n * (2 * ((n * n).size + 1) ^ 2 + 18 * field)) := by
  let c := 2 * ((n * n).size + 1) ^ 2 + 18 * field
  have h (i : Fin p) :
      (projectStepsWithWork field index labels (source (originalPair i)) (Q (originalPair i)).tail).2 +
          3 * field ≤ 4 * field + n * c := by
    have ht : (Q (originalPair i)).tail.length ≤ n :=
      (show (Q (originalPair i)).tail.length ≤ (Q (originalPair i)).length by simp).trans (hQ _)
    have hw := projectStepsWithWork_work field index labels (source (originalPair i)) (Q (originalPair i)).tail
    change _ ≤ field + (Q (originalPair i)).tail.length * c at hw
    have hMul := Nat.mul_le_mul_right c ht
    omega
  simp only [recoverWithWork, Vector.get_ofFn, ← List.ofFn_eq_map, List.sum_ofFn]
  calc
    _ ≤ ∑ _i : Fin p, (4 * field + n * c) := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp [c]

theorem recoverWithWork_length (field : Nat) (index : Vertex (Fin N) p ≃ Fin n)
    (labels : ArcScan.Table (Arc (Fin m) p) n) (Q : Fin (pairCount p) → List (Vertex (Fin N) p))
    (i : Fin p) : ((recoverWithWork field index labels Q).1.get i).length ≤ (Q (originalPair i)).length := by
  rw [recoverWithWork_result, Vector.get_ofFn]
  unfold ArcScan.recoverWithTable projectSolution
  let pick := ArcScan.lookup index labels
  have hSteps (u : Vertex (Fin N) p) (xs : List (Vertex (Fin N) p)) :
      (ArcScan.readSteps pick u xs).length ≤ xs.length := by
    induction xs generalizing u with
    | nil => simp [ArcScan.readSteps]
    | cons v xs ih =>
      unfold ArcScan.readSteps
      split
      · simp
      · simpa only [List.length_cons, Nat.succ_le_succ_iff] using ih v
  exact (List.length_filterMap_le _ _).trans
    ((hSteps (source (originalPair i)) (Q (originalPair i)).tail).trans (by simp))

namespace IndexedBinaryInput

variable (B : IndexedBinaryInput N m p)

/-- Every chosen root path fits in the normalized vertex arena. -/
theorem sparseSolutionLengths {G : Instance (Vertex (Fin N) p) (pairCount p)}
    {Q : Fin (pairCount p) → List (Vertex (Fin N) p)} (h : G.IsSolution Q) :
    ∀ i, (Q i).length ≤ preparedDimension N p := by
  intro i
  have hcard := (Fintype.card_congr (normalizedIndex N p)).trans (Fintype.card_fin _)
  change (Q i).length ≤ N + (pairCount p + pairCount p)
  rw [← hcard]
  exact ((h.1 i).1.2).length_le_card

theorem sparseExtract_le (labels : preparedLabelTable N m p)
    (Q : Fin (pairCount p) → List (Vertex (Fin N) p))
    (hQ : ∀ i, (Q i).length ≤ preparedDimension N p) :
    (recoverWithWork B.preparedAccess (normalizedIndex N p) labels Q).2 ≤
      712 * B.preparedSizeBound ^ 6 := by
  let x := B.preparedSizeBound
  let N₀ := preparedDimension N p
  have hx := B.preparationDimensions_le.1
  have hp : p ≤ x := (Nat.le_add_right _ _).trans B.preparationDimensions_le.2.2.2.1
  have hn : N₀ ≤ x := (Nat.le_succ _).trans B.preparationDimensions_le.2.2.2.2.2
  have hx2 := Nat.one_le_pow 2 x hx
  have h3 : x ^ 3 ≤ x ^ 6 := Nat.pow_le_pow_right hx (by decide)
  have h4 : x ^ 4 ≤ x ^ 6 := Nat.pow_le_pow_right hx (by decide)
  have hSize : (N₀ * N₀).size + 1 ≤ 2 * x ^ 2 := by
    have h : (N₀ * N₀).size ≤ x ^ 2 :=
      ((preparedSize_le (N₀ * N₀)).trans (Nat.mul_le_mul hn hn)).trans_eq (pow_two x).symm
    omega
  calc
    _ ≤ p * (4 * B.preparedAccess + N₀ * (2 * ((N₀ * N₀).size + 1) ^ 2 + 18 * B.preparedAccess)) :=
      recoverWithWork_le _ _ _ _ hQ
    _ ≤ x * (4 * (32 * x ^ 2) + x * (2 * (2 * x ^ 2) ^ 2 + 18 * (32 * x ^ 2))) := by
      unfold preparedAccess
      gcongr
    _ = 8 * x ^ 6 + 576 * x ^ 4 + 128 * x ^ 3 := by ring
    _ ≤ _ := by change _ ≤ 712 * x ^ 6; omega

private def wirePathWithWork {n m : ℕ} (field : ℕ) :
    List (Fin m × Fin n) → PreparedBitRun (List (ℕ × ℕ))
  | [] => ([], field)
  | s :: ss =>
    let tail := wirePathWithWork field ss
    ((s.1.val, s.2.val) :: tail.1, tail.2 + 8 * field)

private theorem wirePathWithWork_spec {n m : ℕ} (field : ℕ) (xs : List (Fin m × Fin n)) :
    (wirePathWithWork field xs).1 = xs.map (fun s => (s.1.val, s.2.val)) ∧
      (wirePathWithWork field xs).2 = (8 * xs.length + 1) * field := by
  induction xs with
  | nil => simp [wirePathWithWork]
  | cons s xs ih =>
    simp only [wirePathWithWork, List.map_cons, List.length_cons, ih.1, ih.2, true_and]
    ring

private def wirePathsWithWork {n m : ℕ} (field : ℕ) :
    List (List (Fin m × Fin n)) → PreparedBitRun WitnessWire
  | [] => ([], field)
  | path :: paths =>
    let head := wirePathWithWork field path
    let tail := wirePathsWithWork field paths
    (head.1 :: tail.1, head.2 + tail.2 + 5 * field)

private theorem wirePathsWithWork_result {n m : ℕ} (field : ℕ) (xs : List (List (Fin m × Fin n))) :
    (wirePathsWithWork field xs).1 = xs.map (List.map fun s => (s.1.val, s.2.val)) := by
  induction xs with
  | nil => rfl
  | cons path paths ih => simp only [wirePathsWithWork, (wirePathWithWork_spec field path).1, List.map_cons, ih]

def witnessWireWithWork (field : ℕ) (paths : Vector (List (Fin m × Fin N)) p) :
    PreparedBitRun WitnessWire :=
  let r := wirePathsWithWork field paths.toList
  -- The vector-to-list view may copy one outer list node per header.
  (r.1, r.2 + (5 * p + 1) * field)

theorem witnessWireWithWork_result (field : ℕ) (paths : Vector (List (Fin m × Fin N)) p) :
    (witnessWireWithWork field paths).1 = witnessWire paths := wirePathsWithWork_result field _

private theorem wirePathsWithWork_le {n m : ℕ} (field bound : ℕ) (paths : List (List (Fin m × Fin n)))
    (h : ∀ path ∈ paths, path.length ≤ bound) :
    (wirePathsWithWork field paths).2 ≤ field + paths.length * ((8 * bound + 6) * field) := by
  induction paths with
  | nil => simp [wirePathsWithWork]
  | cons path paths ih =>
    have hHead := Nat.mul_le_mul_right field (show 8 * path.length + 1 ≤ 8 * bound + 1 by
      have h := h path (by simp)
      omega)
    have hTail := ih (fun path hp => h path (List.mem_cons_of_mem _ hp))
    simp only [wirePathsWithWork, (wirePathWithWork_spec field path).2, List.length_cons]
    rw [show (paths.length + 1) * ((8 * bound + 6) * field) =
      paths.length * ((8 * bound + 6) * field) + (8 * bound + 1) * field + 5 * field by ring]
    omega

theorem witnessWireWithWork_le (field bound : ℕ) (paths : Vector (List (Fin m × Fin N)) p)
    (h : ∀ path ∈ paths.toList, path.length ≤ bound) :
    (witnessWireWithWork field paths).2 ≤ (p * (8 * bound + 11) + 2) * field := by
  have hr := wirePathsWithWork_le field bound paths.toList h
  rw [Vector.length_toList] at hr
  unfold witnessWireWithWork
  exact (Nat.add_le_add_right hr _).trans_eq (by ring)

end IndexedBinaryInput
end DSPP.Logarithmic.Preprocess
