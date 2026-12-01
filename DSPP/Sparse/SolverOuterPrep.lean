import DSPP.Logarithmic.PreparedBitOrder
import DSPP.Sparse.SolverRationalCache

namespace DSPP.Logarithmic.Preprocess.IndexedBinaryInput

open DirectedInput Sparse

variable {n m k : ℕ} (B : IndexedBinaryInput n m k)

local notation "N₀" => preparedDimension n k
local notation "K₀" => pairCount k
local notation "ι₀" => normalizedIndex n k

/-- Populate a dense rectangle. Row and column iterations charge their
indexed field writes and the row loop charges for storing each row handle. -/
private def denseRectangle {α : Type*} {r c : ℕ} (field : ℕ)
    (cell : Fin r → Fin c → PreparedBitRun α) :
    PreparedBitRun (Vector (Vector α c) r) :=
  preparedRunVector fun i =>
    let row := preparedRunVector fun j =>
      let a := cell i j
      (a.1, a.2 + 5 * field)
    (row.1, row.2 + 5 * field)

@[simp] private theorem denseRectangle_result {α : Type*} {r c : ℕ} (field : ℕ)
    (cell : Fin r → Fin c → PreparedBitRun α) :
    (denseRectangle field cell).1 = Vector.ofFn (fun i => Vector.ofFn fun j => (cell i j).1) := by
  simp [denseRectangle]

private theorem denseRectangle_work {α : Type*} {r c : ℕ} (field cap : ℕ)
    (cell : Fin r → Fin c → PreparedBitRun α) (h : ∀ i j, (cell i j).2 ≤ cap) :
    (denseRectangle field cell).2 ≤ r * (c * (cap + 5 * field) + 5 * field) := by
  apply preparedRunVector_work
  intro i
  apply Nat.add_le_add_right
  exact preparedRunVector_work _ _ (fun j => Nat.add_le_add_right (h i j) _)

private def denseBox {α : Type*} {r c d : ℕ} (field : ℕ)
    (cell : Fin r → Fin c → Fin d → PreparedBitRun α) :
    PreparedBitRun (Vector (Vector (Vector α d) c) r) :=
  preparedRunVector fun i =>
    let plane := denseRectangle field (cell i)
    (plane.1, plane.2 + 5 * field)

@[simp] private theorem denseBox_result {α : Type*} {r c d : ℕ} (field : ℕ)
    (cell : Fin r → Fin c → Fin d → PreparedBitRun α) :
    (denseBox field cell).1 =
      Vector.ofFn (fun i => Vector.ofFn fun j => Vector.ofFn fun l => (cell i j l).1) := by
  simp [denseBox]

private theorem denseBox_work {α : Type*} {r c d : ℕ} (field cap : ℕ)
    (cell : Fin r → Fin c → Fin d → PreparedBitRun α) (h : ∀ i j l, (cell i j l).2 ≤ cap) :
    (denseBox field cell).2 ≤ r * (c * (d * (cap + 5 * field) + 5 * field) + 5 * field) := by
  apply preparedRunVector_work
  intro i
  exact Nat.add_le_add_right (denseRectangle_work field cap (cell i) (h i)) _

private def cachedEdge (p : Prepared N₀ K₀) :
    PreparedBitRun (Vector (Vector (Vector Bool N₀) N₀) K₀) :=
  denseBox B.preparedAccess fun j u v => (p.inD j u v, 12 * B.preparedAccess)

private def classCell (p : Prepared N₀ K₀) (u v : Fin N₀) : PreparedBitRun Bool :=
  let field := B.preparedAccess
  let check := preparedAll (fun i =>
    let a := p.coordinate u i
    let b := p.coordinate v i
    (decide (a = b), (ArithmeticStep.compare a b).bitWork + 12 * field))
    field (List.finRange K₀)
  (check.1, check.2 + (4 * K₀ + 4) * field)

private def cachedClass (p : Prepared N₀ K₀) :
    PreparedBitRun (Vector (Vector Bool N₀) N₀) :=
  denseRectangle B.preparedAccess (B.classCell p)

private def capCell (D : Distances N₀) (j : Fin K₀) (u : Fin N₀) : PreparedBitRun ℕ :=
  let s := ι₀ (source j)
  let t := ι₀ (sink j)
  let d := (getDistance D s t).getD 0
  let a := (getDistance D s u).getD d
  (min a d, (ArithmeticStep.compare a d).bitWork + 20 * B.preparedAccess)

private def cachedCaps (D : Distances N₀) : PreparedBitRun (Vector (Vector ℕ N₀) K₀) :=
  denseRectangle B.preparedAccess (B.capCell D)

private def compareCaps (position : Vector (Vector ℕ N₀) K₀) (j : Fin K₀) (u v : Fin N₀) :
    PreparedBitRun Bool :=
  let a := (position.get j).get u
  let b := (position.get j).get v
  (decide (a ≤ b), (ArithmeticStep.compare a b).bitWork + 12 * B.preparedAccess)

private def cachedCapsTests (D : Distances N₀) :
    PreparedBitRun (Vector (Vector (Vector Bool N₀) N₀) K₀) :=
  let positions := B.cachedCaps D
  let tests := denseBox B.preparedAccess (B.compareCaps positions.1)
  (tests.1, positions.2 + tests.2)

private def cachedComparisons (D : Distances N₀) : PreparedBitRun (Comparisons (Vertex (Fin n) k) K₀) :=
  let tests := B.cachedCapsTests D
  (fun j u v => ((tests.1.get j).get (ι₀ u)).get (ι₀ v), tests.2)

private theorem cachedComparisons_result (D : Distances N₀) :
    (B.cachedComparisons D).1 = cacheComparisons (cappedComparisons D ι₀ source sink) ι₀ := by
  rw [cacheComparisons_eq]
  funext j u v
  simp [cachedComparisons, cachedCapsTests, cachedCaps, capCell, compareCaps,
    cappedComparisons, cappedDistance]

private def cachedSparseTable (p : BinaryPrepared (Fin m) N₀ k) (hp : p = B.preparedForInput) :
    PreparedBitRun (TableInput (binaryModel B.weights B.tails.get B.heads.get B.sources.get
      B.targets.get ι₀ (List.finRange m) List.mem_finRange p hp)) :=
  let order := B.preparedOrder p
  let edges := B.cachedEdge p.data
  let classes := B.cachedClass p.data
  let raw := B.preparedTableForInput p hp
  let edge := fun i u v => ((edges.1.get i).get (ι₀ u)).get (ι₀ v)
  let same := fun u v => ((classes.1.get (ι₀ u)).get (ι₀ v))
  let rank := fun v => (B.preparedRank p v).1
  have ho : order.1 = raw.vertices := B.preparedOrder_result p hp
  have he : edge = raw.edge := by
    funext j u v
    simp [edge, edges, cachedEdge] <;> rfl
  have hs : same = raw.same := by
    funext u v
    simp [same, classes, cachedClass, classCell, preparedAll_result] <;> rfl
  have hr : rank = raw.rank := funext (B.preparedRank_result p hp)
  (⟨order.1, ho.symm ▸ raw.vertices_nodup, ho.symm ▸ raw.vertices_complete, edge,
    he.symm ▸ raw.edge_spec, same, hs.symm ▸ raw.same_spec, rank,
    ho.symm ▸ hr.symm ▸ raw.order, by rw [he, hs, hr]; exact raw.edge_order⟩,
    order.2 + edges.2 + classes.2 + 12 * B.preparedAccess)

private theorem cachedSparseTable_result (p : BinaryPrepared (Fin m) N₀ k) (hp : p = B.preparedForInput) :
    (B.cachedSparseTable p hp).1 = (B.preparedTableForInput p hp).cacheTests ι₀ := by
  rw [TableInput.cacheTests_eq]
  unfold cachedSparseTable
  dsimp only
  have ho := B.preparedOrder_result p hp
  have he : (fun i u v => ((((B.cachedEdge p.data).1.get i).get (ι₀ u)).get (ι₀ v))) =
      (B.preparedTableForInput p hp).edge := by
    funext j u v
    simp [cachedEdge] <;> rfl
  have hs : (fun u v => (((B.cachedClass p.data).1.get (ι₀ u)).get (ι₀ v))) =
      (B.preparedTableForInput p hp).same := by
    funext u v
    simp [cachedClass, classCell, preparedAll_result] <;> rfl
  have hr : (fun v => (B.preparedRank p v).1) = (B.preparedTableForInput p hp).rank :=
    funext (B.preparedRank_result p hp)
  congr

def SparsePrepared (p : BinaryPrepared (Fin m) N₀ k) (hp : p = B.preparedForInput) :=
  TableInput (binaryModel B.weights B.tails.get B.heads.get B.sources.get B.targets.get
    ι₀ (List.finRange m) List.mem_finRange p hp) × Comparisons (Vertex (Fin n) k) K₀

/-- Install the table interface using the measured sort and both Boolean
cache builds. The labels and distances remain shared with the preparation
arena. Proof fields erase and do not rebuild the original table. -/
def sparseCachesWithWork (p : BinaryPrepared (Fin m) N₀ k) (hp : p = B.preparedForInput) :
    PreparedBitRun (B.SparsePrepared p hp) :=
  let input := B.cachedSparseTable p hp
  let tests := B.cachedComparisons p.data.table
  ((input.1, tests.1), input.2 + tests.2 + 8 * B.preparedAccess)

theorem sparseCachesWithWork_result (p : BinaryPrepared (Fin m) N₀ k) (hp : p = B.preparedForInput) :
    (B.sparseCachesWithWork p hp).1 = ((B.preparedTableForInput p hp).cacheTests ι₀,
      cacheComparisons (cappedComparisons p.data.table ι₀ source sink) ι₀) := by
  simp only [sparseCachesWithWork, cachedSparseTable_result, cachedComparisons_result]
  rfl

private theorem compare_le_preparedAccess {a b : ℤ}
    (ha : ArithmeticStep.wordSize a ≤ 2 * B.preparedSizeBound ^ 2)
    (hb : ArithmeticStep.wordSize b ≤ 2 * B.preparedSizeBound ^ 2) :
    (ArithmeticStep.compare a b).bitWork ≤ B.preparedAccess := by
  have h := max_le ha hb
  change max (ArithmeticStep.wordSize a) (ArithmeticStep.wordSize b) ≤ 32 * B.preparedSizeBound ^ 2
  omega

private theorem edgeCache_le :
    (B.cachedEdge B.preparedForInput.data).2 ≤ 864 * B.preparedSizeBound ^ 5 := by
  let x := B.preparedSizeBound
  have hx := B.preparationDimensions_le.1
  have hn : N₀ ≤ x := (Nat.le_succ _).trans B.preparationDimensions_le.2.2.2.2.2
  have hk : K₀ ≤ x := (Nat.le_add_right _ _).trans B.preparationDimensions_le.2.2.2.2.1
  have h4 : x ^ 4 ≤ x ^ 5 := Nat.pow_le_pow_right hx (by decide)
  have h3 : x ^ 3 ≤ x ^ 5 := Nat.pow_le_pow_right hx (by decide)
  unfold cachedEdge
  calc
    _ ≤ K₀ * (N₀ * (N₀ * (17 * B.preparedAccess) + 5 * B.preparedAccess) + 5 * B.preparedAccess) := by
      simpa only [show 17 * B.preparedAccess = 12 * B.preparedAccess + 5 * B.preparedAccess by omega]
        using denseBox_work B.preparedAccess (12 * B.preparedAccess) _ (fun _ _ _ => le_rfl)
    _ ≤ x * (x * (x * (17 * (32 * x ^ 2)) + 5 * (32 * x ^ 2)) + 5 * (32 * x ^ 2)) := by
      unfold preparedAccess
      gcongr
    _ = 544 * x ^ 5 + 160 * x ^ 4 + 160 * x ^ 3 := by ring
    _ ≤ _ := by change _ ≤ 864 * x ^ 5; omega

private theorem classCell_le (u v : Fin N₀) :
    (B.classCell B.preparedForInput.data u v).2 ≤ (20 * K₀ + 5) * B.preparedAccess := by
  let p := B.preparedForInput.data
  have hc := preparedAll_work
    (fun i : Fin K₀ => (decide (p.coordinate u i = p.coordinate v i),
      (ArithmeticStep.compare (p.coordinate u i) (p.coordinate v i)).bitWork + 12 * B.preparedAccess))
    B.preparedAccess (List.finRange K₀) (13 * B.preparedAccess) (fun i => by
      have hu := B.preparedPayloadWidth.2.2.1 u i
      have hv := B.preparedPayloadWidth.2.2.1 v i
      have h := B.compare_le_preparedAccess hu hv
      change (ArithmeticStep.compare (p.coordinate u i) (p.coordinate v i)).bitWork ≤ B.preparedAccess at h
      dsimp only
      omega)
  rw [List.length_finRange] at hc
  change _ ≤ K₀ * (13 * B.preparedAccess + 3 * B.preparedAccess) + B.preparedAccess at hc
  unfold classCell
  dsimp only
  apply (Nat.add_le_add_right hc _).trans_eq
  ring

private theorem classCache_le :
    (B.cachedClass B.preparedForInput.data).2 ≤ 1120 * B.preparedSizeBound ^ 5 := by
  let x := B.preparedSizeBound
  have hx := B.preparationDimensions_le.1
  have hn : N₀ ≤ x := (Nat.le_succ _).trans B.preparationDimensions_le.2.2.2.2.2
  have hk : K₀ ≤ x := (Nat.le_add_right _ _).trans B.preparationDimensions_le.2.2.2.2.1
  have h4 : x ^ 4 ≤ x ^ 5 := Nat.pow_le_pow_right hx (by decide)
  have h3 : x ^ 3 ≤ x ^ 5 := Nat.pow_le_pow_right hx (by decide)
  unfold cachedClass
  calc
    _ ≤ N₀ * (N₀ * ((20 * K₀ + 5) * B.preparedAccess + 5 * B.preparedAccess) + 5 * B.preparedAccess) :=
      denseRectangle_work B.preparedAccess _ _ B.classCell_le
    _ ≤ x * (x * ((20 * x + 5) * (32 * x ^ 2) + 5 * (32 * x ^ 2)) + 5 * (32 * x ^ 2)) := by
      unfold preparedAccess
      gcongr
    _ = 640 * x ^ 5 + 320 * x ^ 4 + 160 * x ^ 3 := by ring
    _ ≤ _ := by change _ ≤ 1120 * x ^ 5; omega

private theorem distanceDefault_width (u v : Fin N₀) (d : ℕ)
    (hd : d.size + 1 ≤ 2 * B.preparedSizeBound ^ 2) :
    ((getDistance B.preparedForInput.data.table u v).getD d).size + 1 ≤
      2 * B.preparedSizeBound ^ 2 := by
  cases he : getDistance B.preparedForInput.data.table u v with
  | none => exact hd
  | some a => exact B.preparedPayloadWidth.2.1 u v a he

private theorem capCell_width (j : Fin K₀) (u : Fin N₀) :
    (B.capCell B.preparedForInput.data.table j u).1.size + 1 ≤ 2 * B.preparedSizeBound ^ 2 := by
  let s := ι₀ (source j)
  let t := ι₀ (sink j)
  let d := (getDistance B.preparedForInput.data.table s t).getD 0
  have hx := Nat.one_le_pow 2 B.preparedSizeBound B.preparationDimensions_le.1
  have hD := B.distanceDefault_width s t 0 (by simp; omega)
  have hc := Nat.size_le_size (min_le_right ((getDistance B.preparedForInput.data.table s u).getD d) d)
  change d.size + 1 ≤ 2 * B.preparedSizeBound ^ 2 at hD
  change (min ((getDistance B.preparedForInput.data.table s u).getD d) d).size + 1 ≤ _
  exact (Nat.add_le_add_right hc 1).trans hD

private theorem capCell_le (j : Fin K₀) (u : Fin N₀) :
    (B.capCell B.preparedForInput.data.table j u).2 ≤ 21 * B.preparedAccess := by
  let s := ι₀ (source j)
  let t := ι₀ (sink j)
  let d := (getDistance B.preparedForInput.data.table s t).getD 0
  have hx := Nat.one_le_pow 2 B.preparedSizeBound B.preparationDimensions_le.1
  have hD := B.distanceDefault_width s t 0 (by simp; omega)
  have hA := B.distanceDefault_width s u d hD
  have h := B.compare_le_preparedAccess (a := (getDistance B.preparedForInput.data.table s u).getD d)
    (b := d) (by simpa [ArithmeticStep.wordSize] using hA) (by simpa [ArithmeticStep.wordSize] using hD)
  unfold capCell
  dsimp only
  change (ArithmeticStep.compare ((getDistance B.preparedForInput.data.table s u).getD d) d).bitWork +
    20 * B.preparedAccess ≤ _
  omega

private theorem compareCaps_le (j : Fin K₀) (u v : Fin N₀) :
    (B.compareCaps (B.cachedCaps B.preparedForInput.data.table).1 j u v).2 ≤ 13 * B.preparedAccess := by
  let positions := (B.cachedCaps B.preparedForInput.data.table).1
  have hwidth (a : Fin N₀) :
      ((positions.get j).get a).size + 1 ≤ 2 * B.preparedSizeBound ^ 2 := by
    simpa [positions, cachedCaps] using B.capCell_width j a
  have h := B.compare_le_preparedAccess (a := (positions.get j).get u) (b := (positions.get j).get v)
    (by simpa [ArithmeticStep.wordSize] using hwidth u)
    (by simpa [ArithmeticStep.wordSize] using hwidth v)
  unfold compareCaps
  dsimp only
  exact le_trans (Nat.add_le_add_right h _) (by omega)

private theorem comparisonCache_le :
    (B.cachedComparisons B.preparedForInput.data.table).2 ≤ 1888 * B.preparedSizeBound ^ 5 := by
  let x := B.preparedSizeBound
  have hx := B.preparationDimensions_le.1
  have hn : N₀ ≤ x := (Nat.le_succ _).trans B.preparationDimensions_le.2.2.2.2.2
  have hk : K₀ ≤ x := (Nat.le_add_right _ _).trans B.preparationDimensions_le.2.2.2.2.1
  have h4 : x ^ 4 ≤ x ^ 5 := Nat.pow_le_pow_right hx (by decide)
  have h3 : x ^ 3 ≤ x ^ 5 := Nat.pow_le_pow_right hx (by decide)
  unfold cachedComparisons cachedCapsTests
  dsimp only
  have hP := denseRectangle_work B.preparedAccess (21 * B.preparedAccess)
    (B.capCell B.preparedForInput.data.table) B.capCell_le
  have hC := denseBox_work B.preparedAccess (13 * B.preparedAccess) _ B.compareCaps_le
  calc
    _ ≤ K₀ * (N₀ * (21 * B.preparedAccess + 5 * B.preparedAccess) + 5 * B.preparedAccess) +
        K₀ * (N₀ * (N₀ * (13 * B.preparedAccess + 5 * B.preparedAccess) +
          5 * B.preparedAccess) + 5 * B.preparedAccess) := Nat.add_le_add hP hC
    _ ≤ x * (x * (21 * (32 * x ^ 2) + 5 * (32 * x ^ 2)) + 5 * (32 * x ^ 2)) +
        x * (x * (x * (13 * (32 * x ^ 2) + 5 * (32 * x ^ 2)) +
          5 * (32 * x ^ 2)) + 5 * (32 * x ^ 2)) := by
      unfold preparedAccess
      gcongr
    _ = 576 * x ^ 5 + 992 * x ^ 4 + 320 * x ^ 3 := by ring
    _ ≤ _ := by change _ ≤ 1888 * x ^ 5; omega

theorem sparseCachesWithWork_le :
    (B.sparseCachesWithWork B.preparedForInput rfl).2 ≤ 17000 * B.preparedSizeBound ^ 8 := by
  let x := B.preparedSizeBound
  have hx := B.preparationDimensions_le.1
  have h5 : x ^ 5 ≤ x ^ 8 := Nat.pow_le_pow_right hx (by decide)
  have h2 : x ^ 2 ≤ x ^ 8 := Nat.pow_le_pow_right hx (by decide)
  have ho := B.preparedOrder_polynomial
  have he := B.edgeCache_le
  have hs := B.classCache_le
  have hc := B.comparisonCache_le
  change (B.preparedOrder B.preparedForInput).2 ≤ 12000 * x ^ 8 at ho
  change (B.cachedEdge B.preparedForInput.data).2 ≤ 864 * x ^ 5 at he
  change (B.cachedClass B.preparedForInput.data).2 ≤ 1120 * x ^ 5 at hs
  change (B.cachedComparisons B.preparedForInput.data.table).2 ≤ 1888 * x ^ 5 at hc
  unfold sparseCachesWithWork cachedSparseTable
  change (B.preparedOrder B.preparedForInput).2 + (B.cachedEdge B.preparedForInput.data).2 +
    (B.cachedClass B.preparedForInput.data).2 + 12 * (32 * x ^ 2) +
    (B.cachedComparisons B.preparedForInput.data.table).2 + 8 * (32 * x ^ 2) ≤ 17000 * x ^ 8
  omega

end DSPP.Logarithmic.Preprocess.IndexedBinaryInput
