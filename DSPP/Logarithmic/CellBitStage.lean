import DSPP.Logarithmic.CellBitGeneration
import DSPP.Logarithmic.CellBitQueries
import DSPP.Logarithmic.CellBitTable

namespace DSPP.Logarithmic.Preprocess

open DirectedInput

namespace IndexedBinaryInput

variable {N m p : Nat} (I : IndexedBinaryInput N m p)

/-- Width of one address in the padded table memory, chosen using only
the indexed input dimensions and weight encoding length. -/
def cellAddressBits : Nat := 2000 * I.dimensionBound ^ 5

/-- An operation on one field pays for the address, the payload and its
tag. Indices, links, signed coordinates and arc labels fit this width. -/
def cellWordWork : Nat := cellFieldWork I.cellAddressBits I.cellAddressBits

private theorem cellAddress_size_mul (a b : Nat) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self a) (Nat.lt_size_self b).le (by positivity)

private theorem cellAddress_size_pow (a e : Nat) : (a ^ e).size ≤ e * a.size + 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.succ_mul]
    have h := (cellAddress_size_mul (a ^ e) a).trans (Nat.add_le_add_right ih _)
    omega

private theorem cellAddress_size_le (u : Nat) : u.size ≤ u := by
  apply Nat.size_le.mpr
  induction u with
  | zero => decide
  | succ u ih =>
    rw [pow_succ]
    omega

/-- Allow padding of the record store by a fixed polynomial in the
dimensions while preserving a polynomial address width. -/
theorem cellAddress_fits {a : Nat}
    (h : a ≤ (I.slots + 1) * (10 ^ 14 * I.dimensionBound ^ 15)) :
    a.size ≤ I.cellAddressBits := by
  let x := I.dimensionBound
  have hx : 1 ≤ x := I.dimensions_le.1
  have hx5 : x ≤ x ^ 5 := by
    simpa using Nat.pow_le_pow_right hx (show 1 ≤ 5 by decide)
  have hp5 := Nat.one_le_pow 5 x hx
  have hslots := I.slotCounterBits_le
  have hp := cellAddress_size_pow x 15
  have hxsize := cellAddress_size_le x
  have hc : (10 ^ 14 : Nat).size = 47 := by decide
  have hb := cellAddress_size_mul (10 ^ 14) (x ^ 15)
  have ht := cellAddress_size_mul (I.slots + 1) (10 ^ 14 * x ^ 15)
  change _ ≤ 1000 * x ^ 5 at hslots
  change _ ≤ 2000 * x ^ 5
  change a ≤ (I.slots + 1) * (10 ^ 14 * x ^ 15) at h
  have ha := Nat.size_le_size h
  omega

private abbrev normalizedVertices (N p : Nat) : Nat := N + (pairCount p + pairCount p)

/-- Run the cell generator, table and recovery on the supplied prepared state
and vertex order. -/
def preparedCellStageWithInput
    (prepared : BinaryPrepared (Fin m) (normalizedVertices N p) p)
    (h : prepared = prepareBinary I.weights I.tails.get I.heads.get I.sources.get I.targets.get
      (normalizedIndex N p) (List.finRange m))
    (input : TableInput (binaryModel I.weights I.tails.get I.heads.get I.sources.get I.targets.get
      (normalizedIndex N p) (List.finRange m) List.mem_finRange prepared h)) :
    Option (Vector (List (Fin m × Fin N)) p) × Nat :=
  let index := normalizedIndex N p
  let field := I.cellWordWork
  let query := cellQueryWithWork prepared.data index field
  let cells := cellsWithWork query field input.vertices
  let table := tableWithBitWork input (solverWidth (pairCount p)) field cells.1 source sink
  match table.1 with
  | none => (none, cells.2 + table.2 + field)
  | some Q =>
    let recovered := recoverWithWork field index prepared.labels Q
    (some recovered.1, cells.2 + table.2 + field + recovered.2)

def preparedCellStage
    (prepared : BinaryPrepared (Fin m) (normalizedVertices N p) p)
    (h : prepared = prepareBinary I.weights I.tails.get I.heads.get I.sources.get I.targets.get
      (normalizedIndex N p) (List.finRange m)) :
    Option (Vector (List (Fin m × Fin N)) p) × Nat :=
  I.preparedCellStageWithInput prepared h
    (binaryTableInput I.weights I.tails.get I.heads.get I.sources.get I.targets.get
      (normalizedIndex N p) (List.finRange m) List.mem_finRange prepared h)

/-- The cell and recovery contribution of the indexed replay. The
prepared data and the supplied vertex order are the incoming state of
this stage. The input and result projection use the indexed solver's
dispatch, including empty and rejected cases. -/
def cellStage : Option (Vector (List (Fin m × Fin N)) p) × Nat :=
  if hz : p = 0 then (some (Vector.ofFn fun i => Fin.elim0 (Fin.cast hz i)), I.cellWordWork)
  else if conflictingTerminals I.sources.get I.targets.get then (none, 0)
  else
    let prepared := prepareBinary I.weights I.tails.get I.heads.get I.sources.get I.targets.get
      (normalizedIndex N p) (List.finRange m)
    if prepared.data.reachable then I.preparedCellStage prepared rfl else (none, 0)

theorem preparedCellStage_result
    (b : BinaryPrepared (Fin m) (normalizedVertices N p) p)
    (hb : b = prepareBinary I.weights I.tails.get I.heads.get I.sources.get I.targets.get
      (normalizedIndex N p) (List.finRange m)) :
    let index := normalizedIndex N p
    let input := binaryTableInput I.weights I.tails.get I.heads.get I.sources.get I.targets.get
      index (List.finRange m) List.mem_finRange b hb
    (I.preparedCellStage b hb).1 =
      ((solveNormalizedAt input (preparedCellTests b.data index) source sink).map
        (ArcScan.recoverWithTable index b.labels)).map Vector.ofFn := by
  intro index input
  have hcells := cellsWithWork_result (cellQueryWithWork b.data index I.cellWordWork)
    I.cellWordWork input.vertices input.vertices_complete (preparedCellTests b.data index)
    (cellQueryWithWork_result b.data index I.cellWordWork)
  unfold preparedCellStage preparedCellStageWithInput
  dsimp only
  rw [hcells, tableWithBitWork_result]
  unfold solveNormalizedAt
  let root := solveTableAt input (solverWidth (pairCount p))
    (cellsFor (preparedCellTests b.data index) input.vertices) source sink
  change (match root with
    | none => (none, (_ : Nat))
    | some Q => (some (recoverWithWork I.cellWordWork index b.labels Q).1, (_ : Nat))).1 =
      (root.map (ArcScan.recoverWithTable index b.labels)).map Vector.ofFn
  cases root <;> simp [recoverWithWork_result]

theorem cellStage_result : I.cellStage.1 = I.solve := by
  by_cases hz : p = 0
  · simp [cellStage, solve, solveRational, hz]
  · by_cases hc : conflictingTerminals I.sources.get I.targets.get = true
    · simp [cellStage, solve, solveRational, hz, hc]
    · by_cases hr : (prepareBinary I.weights I.tails.get I.heads.get I.sources.get I.targets.get
          (normalizedIndex N p) (List.finRange m)).data.reachable = true
      · simp [cellStage, solve, solveRational, hz, hc, hr, preparedCellStage_result]
      · simp [cellStage, solve, solveRational, hz, hc, hr]

private theorem cellWordWork_le :
    I.cellWordWork ≤ 4001 * I.dimensionBound ^ 5 := by
  have hx := Nat.one_le_pow 5 I.dimensionBound I.dimensions_le.1
  unfold cellWordWork cellFieldWork cellAddressBits
  omega

private theorem generationFactor_le {n k x field q : Nat} (hx : 1 ≤ x)
    (hn : n + 1 ≤ x) (hk : k + 1 ≤ x)
    (hf : field ≤ 4001 * x ^ 5) (hq : q ≤ 60020 * x ^ 5) :
    let D := 20 * (k + 1) * (n + k + 2) * (24 * (k + 1) ^ 2 * field)
    let M := (6 * k + 1) * (q + 20 * (field + 1)) + (n + 3) * field
    let C := (1 + 2 * n * (n + 1)) * field + 1
    D + M + C ≤ 10 ^ 8 * x ^ 9 := by
  have hx5 := Nat.one_le_pow 5 x hx
  have hx9 := Nat.one_le_pow 9 x hx
  have h2 : x ^ 2 ≤ x ^ 9 := Nat.pow_le_pow_right hx (by decide)
  have h6 : x ^ 6 ≤ x ^ 9 := Nat.pow_le_pow_right hx (by decide)
  have h7 : x ^ 7 ≤ x ^ 9 := Nat.pow_le_pow_right hx (by decide)
  have hxx : 1 ≤ x ^ 2 := Nat.one_le_pow 2 x hx
  dsimp only
  calc
    _ ≤ 20 * x * (2 * x) * (24 * x ^ 2 * (4001 * x ^ 5)) +
        ((7 * x) * (60020 * x ^ 5 + 20 * (4002 * x ^ 5)) + (4 * x) * (4001 * x ^ 5)) +
        (3 * x ^ 2 * (4001 * x ^ 5) + 1) := by
      gcongr <;> try omega
      calc
        _ ≤ 1 + 2 * x * x := by
          gcongr
          omega
        _ = 1 + 2 * x ^ 2 := by ring
        _ ≤ _ := by omega
    _ = 3840960 * x ^ 9 + 996424 * x ^ 6 + 12003 * x ^ 7 + 1 := by ring
    _ ≤ _ := by omega

private theorem tableFactor_le {n k w x field : Nat} (hx : 1 ≤ x)
    (hn : n + 1 ≤ x) (hk : k + 1 ≤ x) (hw : w + 1 ≤ x)
    (hf : field ≤ 4001 * x ^ 5) :
    cellTableBlockFields n k w * field ≤ 10 ^ 10 * x ^ 9 := by
  have hxx : 1 ≤ x ^ 2 := Nat.one_le_pow 2 x hx
  have h1 : x ≤ x ^ 2 := by
    simpa using Nat.pow_le_pow_right hx (show 1 ≤ 2 by decide)
  have hchain : w * (2 * w + 1) ≤ 3 * x ^ 2 := by
    calc
      _ ≤ x * (3 * x) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  unfold cellTableBlockFields cellMaskFields cellDemandFields cellPathsFields
  dsimp only
  calc
    _ ≤ 100 * (25 * x ^ 2) ^ 2 * (4001 * x ^ 5) := by
      gcongr
      omega
    _ = 250062500 * x ^ 9 := by ring
    _ ≤ _ := by omega

private theorem recoveryFactor_le {n p x field : Nat} (hx : 1 ≤ x)
    (hn : n + 1 ≤ x) (hp : p + 1 ≤ x) (hf : field ≤ 4001 * x ^ 5) :
    p * (4 * field) + n * (2 * ((n * n).size + 1) ^ 2 + 6 * field) ≤
      50000 * x ^ 6 := by
  have hns : (n * n).size ≤ x ^ 2 := (cellAddress_size_le _).trans (by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega))
  have hxx : 1 ≤ x ^ 2 := Nat.one_le_pow 2 x hx
  have hpow : x ^ 4 ≤ x ^ 5 := Nat.pow_le_pow_right hx (by decide)
  calc
    _ ≤ x * (4 * (4001 * x ^ 5)) + x * (2 * (2 * x ^ 2) ^ 2 + 6 * (4001 * x ^ 5)) := by
      gcongr <;> omega
    _ = 40010 * x ^ 6 + 8 * x ^ 5 := by ring
    _ ≤ _ := by
      have h := Nat.pow_le_pow_right hx (show 5 ≤ 6 by decide)
      omega

private theorem rootFactor_le {n k x field : Nat} (hx : 1 ≤ x)
    (hn : n + 1 ≤ x) (hk : k + 1 ≤ x) (hf : field ≤ 4001 * x ^ 5) :
    (cellMaskFields n + cellDemandFields k + k * (k + 1)) * field ≤ 50000 * x ^ 7 := by
  have hxx : 1 ≤ x ^ 2 := Nat.one_le_pow 2 x hx
  have h1 : x ≤ x ^ 2 := by
    simpa using Nat.pow_le_pow_right hx (show 1 ≤ 2 by decide)
  have hk2 : k * (k + 1) ≤ x ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) hk
  unfold cellMaskFields cellDemandFields
  calc
    _ ≤ (12 * x ^ 2) * (4001 * x ^ 5) := by
      gcongr
      omega
    _ = 48012 * x ^ 7 := by ring
    _ ≤ _ := by omega

set_option maxHeartbeats 600000 in
theorem preparedCellStage_work
    (b : BinaryPrepared (Fin m) (normalizedVertices N p) p)
    (hb : b = prepareBinary I.weights I.tails.get I.heads.get I.sources.get I.targets.get
      (normalizedIndex N p) (List.finRange m))
    (hslots : let index := normalizedIndex N p
      let input := binaryTableInput I.weights I.tails.get I.heads.get I.sources.get I.targets.get
        index (List.finRange m) List.mem_finRange b hb
      normalizedSlots input (preparedCellTests b.data index) + 1 ≤ I.slots) :
    (I.preparedCellStage b hb).2 ≤ I.slots * (10 ^ 14 * I.dimensionBound ^ 15) := by
  let x := I.dimensionBound
  let n := normalizedVertices N p
  let k := pairCount p
  let W := solverWidth k
  let index := normalizedIndex N p
  let input := binaryTableInput I.weights I.tails.get I.heads.get I.sources.get I.targets.get
    index (List.finRange m) List.mem_finRange b hb
  let tests := preparedCellTests b.data index
  let field := I.cellWordWork
  let q := cellQueryWithWork b.data index field
  let bits := coordinateBits I.weights n p
  let query := 15 * field + 5 * (bits + 2)
  let cells := cellsWithWork q field input.vertices
  let table := tableWithBitWork input W field cells.1 source sink
  let gen := cellGenerationSlots tests input.vertices
  let ts := tableSlots input W cells.1
  let _ : NeZero k := ⟨by have := two_le_pairCount p; unfold k; omega⟩
  obtain ⟨hx, _, _, hp, hk, hn, hw, _⟩ := I.dimensions_le
  change 1 ≤ x at hx
  change p + 2 ≤ x at hp
  change k + 2 ≤ x at hk
  change n + 1 ≤ x at hn
  change W + 1 ≤ x at hw
  have hcard : Fintype.card (Vertex (Fin N) p) = n :=
    (Fintype.card_congr index).trans (Fintype.card_fin _)
  have hlen : input.vertices.length = n := input.length_vertices.trans hcard
  have hpos : 1 ≤ input.vertices.length := by
    rw [hlen]
    have := two_le_pairCount p
    unfold n normalizedVertices
    omega
  have hf : field ≤ 4001 * x ^ 5 := I.cellWordWork_le
  have hbc : bits + 2 ≤ x :=
    I.centeredPrecision_le.trans (Nat.mul_le_mul_right _ (by decide : 45 ≤ 200000))
  have hcoord (v : Fin n) (j : Fin k) : (b.data.coordinate v j).natAbs.size ≤ bits := by
    have h := rational_coordinate_size I.weights I.tails.get I.heads.get I.sources.get
      I.targets.get index (List.finRange m) List.mem_finRange (index.symm v) j
    rwa [Equiv.apply_symm_apply, ← hb] at h
  have hq : query ≤ 60020 * x ^ 5 := by
    have hx5 : x ≤ x ^ 5 := by simpa using Nat.pow_le_pow_right hx (show 1 ≤ 5 by decide)
    dsimp only [query]
    omega
  have hqResult : ∀ a, (q a).1 = a.answer tests :=
    cellQueryWithWork_result b.data index field
  have hcells : cells.1 = cellsFor tests input.vertices :=
    cellsWithWork_result q field _ input.vertices_complete tests hqResult
  have hgen : cells.2 ≤ gen * (10 ^ 8 * x ^ 9) := by
    have hrun := cellsWithWork_work q field _ input.length_vertices hpos
      input.vertices_complete tests hqResult (cellQueryWithWork_work b.data index field bits hcoord)
    rw [hcard] at hrun
    exact hrun.trans (Nat.mul_le_mul_left _
      (generationFactor_le hx hn (by omega) hf hq))
  have hrow : rowProbeFactor n (max W k) ≤ 31 * x ^ 4 :=
    I.indexedRowProbeFactor_le
  have htable : table.2 ≤ ts * (32 * 10 ^ 10 * x ^ 13) + 50000 * x ^ 7 := by
    have hrun := tableWithBitWork_work input W field cells.1 source sink
    rw [hcard] at hrun
    have hrow' : rowProbeFactor n (max W k) + 1 ≤ 32 * x ^ 4 := by
      have := Nat.one_le_pow 4 x hx
      omega
    have hfactor : (rowProbeFactor n (max W k) + 1) *
        (cellTableBlockFields n k W * field) ≤ 32 * 10 ^ 10 * x ^ 13 := by
      calc
        _ ≤ (32 * x ^ 4) * (10 ^ 10 * x ^ 9) :=
          Nat.mul_le_mul hrow' (tableFactor_le (k := k) hx hn (by omega) hw hf)
        _ = _ := by ring
    have hroot : (cellMaskFields n + cellDemandFields k + k * (k + 1)) * field ≤
        50000 * x ^ 7 := rootFactor_le (k := k) hx hn (by omega) hf
    exact hrun.trans (Nat.add_le_add (Nat.mul_le_mul_left ts hfactor) hroot)
  have hrecovery (Q : Fin k → List (Vertex (Fin N) p)) (hQ : table.1 = some Q) :
      (recoverWithWork field index b.labels Q).2 ≤ 50000 * x ^ 6 := by
    have hQ' : (tableRecordTraceAt input W cells.1 source sink).1 = some Q :=
      (tableRecordTraceAt_result input W cells.1 source sink).trans
        ((tableWithBitWork_result input W field cells.1 source sink).symm.trans hQ)
    have hv := tableRecordTraceAt_path_volume input W cells.1 hQ'
    apply (recoverWithWork_work field index b.labels Q (hv.trans_eq hcard)).trans
    exact recoveryFactor_le (p := p) hx hn (by omega) hf
  have hbudget : gen + ts + 1 ≤ I.slots := by
    have h : gen + ts = normalizedSlots input tests := by
      unfold gen ts normalizedSlots
      rw [hcells]
    rw [h]
    exact hslots
  let F := 10 ^ 14 * x ^ 15
  have h5 : x ^ 5 ≤ x ^ 15 := Nat.pow_le_pow_right hx (by decide)
  have h6 : x ^ 6 ≤ x ^ 15 := Nat.pow_le_pow_right hx (by decide)
  have h7 : x ^ 7 ≤ x ^ 15 := Nat.pow_le_pow_right hx (by decide)
  have h9 : x ^ 9 ≤ x ^ 15 := Nat.pow_le_pow_right hx (by decide)
  have h13 : x ^ 13 ≤ x ^ 15 := Nat.pow_le_pow_right hx (by decide)
  have hg : cells.2 ≤ gen * F := hgen.trans (Nat.mul_le_mul_left _ (by dsimp [F]; omega))
  have ht : table.2 ≤ ts * F + 50000 * x ^ 7 := htable.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by dsimp [F]; omega)) _)
  have he : 50000 * x ^ 7 + field + 50000 * x ^ 6 ≤ F := by dsimp [F]; omega
  have hs : (gen + ts + 1) * F ≤ I.slots * F := Nat.mul_le_mul_right F hbudget
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at hs
  change (match table.1 with
    | none => (none, cells.2 + table.2 + field)
    | some Q => (some (recoverWithWork field index b.labels Q).1,
        cells.2 + table.2 + field + (recoverWithWork field index b.labels Q).2)).2 ≤ I.slots * F
  split
  · dsimp only
    omega
  · rename_i Q hQ
    have hr := hrecovery Q hQ
    dsimp only
    omega

theorem cellStage_polynomial :
    I.cellStage.2 ≤ I.slots * (10 ^ 14 * I.dimensionBound ^ 15) := by
  by_cases hz : p = 0
  · have hslots : 1 ≤ I.slots := by simp [slots, rationalSlots, hz]
    simp only [cellStage, dite_eq_left hz]
    apply I.cellWordWork_le.trans
    have hx := I.dimensions_le.1
    have hpow : I.dimensionBound ^ 5 ≤ I.dimensionBound ^ 15 :=
      Nat.pow_le_pow_right hx (by decide)
    calc
      _ ≤ 10 ^ 14 * I.dimensionBound ^ 15 := by omega
      _ ≤ _ := Nat.le_mul_of_pos_left _ hslots
  · by_cases hc : conflictingTerminals I.sources.get I.targets.get = true
    · simp [cellStage, hz, hc]
    · let b := prepareBinary I.weights I.tails.get I.heads.get I.sources.get I.targets.get
        (normalizedIndex N p) (List.finRange m)
      by_cases hr : b.data.reachable = true
      · have hb : conflictingTerminals I.sources.get I.targets.get = false :=
          by cases h : conflictingTerminals I.sources.get I.targets.get <;> simp_all
        simp only [cellStage, dite_eq_right hz, hb, Bool.false_eq_true, ite_false]
        change (if b.data.reachable then I.preparedCellStage b rfl else (none, 0)).2 ≤ _
        rw [ite_eq_left hr]
        apply I.preparedCellStage_work
        dsimp only
        have hr' : (prepareBinary I.weights I.tails.get I.heads.get I.sources.get I.targets.get
              (normalizedIndex N p) (List.finRange m)).data.reachable = true := hr
        simp only [slots, rationalSlots, hz, ite_false, hb, Bool.false_eq_true, hr', ite_true]
        dsimp only [b]
        omega
      · have hr' : (prepareBinary I.weights I.tails.get I.heads.get I.sources.get I.targets.get
              (normalizedIndex N p) (List.finRange m)).data.reachable ≠ true := hr
        simp [cellStage, hz, hc, hr']

/-- Every field allocation within the stage fits the fixed address width.
The model allocates at most one field per charged bit. -/
theorem cellStage_addresses {a : Nat} (h : a ≤ I.cellStage.2) : a.size ≤ I.cellAddressBits := by
  apply I.cellAddress_fits
  exact h.trans (I.cellStage_polynomial.trans
    (Nat.mul_le_mul_right _ (Nat.le_succ I.slots)))

theorem cellStage_coordinate_width :
    coordinateBits I.weights (normalizedVertices N p) p + 2 ≤ I.cellAddressBits := by
  have hx := I.dimensions_le.1
  have hp : I.dimensionBound ≤ I.dimensionBound ^ 5 := by
    simpa using Nat.pow_le_pow_right hx (show 1 ≤ 5 by decide)
  have h := I.centeredPrecision_le.trans (Nat.mul_le_mul_right _ (by decide : 45 ≤ 200000))
  change coordinateBits I.weights (normalizedVertices N p) p + 2 ≤ I.dimensionBound at h
  unfold cellAddressBits
  omega

end IndexedBinaryInput

end DSPP.Logarithmic.Preprocess
