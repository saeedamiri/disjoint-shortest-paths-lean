import DSPP.Logarithmic.PreparedBitData
import DSPP.Logarithmic.PreparedBitSort

namespace DSPP.Logarithmic.Preprocess

open DirectedInput

namespace IndexedBinaryInput

variable {N m k : Nat} (I : IndexedBinaryInput N m k)

local notation "n₀" => preparedDimension N k
local notation "ι₀" => normalizedIndex N k

def preparedForInput : BinaryPrepared (Fin m) n₀ k :=
  prepareBinary I.weights I.tails.get I.heads.get I.sources.get I.targets.get ι₀ (List.finRange m)

def preparedTableForInput
    (p : BinaryPrepared (Fin m) n₀ k) (h : p = I.preparedForInput) :
    TableInput (binaryModel I.weights I.tails.get I.heads.get I.sources.get I.targets.get
      ι₀ (List.finRange m) List.mem_finRange p h) :=
  binaryTableInput I.weights I.tails.get I.heads.get I.sources.get I.targets.get
    ι₀ (List.finRange m) List.mem_finRange p h

private def orderPair (k : Nat) : Fin (pairCount k) :=
  ⟨0, by have := two_le_pairCount k; omega⟩

/-- Each rank evaluation loads its three distances and computes the same
potential, multiplication and index tie breaker used by the sorter. This
trace can also be used for subsequent rank requests from the table stage. -/
def preparedRank (p : BinaryPrepared (Fin m) n₀ k) (v : Vertex (Fin N) k) :
    PreparedBitRun Nat :=
  let r := sortKeyArithmetic p.data.table (ι₀ (source (orderPair k))) (ι₀ (sink (orderPair k))) (ι₀ v)
  (r.1, preparedArithmeticWork r.2 + 20 * I.preparedAccess)

theorem preparedRank_result (p : BinaryPrepared (Fin m) n₀ k) (h : p = I.preparedForInput)
    (v : Vertex (Fin N) k) :
    (I.preparedRank p v).1 = (I.preparedTableForInput p h).rank v := by
  subst p
  exact binarySortKeyArithmetic_result I.weights I.tails.get I.heads.get I.sources.get I.targets.get
    ι₀ (List.finRange m) List.mem_finRange v

private theorem preparedRankBits :
    I.weights.numeratorBits + I.weights.denominatorBits +
      (n₀ * (2 * (n₀ - 1)) + n₀).size + (n₀).size + 2 ≤ 8 * I.preparedSizeBound ^ 2 := by
  let x := I.preparedSizeBound
  have hx : 1 ≤ x := I.preparationDimensions_le.1
  have hn : n₀ ≤ x := (Nat.le_succ _).trans I.preparationDimensions_le.2.2.2.2.2
  have h2 : x ≤ x ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hmul : n₀ * (2 * (n₀ - 1)) ≤ 2 * x ^ 2 := by
    calc
      _ ≤ x * (2 * x) := by gcongr; omega
      _ = _ := by ring
  have hsize := preparedSize_le (n₀ * (2 * (n₀ - 1)) + n₀)
  have hns := preparedSize_le n₀
  have hb := I.preparedWeightBits_le
  change _ ≤ 8 * x ^ 2
  omega

theorem preparedRank_size (v : Vertex (Fin N) k) :
    ArithmeticStep.wordSize (I.preparedRank I.preparedForInput v).1 ≤
      8 * I.preparedSizeBound ^ 2 := by
  simp only [preparedRank, sortKeyArithmetic_result, ArithmeticStep.wordSize, Int.natAbs_natCast]
  have h := binarySortKey_size I.weights I.tails.get I.heads.get I.sources.get I.targets.get
    ι₀ (List.finRange m) List.mem_finRange v
  have hb := I.preparedRankBits
  change (potential I.preparedForInput.data.table (ι₀ (source (orderPair k)))
    (ι₀ (sink (orderPair k))) (ι₀ v) * n₀ + (ι₀ v).val).size ≤
      I.weights.numeratorBits + I.weights.denominatorBits + (n₀ * (2 * (n₀ - 1)) + n₀).size at h
  omega

theorem preparedRank_polynomial (v : Vertex (Fin N) k) :
    (I.preparedRank I.preparedForInput v).2 ≤ 1000 * I.preparedSizeBound ^ 4 := by
  let x := I.preparedSizeBound
  have hx : 1 ≤ x := I.preparationDimensions_le.1
  have h4 : x ^ 2 ≤ x ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h := binarySortKeyArithmetic_width I.weights I.tails.get I.heads.get I.sources.get I.targets.get
    ι₀ (List.finRange m) List.mem_finRange v
  let row := sortKeyArithmetic I.preparedForInput.data.table
    (ι₀ (source (orderPair k))) (ι₀ (sink (orderPair k))) (ι₀ v)
  have hlen : row.2.length = 5 := rfl
  change (∀ op ∈ row.2, _) at h
  have hw := ArithmeticStep.sum_bitWork_le row.2
    (fun op hop => (h op hop).trans I.preparedRankBits)
  rw [hlen] at hw
  change preparedArithmeticWork row.2 + 20 * (32 * x ^ 2) ≤ 1000 * x ^ 4
  calc
    _ ≤ 5 * (8 * x ^ 2)^2 + 20 * (32 * x ^ 2) := Nat.add_le_add_right hw _
    _ = 320 * x ^ 4 + 640 * x ^ 2 := by ring
    _ ≤ _ := by omega

def preparedRankCompare (p : BinaryPrepared (Fin m) n₀ k) (u v : Vertex (Fin N) k) :
    PreparedBitRun Bool :=
  let a := I.preparedRank p u
  let b := I.preparedRank p v
  (decide (a.1 ≤ b.1),
    a.2 + b.2 + (ArithmeticStep.compare a.1 b.1).bitWork + 4 * I.preparedAccess)

theorem preparedRankCompare_polynomial (u v : Vertex (Fin N) k) :
    (I.preparedRankCompare I.preparedForInput u v).2 ≤ 2200 * I.preparedSizeBound ^ 4 := by
  let x := I.preparedSizeBound
  have hx : 1 ≤ x := I.preparationDimensions_le.1
  have h4 : x ^ 2 ≤ x ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hc : (ArithmeticStep.compare (I.preparedRank I.preparedForInput u).1
      (I.preparedRank I.preparedForInput v).1).bitWork ≤ 8 * x ^ 2 :=
    max_le (I.preparedRank_size u) (I.preparedRank_size v)
  have hu : (I.preparedRank I.preparedForInput u).2 ≤ 1000 * x ^ 4 :=
    I.preparedRank_polynomial u
  have hv : (I.preparedRank I.preparedForInput v).2 ≤ 1000 * x ^ 4 :=
    I.preparedRank_polynomial v
  change (I.preparedRank I.preparedForInput u).2 + (I.preparedRank I.preparedForInput v).2 +
    _ + 4 * (32 * x ^ 2) ≤ 2200 * x ^ 4
  omega

/-- Form the dense normalized vertex list, then sort it by actual comparisons.
Conversion back from an index branches on its two tags and subtracts the
appropriate offset. -/
def preparedOrder (p : BinaryPrepared (Fin m) n₀ k) :
    PreparedBitRun (List (Vertex (Fin N) k)) :=
  let vs := verticesAt ι₀
  let r := preparedMergeSort (I.preparedRankCompare p) I.preparedAccess vs
  (r.1, r.2 + (14 * n₀ + 4) * I.preparedAccess)

theorem preparedOrder_result (p : BinaryPrepared (Fin m) n₀ k) (h : p = I.preparedForInput) :
    (I.preparedOrder p).1 = (I.preparedTableForInput p h).vertices := by
  simp only [preparedOrder, preparedMergeSort_result, preparedRankCompare, preparedRank_result I p h]
  rfl

theorem preparedOrder_polynomial :
    (I.preparedOrder I.preparedForInput).2 ≤ 12000 * I.preparedSizeBound ^ 8 := by
  let x := I.preparedSizeBound
  have hx : 1 ≤ x := I.preparationDimensions_le.1
  have hn : n₀ ≤ x := (Nat.le_succ _).trans I.preparationDimensions_le.2.2.2.2.2
  have hlen : (verticesAt ι₀).length = n₀ := by simp [verticesAt]
  have hr := preparedMergeSort_work (I.preparedRankCompare I.preparedForInput)
    I.preparedAccess (2200 * x ^ 4) I.preparedRankCompare_polynomial (verticesAt ι₀)
  rw [hlen] at hr
  have h2 : x ^ 2 ≤ x ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
  have h3 : x ^ 3 ≤ x ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
  have h4 : x ^ 4 ≤ x ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
  have h6 : x ^ 6 ≤ x ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
  change _ + (14 * n₀ + 4) * I.preparedAccess ≤ 12000 * x ^ 8
  calc
    _ ≤ (2 * n₀ ^ 2 + 1) * (2200 * x ^ 4 + 40 * I.preparedAccess) +
        (14 * n₀ + 4) * I.preparedAccess := Nat.add_le_add_right hr _
    _ ≤ (2 * x ^ 2 + 1) * (2200 * x ^ 4 + 40 * (32 * x ^ 2)) +
        (14 * x + 4) * (32 * x ^ 2) := by unfold preparedAccess; gcongr
    _ = 4400 * x ^ 6 + 4760 * x ^ 4 + 448 * x ^ 3 + 1408 * x ^ 2 := by ring
    _ ≤ _ := by omega

end IndexedBinaryInput
end DSPP.Logarithmic.Preprocess
