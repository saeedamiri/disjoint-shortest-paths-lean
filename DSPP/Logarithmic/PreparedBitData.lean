import DSPP.Logarithmic.PreparedBitTables

namespace DSPP.Logarithmic.Preprocess

open DirectedInput

namespace IndexedBinaryInput

variable {N m k : Nat} (I : IndexedBinaryInput N m k)

local notation "n₀" => preparedDimension N k
local notation "q₀" => pairCount k
local notation "ι₀" => normalizedIndex N k

/-- This is the exact prepared object used on the nonempty, nonconflicting
path through `solve`. Its weight field is a closure over the scan output.
The replay uses measured invocations of that closure inside both table loops. -/
def preparedBitDataAt (arcs : List (Fin m)) : PreparedBitRun (BinaryPrepared (Fin m) n₀ k) :=
  let denominator := I.preparedDenominator
  let labels := I.preparedScanAt denominator.1 arcs
  let read := weightTrace I.weights denominator.1 labels.1 I.preparedAccess
  let s := ι₀ ∘ (source (V := Fin N) (k := k))
  let t := ι₀ ∘ (sink (V := Fin N) (k := k))
  let table := preparedDistances read I.preparedAccess
  let dag := preparedDag read I.preparedAccess table.1 s t
  let position := preparedPositions I.preparedAccess table.1 s t
  let reachable := preparedReachability I.preparedAccess table.1 s t
  (⟨labels.1, fun u v => (read u v).1, ⟨table.1, dag.1, position.1, reachable.1⟩⟩,
    denominator.2 + labels.2 + table.2 + dag.2 + position.2 + reachable.2 + 16 * I.preparedAccess)

def preparedBitData : PreparedBitRun (BinaryPrepared (Fin m) n₀ k) :=
  I.preparedBitDataAt (List.finRange m)

theorem preparedBitData_at_finRange :
    I.preparedBitDataAt (List.finRange m) = I.preparedBitData := rfl

private theorem preparedScan_at_finRange (denom : Nat) :
    I.preparedScanAt denom (List.finRange m) = I.preparedScan denom := rfl

theorem preparedBitData_result :
    I.preparedBitData.1 =
      prepareBinary I.weights I.tails.get I.heads.get I.sources.get I.targets.get ι₀
        (List.finRange m) := by
  simp only [preparedBitData, preparedBitDataAt, preparedScan_at_finRange, preparedDenominator_result, preparedScan_result, weightTrace_result,
    preparedDistances_result, preparedDag_result, preparedPositions_result, preparedReachability_result]
  rfl

private abbrev actualPrepared : BinaryPrepared (Fin m) n₀ k :=
  prepareBinary I.weights I.tails.get I.heads.get I.sources.get I.targets.get ι₀ (List.finRange m)

/-- The normalized structures need indices below the dense array volume.
A signed field for its address fits in the same padding as a signed distance
or centered coordinate. Every optional value adds a tag. -/
theorem preparedPayloadWidth :
    let x := I.preparedSizeBound
    (n₀ * n₀).size + 1 ≤ 2 * x ^ 2 ∧
    (∀ a b d, getDistance (actualPrepared I).data.table a b = some d →
      d.size + 1 ≤ 2 * x ^ 2) ∧
    (∀ a i, ((actualPrepared I).data.coordinate a i).natAbs.size + 1 ≤ 2 * x ^ 2) ∧
    (∀ e : Arc (Fin m) k, (augmentedNatWeight I.weights I.weights.denominatorProduct e).size + 1 ≤ 2 * x ^ 2) := by
  let x := I.preparedSizeBound
  obtain ⟨hx, hN, hm, hk, hq, hn, _⟩ := I.preparationDimensions_le
  have hn' : n₀ ≤ x := by change n₀ + 1 ≤ x at hn; omega
  have hxs : x ≤ x ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hc : coordinateBits I.weights n₀ k + 2 ≤ x := by
    have h := I.centeredPrecision_le
    change coordinateBits I.weights n₀ k + 2 ≤ 45 * I.explicitInputBits ^ 2 at h
    exact h.trans (by unfold x preparedSizeBound; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsize := (preparedSize_le (n₀ * n₀)).trans (Nat.mul_le_mul hn' hn')
    have hsize' : (n₀ * n₀).size ≤ x ^ 2 := hsize.trans (by rw [pow_two])
    change (n₀ * n₀).size + 1 ≤ 2 * x ^ 2
    omega
  · intro a b d hd
    have h : d.size ≤ I.weights.numeratorBits + I.weights.denominatorBits + (n₀ - 1).size :=
      binaryDistance_size I.weights I.tails.get I.heads.get I.sources.get I.targets.get
        ι₀ (List.finRange m) List.mem_finRange a b hd
    change d.size + 1 ≤ 2 * x ^ 2
    have hs := (preparedSize_le (n₀ - 1)).trans (Nat.sub_le n₀ 1)
    have hw := I.preparedWeightBits_le
    omega
  · intro a i
    have h := rational_coordinate_size I.weights I.tails.get I.heads.get I.sources.get I.targets.get
      ι₀ (List.finRange m) List.mem_finRange ((ι₀).symm a) i
    rw [Equiv.apply_symm_apply] at h
    change ((actualPrepared I).data.coordinate a i).natAbs.size ≤ coordinateBits I.weights n₀ k at h
    change ((actualPrepared I).data.coordinate a i).natAbs.size + 1 ≤ 2 * x ^ 2
    omega
  · intro e
    have h := I.preparedScaleSize e
    have hw := I.preparedWeightBits_le
    change (augmentedNatWeight I.weights I.weights.denominatorProduct e).size + 1 ≤ 2 * x ^ 2
    omega

private theorem scaleWidth_le :
    I.weights.numeratorBits + I.weights.denominatorBits + 2 ≤ 2 * I.preparedSizeBound := by
  have h := I.preparedWeightBits_le
  have hx := I.preparationDimensions_le.1
  omega

private theorem preparedScanStep_polynomial (a : preparedLabelTable N m k) (e : Arc (Fin m) k) :
    (I.preparedScanStep I.weights.denominatorProduct a e).2 ≤ 1100 * I.preparedSizeBound ^ 4 := by
  let x := I.preparedSizeBound
  have hx : 1 ≤ x := I.preparationDimensions_le.1
  have h2 : x ≤ x ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h4 : x ^ 2 ≤ x ^ 4 := by
    rw [show (4 : Nat) = 2 + 2 by decide, pow_add]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have ha := I.preparedPayloadWidth.1
  have hb := I.scaleWidth_le
  calc
    _ ≤ 4 * (2 * x ^ 2) ^ 2 + 4 * (2 * x) ^ 2 + 2 * x + 33 * (32 * x ^ 2) := by
      apply (I.preparedScanStep_work a e).trans
      unfold preparedAccess
      gcongr
    _ = 16 * x ^ 4 + 1072 * x ^ 2 + 2 * x := by ring
    _ ≤ _ := by change _ ≤ 1100 * x ^ 4; omega

private theorem preparedScan_polynomial :
    (I.preparedScan I.weights.denominatorProduct).2 ≤ 6000 * I.preparedSizeBound ^ 5 := by
  let x := I.preparedSizeBound
  obtain ⟨hx, _, hm, hk, _, hn, _⟩ := I.preparationDimensions_le
  have hn' : n₀ ≤ x := by change n₀ + 1 ≤ x at hn; omega
  have hl : (augmentedArcList (k := k) (List.finRange m)).length ≤ 3 * x := by
    rw [length_augmentedArcList, List.length_finRange]
    change m ≤ x at hm
    change k + 2 ≤ x at hk
    omega
  have h2 : x ≤ x ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h4 : x ^ 2 ≤ x ^ 4 := by
    rw [show (4 : Nat) = 2 + 2 by decide, pow_add]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have h5 : x ^ 4 ≤ x ^ 5 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hline : 8 * (3 * x) + x * x + 12 ≤ 37 * x ^ 2 := by
    rw [← pow_two]
    omega
  calc
    _ ≤ (3 * x) * (1100 * x ^ 4) + (8 * (3 * x) + x * x + 12) * (32 * x ^ 2) := by
      unfold preparedScan preparedScanAt preparedAccess
      dsimp only
      gcongr
      exact (preparedRunFold_work _ _ _ _ I.preparedScanStep_polynomial).trans
        (Nat.mul_le_mul_right _ hl)
    _ ≤ (3 * x) * (1100 * x ^ 4) + (37 * x ^ 2) * (32 * x ^ 2) := by gcongr
    _ = 3300 * x ^ 5 + 1184 * x ^ 4 := by ring
    _ ≤ _ := by change _ ≤ 6000 * x ^ 5; omega

private theorem preparedDenominator_polynomial :
    I.preparedDenominator.2 ≤ 200 * I.preparedSizeBound ^ 3 := by
  let x := I.preparedSizeBound
  have hx : 1 ≤ x := I.preparationDimensions_le.1
  have hm : m ≤ x := I.preparationDimensions_le.2.2.1
  have hs : I.weights.denominatorBits + 2 ≤ 2 * x := le_trans (by omega) I.scaleWidth_le
  have h := denominatorArithmetic_bitWork I.weights
  unfold preparedDenominator preparedArithmeticWork preparedAccess
  dsimp only
  calc
    _ ≤ x * (2 * x)^2 + (4 * x + 2) * (32 * x^2) := by
      gcongr
      exact h.trans (by gcongr)
    _ ≤ x * (2 * x)^2 + (6 * x) * (32 * x ^ 2) := by gcongr; omega
    _ ≤ _ := by change _ ≤ 200 * x ^ 3; ring_nf; omega

private theorem preparedQuery_polynomial (a : preparedLabelTable N m k) (u v : Fin n₀) :
    (weightTrace I.weights I.weights.denominatorProduct a I.preparedAccess u v).2 ≤
      210 * I.preparedSizeBound ^ 4 := by
  let x := I.preparedSizeBound
  have hx : 1 ≤ x := I.preparationDimensions_le.1
  have hn : (n₀).size + 1 ≤ x := (Nat.add_le_add_right (preparedSize_le _) _).trans I.preparationDimensions_le.2.2.2.2.2
  have h2 : x ≤ x ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h4 : x ^ 2 ≤ x ^ 4 := by
    rw [show (4 : Nat) = 2 + 2 by decide, pow_add]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have ha := I.preparedPayloadWidth.1
  have hb := I.scaleWidth_le
  apply (weightTrace_work I.weights a I.preparedAccess u v).trans
  calc
    _ ≤ x + 2 * (2 * x ^ 2)^2 + 2 * (2 * x)^2 + 6 * (32 * x ^ 2) := by
      unfold preparedAccess
      gcongr
    _ = x + 8 * x ^ 4 + 200 * x ^ 2 := by ring
    _ ≤ _ := by change _ ≤ 210 * x ^ 4; omega

private theorem preparedSum_le {a : Nat} (f : Fin a → Nat) (cap : Nat)
    (h : ∀ i, f i ≤ cap) : (∑ i, f i) ≤ a * cap := by
  calc
    _ ≤ ∑ _ : Fin a, cap := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp

private theorem preparedPower_le (x : Nat) (hx : 1 ≤ x) {a b : Nat} (h : a ≤ b) :
    x ^ a ≤ x ^ b :=
  Nat.pow_le_pow_right (by omega) h

private theorem preparedDistances_polynomial :
    let a := (I.preparedScan I.weights.denominatorProduct).1
    let read := weightTrace I.weights I.weights.denominatorProduct a I.preparedAccess
    (preparedDistances read I.preparedAccess).2 ≤ 2000 * I.preparedSizeBound ^ 8 := by
  let x := I.preparedSizeBound
  let a := (I.preparedScan I.weights.denominatorProduct).1
  let read := weightTrace I.weights I.weights.denominatorProduct a I.preparedAccess
  change (preparedDistances read I.preparedAccess).2 ≤ 2000 * x ^ 8
  have hx : 1 ≤ x := I.preparationDimensions_le.1
  have hn : n₀ ≤ x := (Nat.le_succ _).trans I.preparationDimensions_le.2.2.2.2.2
  have hr : n₀ - 1 ≤ x := (Nat.sub_le _ _).trans hn
  have hs : (n₀).size + (I.weights.numeratorBits + I.weights.denominatorBits) + 1 ≤ 2 * x := by
    have := I.preparedWeightBits_le
    have := (preparedSize_le n₀).trans hn
    omega
  have hquery : (∑ u : Fin n₀, ∑ v : Fin n₀, (read u v).2) ≤ n₀ * (n₀ * (210 * x ^ 4)) :=
    preparedSum_le _ _ (fun u => preparedSum_le _ _ (I.preparedQuery_polynomial a u))
  have hreplay : (fun u v => (read u v).1) = (actualPrepared I).weight := by
    funext u v
    unfold read a actualPrepared prepareBinary
    rw [weightTrace_result, preparedScan_result]
  have har := binaryDistancesArithmetic_work I.weights I.tails.get I.heads.get I.sources.get
    I.targets.get ι₀ (List.finRange m) List.mem_finRange
  rw [preparedDistances_work, hreplay]
  have h3 := preparedPower_le x hx (show 3 ≤ 8 by decide)
  have h4 := preparedPower_le x hx (show 4 ≤ 8 by decide)
  have h5 := preparedPower_le x hx (show 5 ≤ 8 by decide)
  have h6 := preparedPower_le x hx (show 6 ≤ 8 by decide)
  calc
    _ ≤ x * (x * (x * (x * (2 * (2 * x)^2)))) +
        x * x * (x * (x * (210 * x^4))) +
        x * ((x * 5 + 2) * (32 * x^2) + x *
          (x * (x * (12 * (32 * x^2)) + (x + 6) * (32 * x^2)) + 3 * (32 * x^2)) +
          4 * (32 * x^2)) := by
      unfold preparedAccess
      gcongr
      · exact har.trans (by gcongr)
      · exact hquery.trans (by gcongr)
    _ = 210 * x^8 + 424 * x^6 + 192 * x^5 + 256 * x^4 + 192 * x^3 := by ring
    _ ≤ _ := by omega

private theorem preparedDag_polynomial :
    let a := (I.preparedScan I.weights.denominatorProduct).1
    let read := weightTrace I.weights I.weights.denominatorProduct a I.preparedAccess
    let s := ι₀ ∘ (source (V := Fin N) (k := k))
    let t := ι₀ ∘ (sink (V := Fin N) (k := k))
    (preparedDag read I.preparedAccess (actualPrepared I).data.table s t).2 ≤
      1200 * I.preparedSizeBound ^ 8 := by
  let x := I.preparedSizeBound
  let a := (I.preparedScan I.weights.denominatorProduct).1
  let read := weightTrace I.weights I.weights.denominatorProduct a I.preparedAccess
  let s := ι₀ ∘ (source (V := Fin N) (k := k))
  let t := ι₀ ∘ (sink (V := Fin N) (k := k))
  change (preparedDag read I.preparedAccess (actualPrepared I).data.table s t).2 ≤ 1200 * x ^ 8
  have hx : 1 ≤ x := I.preparationDimensions_le.1
  have hn : n₀ ≤ x := (Nat.le_succ _).trans I.preparationDimensions_le.2.2.2.2.2
  have hq : q₀ ≤ x := (Nat.le_add_right _ _).trans I.preparationDimensions_le.2.2.2.2.1
  have hbits : I.weights.numeratorBits + I.weights.denominatorBits +
      (2 * (n₀ - 1) + 1).size + 1 ≤ 4 * x := by
    have := I.preparedWeightBits_le
    have := preparedSize_le (2 * (n₀ - 1) + 1)
    omega
  have hquery : (∑ u : Fin n₀, ∑ v : Fin n₀, (read u v).2) ≤ n₀ * (n₀ * (210 * x ^ 4)) :=
    preparedSum_le _ _ (fun u => preparedSum_le _ _ (I.preparedQuery_polynomial a u))
  have hreplay : (fun u v => (read u v).1) = (actualPrepared I).weight := by
    funext u v
    unfold read a actualPrepared prepareBinary
    rw [weightTrace_result, preparedScan_result]
  rw [preparedDag_work, hreplay]
  have har (i : Fin q₀) (u v : Fin n₀) :
      preparedArithmeticWork (dagArithmetic (actualPrepared I).weight (actualPrepared I).data.table
        (s i) (t i) u v).2 ≤ 48 * x ^ 2 := by
    have h := binaryDAG_bitWork I.weights I.tails.get I.heads.get I.sources.get I.targets.get
      ι₀ (List.finRange m) List.mem_finRange u v (s i) (t i)
    refine h.trans ?_
    calc
      _ ≤ 3 * (4 * x)^2 := by gcongr
      _ = _ := by ring
  have hsum : (∑ i : Fin q₀, ∑ u : Fin n₀, ∑ v : Fin n₀,
        preparedArithmeticWork (dagArithmetic (actualPrepared I).weight (actualPrepared I).data.table
          (s i) (t i) u v).2) ≤ q₀ * (n₀ * (n₀ * (48 * x ^ 2))) :=
    preparedSum_le _ _ (fun i => preparedSum_le _ _ (fun u => preparedSum_le _ _ (har i u)))
  have h3 := preparedPower_le x hx (show 3 ≤ 8 by decide)
  have h4 := preparedPower_le x hx (show 4 ≤ 8 by decide)
  have h5 := preparedPower_le x hx (show 5 ≤ 8 by decide)
  have h7 := preparedPower_le x hx (show 7 ≤ 8 by decide)
  calc
    _ ≤ x * (x * (x * (210 * x^4))) + x * (x * (x * (48 * x^2))) +
        x * (x * (x * (20 * (32 * x^2)) + 4 * (32 * x^2)) + 4 * (32 * x^2)) := by
      unfold preparedAccess
      gcongr
      · exact hquery.trans (by gcongr)
      · exact hsum.trans (by gcongr)
    _ = 210 * x^7 + 688 * x^5 + 128 * x^4 + 128 * x^3 := by ring
    _ ≤ _ := by omega

private theorem preparedPosition_polynomial :
    let s := ι₀ ∘ (source (V := Fin N) (k := k))
    let t := ι₀ ∘ (sink (V := Fin N) (k := k))
    (preparedPositions I.preparedAccess (actualPrepared I).data.table s t).2 ≤
      1000 * I.preparedSizeBound ^ 8 := by
  let x := I.preparedSizeBound
  let s := ι₀ ∘ (source (V := Fin N) (k := k))
  let t := ι₀ ∘ (sink (V := Fin N) (k := k))
  change (preparedPositions I.preparedAccess (actualPrepared I).data.table s t).2 ≤ 1000 * x ^ 8
  have hx : 1 ≤ x := I.preparationDimensions_le.1
  have hn : n₀ ≤ x := (Nat.le_succ _).trans I.preparationDimensions_le.2.2.2.2.2
  have hq : q₀ ≤ x := (Nat.le_add_right _ _).trans I.preparationDimensions_le.2.2.2.2.1
  have hc : coordinateBits I.weights n₀ k + 2 ≤ x := by
    have h := I.centeredPrecision_le
    change coordinateBits I.weights n₀ k + 2 ≤ 45 * I.explicitInputBits ^ 2 at h
    exact h.trans (by unfold x preparedSizeBound; omega)
  have hbits :
      max (I.weights.numeratorBits + I.weights.denominatorBits + (n₀ - 1).size)
        (coordinateBits I.weights n₀ k + (q₀).size) + 2 ≤ 4 * x := by
    have := I.preparedWeightBits_le
    have := (preparedSize_le q₀).trans hq
    have := (preparedSize_le (n₀ - 1)).trans ((Nat.sub_le _ _).trans hn)
    omega
  have hart (v : Fin n₀) :
      preparedArithmeticWork (centeredArithmetic (actualPrepared I).data.table s t v).2 ≤
        6 * q₀ * (4 * x) ^ 2 := by
    unfold preparedArithmeticWork
    rw [← centeredArithmetic_length (actualPrepared I).data.table s t v]
    apply ArithmeticStep.sum_bitWork_le
    intro op ho
    apply le_trans _ hbits
    have h := binaryCenteredArithmetic_width I.weights I.tails.get I.heads.get I.sources.get
      I.targets.get ι₀ (List.finRange m) List.mem_finRange ((ι₀).symm v)
    rw [Equiv.apply_symm_apply] at h
    exact h op ho
  have h3 := preparedPower_le x hx (show 3 ≤ 8 by decide)
  have h4 := preparedPower_le x hx (show 4 ≤ 8 by decide)
  calc
    _ ≤ n₀ * (6 * q₀ * (4 * x)^2 + (24 * q₀ + 4) * I.preparedAccess) := by
      apply preparedRunVector_work
      intro v
      exact Nat.add_le_add_right (hart v) _
    _ ≤ x * (6 * x * (4 * x)^2 + (24 * x + 4) * (32 * x^2)) := by
      unfold preparedAccess
      gcongr
    _ = 864 * x^4 + 128 * x^3 := by ring
    _ ≤ _ := by omega

/-- All setup, scaling, label insertion, relaxation, DAG, reachability and
centering work is bounded by a fixed polynomial in the explicit input size.
Sorting and the terminal dispatch use their own traces. -/
theorem preparedBitData_polynomial :
    I.preparedBitData.2 ≤ 12000 * I.preparedSizeBound ^ 8 := by
  let x := I.preparedSizeBound
  have hx : 1 ≤ x := I.preparationDimensions_le.1
  have hq : q₀ ≤ x := (Nat.le_add_right _ _).trans I.preparationDimensions_le.2.2.2.2.1
  have hf := I.preparedDenominator_polynomial
  have hscan := I.preparedScan_polynomial
  have hdist := I.preparedDistances_polynomial
  have hdag := I.preparedDag_polynomial
  have hpos := I.preparedPosition_polynomial
  have hReach := preparedReachability_work I.preparedAccess (actualPrepared I).data.table
    (ι₀ ∘ (source (V := Fin N) (k := k))) (ι₀ ∘ (sink (V := Fin N) (k := k)))
  have hWidth2 := preparedPower_le x hx (show 2 ≤ 8 by decide)
  have hWidth3 := preparedPower_le x hx (show 3 ≤ 8 by decide)
  have hWidth5 := preparedPower_le x hx (show 5 ≤ 8 by decide)
  unfold preparedBitData preparedBitDataAt
  simp only [preparedScan_at_finRange]
  simp only [preparedDenominator_result]
  rw [preparedDistances_result]
  have hread :
      (fun a b => (weightTrace I.weights I.weights.denominatorProduct
        (I.preparedScan I.weights.denominatorProduct).1 I.preparedAccess a b).1) =
        (actualPrepared I).weight := by
    funext a b
    rw [weightTrace_result, preparedScan_result]
    rfl
  rw [hread]
  have hmono : q₀ * (17 * I.preparedAccess) + 2 * I.preparedAccess ≤ 608 * x^3 := by
    calc
      _ ≤ x * (17 * (32 * x^2)) + 2 * (32 * x^2) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hq) _
      _ = 544 * x^3 + 64 * x^2 := by ring
      _ ≤ _ := by
        have h := preparedPower_le x hx (show 2 ≤ 3 by decide)
        omega
  have hPad : 16 * I.preparedAccess ≤ 512 * x ^ 2 := by
    change 16 * (32 * x ^ 2) ≤ 512 * x ^ 2
    rw [← Nat.mul_assoc]
  have ht := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add hf hscan) hdist) hdag) hpos) (hReach.trans hmono)) hPad
  apply ht.trans
  change 200 * x^3 + 6000 * x^5 + 2000 * x^8 + 1200 * x^8 + 1000 * x^8 +
    608 * x^3 + 512 * x^2 ≤ 12000 * x^8
  omega

end IndexedBinaryInput
end DSPP.Logarithmic.Preprocess
