import DSPP.Logarithmic.PreparedBitOrder

namespace DSPP.Logarithmic.Preprocess

open DirectedInput

private def preparedOr (left : PreparedBitRun Bool)
    (right : Unit → PreparedBitRun Bool) (access : Nat) : PreparedBitRun Bool :=
  if left.1 then (true, left.2 + access)
  else
    let r := right ()
    (r.1, left.2 + r.2 + access)

private theorem preparedOr_result (left : PreparedBitRun Bool)
    (right : Unit → PreparedBitRun Bool) (access : Nat) :
    (preparedOr left right access).1 = (left.1 || (right ()).1) := by
  cases h : left.1 <;> simp [preparedOr, h]

private theorem preparedOr_work (left : PreparedBitRun Bool)
    (right : Unit → PreparedBitRun Bool) (access : Nat) :
    (preparedOr left right access).2 ≤ left.2 + (right ()).2 + access := by
  unfold preparedOr
  split
  · change left.2 + access ≤ _
    omega
  · exact le_rfl

private def preparedAny {α : Type*} (p : α → PreparedBitRun Bool) (access : Nat)
    (xs : List α) : PreparedBitRun Bool :=
  let r := preparedAll (fun a => let aRun := p a; (!aRun.1, aRun.2)) access xs
  (!r.1, r.2 + access)

private theorem preparedAny_result {α : Type*} (p : α → PreparedBitRun Bool)
    (access : Nat) (xs : List α) : (preparedAny p access xs).1 = xs.any (fun a => (p a).1) := by
  simp only [preparedAny, preparedAll_result]
  induction xs with
  | nil => rfl
  | cons a as ih => cases h : (p a).1 <;> simp [h, ih]

private theorem preparedAny_work {α : Type*} (p : α → PreparedBitRun Bool) (access : Nat)
    (xs : List α) (cap : Nat) (h : ∀ a, (p a).2 ≤ cap) :
    (preparedAny p access xs).2 ≤ xs.length * (cap + 3 * access) + 2 * access := by
  have ha := preparedAll_work (fun a => (!(p a).1, (p a).2)) access xs cap h
  exact (Nat.add_le_add_right ha _).trans (by omega)

namespace IndexedBinaryInput

variable {N m k : Nat} (I : IndexedBinaryInput N m k)

local notation "n₀" => preparedDimension N k
local notation "ι₀" => normalizedIndex N k

/-- Two input vector reads followed by equality of the indexed vertices. -/
private def preparedTerminalEqual (a b : Vector (Fin N) k) (i j : Fin k) : PreparedBitRun Bool :=
  let u := a.get i
  let v := b.get j
  (decide (u = v), (ArithmeticStep.compare u.val v.val).bitWork + 2 * I.preparedAccess)

private theorem preparedTerminalEqual_work (a b : Vector (Fin N) k) (i j : Fin k) :
    (I.preparedTerminalEqual a b i j).2 ≤ 3 * I.preparedAccess := by
  let x := I.dimensionBound
  have hx : 1 ≤ x := I.dimensions_le.1
  have hN := I.dimensions_le.2.1
  have h2 : x ≤ x ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hc := preparedCompare_le (a.get i).val (b.get j).val N (a.get i).isLt.le (b.get j).isLt.le
  have hsize := preparedSize_le N
  change (ArithmeticStep.compare (a.get i).val (b.get j).val).bitWork + 2 * (32 * x ^ 2) ≤
    3 * (32 * x ^ 2)
  omega

/-- Preserve the short-circuit order of the four terminal comparisons. -/
private def preparedConflictPair (i j : Fin k) : PreparedBitRun Bool :=
  let a := I.preparedAccess
  let distinct := (ArithmeticStep.compare i.val j.val).bitWork + 3 * a
  if i = j then (false, distinct)
  else
    let r := preparedOr (I.preparedTerminalEqual I.sources I.sources i j) (fun _ =>
      preparedOr (I.preparedTerminalEqual I.sources I.targets i j) (fun _ =>
        preparedOr (I.preparedTerminalEqual I.targets I.sources i j) (fun _ =>
          I.preparedTerminalEqual I.targets I.targets i j) a) a) a
    (r.1, distinct + r.2)

private theorem preparedConflictPair_result (i j : Fin k) :
    (I.preparedConflictPair i j).1 =
      (decide (i ≠ j) && (decide (I.sources.get i = I.sources.get j) ||
        decide (I.sources.get i = I.targets.get j) ||
        decide (I.targets.get i = I.sources.get j) ||
        decide (I.targets.get i = I.targets.get j))) := by
  by_cases h : i = j <;>
    simp [preparedConflictPair, preparedTerminalEqual, preparedOr_result, h, Bool.or_assoc]

private theorem preparedConflictPair_work (i j : Fin k) :
    (I.preparedConflictPair i j).2 ≤ 20 * I.preparedAccess := by
  let x := I.dimensionBound
  let a := I.preparedAccess
  have hx : 1 ≤ x := I.dimensions_le.1
  have h2 : x ≤ x ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hk := I.dimensions_le.2.2.2.1
  have hsize := preparedSize_le k
  have hc := preparedCompare_le i.val j.val k i.isLt.le j.isLt.le
  have hIndex : (ArithmeticStep.compare i.val j.val).bitWork ≤ a := by
    change _ ≤ 32 * x ^ 2
    omega
  let ss := I.preparedTerminalEqual I.sources I.sources i j
  let st := I.preparedTerminalEqual I.sources I.targets i j
  let ts := I.preparedTerminalEqual I.targets I.sources i j
  let tt := I.preparedTerminalEqual I.targets I.targets i j
  have hss : ss.2 ≤ 3 * a := I.preparedTerminalEqual_work _ _ _ _
  have hst : st.2 ≤ 3 * a := I.preparedTerminalEqual_work _ _ _ _
  have hts : ts.2 ≤ 3 * a := I.preparedTerminalEqual_work _ _ _ _
  have htt : tt.2 ≤ 3 * a := I.preparedTerminalEqual_work _ _ _ _
  have hr₁ := preparedOr_work ts (fun _ => tt) a
  have hr₂ := preparedOr_work st (fun _ => preparedOr ts (fun _ => tt) a) a
  have hr₃ := preparedOr_work ss
    (fun _ => preparedOr st (fun _ => preparedOr ts (fun _ => tt) a) a) a
  change (if i = j then (false, (ArithmeticStep.compare i.val j.val).bitWork + 3 * a)
    else (_, (ArithmeticStep.compare i.val j.val).bitWork + 3 * a +
      (preparedOr ss (fun _ => preparedOr st (fun _ => preparedOr ts (fun _ => tt) a) a) a).2)).2
    ≤ 20 * a
  split <;> omega

def preparedConflict : PreparedBitRun Bool :=
  let a := I.preparedAccess
  let pairs := List.finRange k
  let result := preparedAny (fun i =>
    let row := preparedAny (I.preparedConflictPair i) a pairs
    (row.1, row.2 + 2 * a)) a pairs
  (result.1, (6 * k + 1) * a + result.2)

theorem preparedConflict_result : I.preparedConflict.1 =
    conflictingTerminals I.sources.get I.targets.get := by
  simp only [preparedConflict, preparedAny_result, preparedConflictPair_result, conflictingTerminals]

theorem preparedConflict_polynomial :
    I.preparedConflict.2 ≤ 1100 * I.dimensionBound ^ 4 := by
  let x := I.dimensionBound
  let a := I.preparedAccess
  have hx : 2 ≤ x := (two_le_pairCount k).trans
    ((Nat.le_add_right _ _).trans I.dimensions_le.2.2.2.2.1)
  have hk : k ≤ x := (Nat.le_add_right _ _).trans I.dimensions_le.2.2.2.1
  have h24 : x ^ 2 ≤ x ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h34 : 2 * x ^ 3 ≤ x ^ 4 := by
    rw [show x ^ 4 = x * x ^ 3 by ring]
    exact Nat.mul_le_mul_right _ hx
  have hrow (i : Fin k) :
      (preparedAny (I.preparedConflictPair i) a (List.finRange k)).2 ≤
        k * (23 * a) + 2 * a := by
    simpa [List.length_finRange, show 20 * a + 3 * a = 23 * a by omega] using
      preparedAny_work (I.preparedConflictPair i) a (List.finRange k) (20 * a)
        (I.preparedConflictPair_work i)
  calc
    _ ≤ (6 * k + 1) * a + (k * ((k * (23 * a) + 2 * a + 2 * a) + 3 * a) + 2 * a) := by
      have hb (i : Fin k) := Nat.add_le_add_right (hrow i) (2 * a)
      have hr := preparedAny_work
        (fun i : Fin k =>
          let r := preparedAny (I.preparedConflictPair i) a (List.finRange k)
          (r.1, r.2 + 2 * a)) a (List.finRange k)
        (k * (23 * a) + 2 * a + 2 * a) hb
      simpa only [preparedConflict, List.length_finRange] using
        Nat.add_le_add_left hr ((6 * k + 1) * a)
    _ ≤ (6 * x + 1) * a + (x * ((x * (23 * a) + 2 * a + 2 * a) + 3 * a) + 2 * a) := by
      gcongr
    _ = 736 * x ^ 4 + 416 * x ^ 3 + 96 * x ^ 2 := by unfold a preparedAccess; ring
    _ ≤ _ := by change _ ≤ 1100 * x ^ 4; omega

/-- Prepare the table stage's input after dispatch. The sorted vertex list is
owned by the replay, while the proof fields certify its existing semantics. -/
inductive PreparedBitDispatch where
  | empty (h : k = 0)
  | conflict
  | unreachable (p : BinaryPrepared (Fin m) n₀ k)
  | ready (p : BinaryPrepared (Fin m) n₀ k) (hp : p = I.preparedForInput)
      (vs : List (Vertex (Fin N) k)) (hvs : vs = (I.preparedTableForInput p hp).vertices)

private def preparedDispatchData (run : PreparedBitRun (BinaryPrepared (Fin m) n₀ k))
    (hp : run.1 = I.preparedForInput) : PreparedBitRun I.PreparedBitDispatch :=
  if run.1.data.reachable then
    let order := I.preparedOrder run.1
    (.ready run.1 hp order.1 (I.preparedOrder_result _ hp), run.2 + 4 * I.preparedAccess + order.2)
  else (.unreachable run.1, run.2 + 4 * I.preparedAccess)

private theorem preparedDispatchData_result (run : PreparedBitRun (BinaryPrepared (Fin m) n₀ k))
    (hp : run.1 = I.preparedForInput) :
    (I.preparedDispatchData run hp).1 =
      if I.preparedForInput.data.reachable then
        .ready I.preparedForInput rfl (I.preparedTableForInput I.preparedForInput rfl).vertices rfl
      else .unreachable I.preparedForInput := by
  obtain ⟨p, cost⟩ := run
  change p = I.preparedForInput at hp
  subst p
  have hs := I.preparedOrder_result I.preparedForInput rfl
  cases h : I.preparedForInput.data.reachable
  · simp [preparedDispatchData, h]
  · simp only [preparedDispatchData, h, ↓reduceIte]
    congr

def preparedBitFront : PreparedBitRun I.PreparedBitDispatch :=
  let arcs := List.finRange m
  let entry := (4 * arcs.length + k + 20) * I.preparedAccess
  if h : k = 0 then (.empty h, entry)
  else
    let conflict := I.preparedConflict
    let before := entry + conflict.2 + (k + 4) * I.preparedAccess
    if conflict.1 then (.conflict, before)
    else
      let run := I.preparedDispatchData (I.preparedBitDataAt arcs) I.preparedBitData_result
      (run.1, before + run.2)

/-- The production preprocessing and its dispatch decisions, exposed for
composition with measured table construction and witness recovery. -/
def preparedBitFrontSpec : I.PreparedBitDispatch :=
  if h : k = 0 then .empty h
  else if conflictingTerminals I.sources.get I.targets.get then .conflict
  else
    let p := I.preparedForInput
    if p.data.reachable then .ready p rfl (I.preparedTableForInput p rfl).vertices rfl
    else .unreachable p

theorem preparedBitFront_result : I.preparedBitFront.1 = I.preparedBitFrontSpec := by
  by_cases h₀ : k = 0
  · simp [preparedBitFront, preparedBitFrontSpec, h₀]
  · by_cases hc : conflictingTerminals I.sources.get I.targets.get = true
    · simp [preparedBitFront, preparedBitFrontSpec, h₀, I.preparedConflict_result, hc]
    · simp [preparedBitFront, preparedBitFrontSpec, h₀, I.preparedConflict_result, hc,
        preparedBitData_at_finRange, preparedDispatchData_result]

theorem preparedBitFront_polynomial :
    I.preparedBitFront.2 ≤ 27000 * I.dimensionBound ^ 8 := by
  let x := I.dimensionBound
  let a := I.preparedAccess
  have hx : 1 ≤ x := I.dimensions_le.1
  have hm : m ≤ x := I.dimensions_le.2.2.1
  have hk : k ≤ x := (Nat.le_add_right _ _).trans I.dimensions_le.2.2.2.1
  have h2 : x ^ 2 ≤ x ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
  have h3 : x ^ 3 ≤ x ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
  have h4 : x ^ 4 ≤ x ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
  have hEntry : (4 * m + k + 20) * a + (k + 4) * a + 4 * a ≤ 1100 * x ^ 8 := by
    calc
      _ ≤ (4 * x + x + 20) * a + (x + 4) * a + 4 * a := by gcongr
      _ = 192 * x ^ 3 + 896 * x ^ 2 := by unfold a preparedAccess; ring
      _ ≤ _ := by omega
  have hCheck : I.preparedConflict.2 ≤ 1100 * x ^ 4 := I.preparedConflict_polynomial
  have hPrep : I.preparedBitData.2 ≤ 12000 * x ^ 8 := I.preparedBitData_polynomial
  have hSort : (I.preparedOrder I.preparedForInput).2 ≤ 12000 * x ^ 8 := I.preparedOrder_polynomial
  have hData : I.preparedBitData.1 = I.preparedForInput := I.preparedBitData_result
  unfold preparedBitFront
  simp only [List.length_finRange]
  split
  · change (4 * m + k + 20) * a ≤ 27000 * x ^ 8
    omega
  · split
    · change (4 * m + k + 20) * a + I.preparedConflict.2 + (k + 4) * a ≤ 27000 * x ^ 8
      omega
    · unfold preparedDispatchData
      split
      · change (4 * m + k + 20) * a + I.preparedConflict.2 + (k + 4) * a +
          (I.preparedBitData.2 + 4 * a + (I.preparedOrder I.preparedBitData.1).2) ≤ 27000 * x ^ 8
        rw [hData]
        omega
      · change (4 * m + k + 20) * a + I.preparedConflict.2 + (k + 4) * a +
          (I.preparedBitData.2 + 4 * a) ≤ 27000 * x ^ 8
        omega

private theorem preparedProductSize (a b : Nat) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self a) (Nat.lt_size_self b).le (by positivity)

private theorem preparedPowerSize (a e : Nat) : (a ^ e).size ≤ e * a.size + 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (preparedProductSize (a ^ e) a).trans (by omega)

/-- Absolute field addresses can use a preprocessing-local arena. Even an
arena giving one distinct address to each charged bit fits in half of a
padded field operation. The other half covers the encoded payload. -/
theorem preparedArenaWidth :
    (27000 * I.dimensionBound ^ 8).size + 1 ≤ 16 * I.dimensionBound ^ 2 := by
  let x := I.dimensionBound
  have hp := two_le_pairCount k
  have hq := I.dimensions_le.2.2.2.2.1
  have hx : 2 ≤ x := by omega
  have hm : 2 * x ≤ x ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right x hx
  have hprod := preparedProductSize 27000 (x ^ 8)
  have hpow := preparedPowerSize x 8
  have hsize := preparedSize_le x
  have hd : (27000 : Nat).size = 15 := by decide
  change (27000 * x ^ 8).size + 1 ≤ 16 * x ^ 2
  omega

/-- Use the sorted list already produced by the preprocessing replay when
building the table-stage interface. -/
def preparedTableWithOrder
    (p : BinaryPrepared (Fin m) n₀ k) (hp : p = I.preparedForInput)
    (vs : List (Vertex (Fin N) k)) (hvs : vs = (I.preparedTableForInput p hp).vertices) :
    TableInput (binaryModel I.weights I.tails.get I.heads.get I.sources.get I.targets.get
      ι₀ (List.finRange m) List.mem_finRange p hp) where
  vertices := vs
  vertices_nodup := hvs.symm ▸ (I.preparedTableForInput p hp).vertices_nodup
  vertices_complete := hvs.symm ▸ (I.preparedTableForInput p hp).vertices_complete
  edge i u v := p.data.inD i (ι₀ u) (ι₀ v)
  edge_spec := (I.preparedTableForInput p hp).edge_spec
  same u v := (List.finRange (pairCount k)).all fun i =>
    decide (p.data.coordinate (ι₀ u) i = p.data.coordinate (ι₀ v) i)
  same_spec := (I.preparedTableForInput p hp).same_spec
  rank v := (I.preparedRank p v).1
  order := by
    subst vs
    simpa only [I.preparedRank_result p hp] using (I.preparedTableForInput p hp).order
  edge_order := by
    intro i u v hs he
    rw [I.preparedRank_result p hp u, I.preparedRank_result p hp v]
    exact (I.preparedTableForInput p hp).edge_order i u v hs he

theorem preparedTableWithOrder_result
    (p : BinaryPrepared (Fin m) n₀ k) (hp : p = I.preparedForInput)
    (vs : List (Vertex (Fin N) k)) (hvs : vs = (I.preparedTableForInput p hp).vertices) :
    I.preparedTableWithOrder p hp vs hvs = I.preparedTableForInput p hp := by
  subst vs
  rfl

/-- Plug the existing table solver and witness recovery into the replayed
front end. Only the front end's work is charged by this module. -/
def preparedBitAnswer : Option (Vector (List (Fin m × Fin N)) k) :=
  match I.preparedBitFront.1 with
  | .empty h => some (Vector.ofFn fun i => Fin.elim0 (Fin.cast h i))
  | .conflict | .unreachable _ => none
  | .ready p hp vs hvs =>
    let input := I.preparedTableWithOrder p hp vs hvs
    let tests := preparedCellTests p.data ι₀
    ((solveNormalizedAt input tests source sink).map (ArcScan.recoverWithTable ι₀ p.labels)).map
      Vector.ofFn

theorem preparedBitAnswer_result : I.preparedBitAnswer = I.solve := by
  unfold preparedBitAnswer
  rw [I.preparedBitFront_result]
  by_cases hk : k = 0
  · subst k
    simp [preparedBitFrontSpec, solve, solveRational]
  · by_cases hc : conflictingTerminals I.sources.get I.targets.get = true
    · simp [preparedBitFrontSpec, solve, solveRational, hk, hc]
    · cases hr : (prepareBinary I.weights I.tails.get I.heads.get I.sources.get I.targets.get
          ι₀ (List.finRange m)).data.reachable <;>
        simp [preparedBitFrontSpec, preparedForInput, preparedTableForInput, solve, solveRational,
          hk, hc, hr, preparedTableWithOrder_result]

end IndexedBinaryInput
end DSPP.Logarithmic.Preprocess
