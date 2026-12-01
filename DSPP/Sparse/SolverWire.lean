import DSPP.Sparse.SolverRationalCache
import DSPP.Logarithmic.PreparedBitTables
import ToTuring.EncLemmas

namespace DSPP.Logarithmic.Preprocess.IndexedBinaryInput

open Groundwork
open scoped BigOperators

abbrev ArcRecord := ℕ × ℕ × ℕ × ℕ
abbrev DemandRecord := ℕ × ℕ
abbrev GraphWire := (ℕ × ℕ × ℕ) × List Unit × List ArcRecord × List DemandRecord

variable {n m k : ℕ} (B : IndexedBinaryInput n m k)

def arcRecords : List ArcRecord :=
  List.ofFn fun e : Fin m => (B.tails.get e, B.heads.get e, B.numerators.get e, B.denominators.get e)

def demandRecords : List DemandRecord :=
  List.ofFn fun i : Fin k => (B.sources.get i, B.targets.get i)

/-- A first-order input record for the graph driver, with a record for each
    vertex, each labelled arc and each demand pair in input order. -/
def toGraphWire : GraphWire :=
  ((n, m, k), List.replicate n (), B.arcRecords, B.demandRecords)

private def arcFits (n : ℕ) (e : ArcRecord) : Bool :=
  decide (e.1 < n ∧ e.2.1 < n ∧ 0 < e.2.2.1 ∧ 0 < e.2.2.2)

private def demandFits (n : ℕ) (i : DemandRecord) : Bool :=
  decide (i.1 < n ∧ i.2 < n)

private def readAt {α : Type} (xs : List α) {count : ℕ} (h : xs.length = count) (i : Fin count) : α :=
  xs.get (Fin.cast h.symm i)

private theorem readAt_ofFn {α : Type} {count : ℕ} (f : Fin count → α)
    (h : (List.ofFn f).length = count) (i : Fin count) :
    readAt (List.ofFn f) h i = f i := by
  simp [readAt]

private def graphWireFields {n m k : ℕ} (arc : Fin m → ArcRecord) (demand : Fin k → DemandRecord)
    (hArc : ∀ e, (arc e).1 < n ∧ (arc e).2.1 < n ∧ 0 < (arc e).2.2.1 ∧ 0 < (arc e).2.2.2)
    (hDemand : ∀ i, (demand i).1 < n ∧ (demand i).2 < n) : IndexedBinaryInput n m k where
  tails := Vector.ofFn fun e => ⟨(arc e).1, (hArc e).1⟩
  heads := Vector.ofFn fun e => ⟨(arc e).2.1, (hArc e).2.1⟩
  sources := Vector.ofFn fun i => ⟨(demand i).1, (hDemand i).1⟩
  targets := Vector.ofFn fun i => ⟨(demand i).2, (hDemand i).2⟩
  numerators := Vector.ofFn fun e => (arc e).2.2.1
  denominators := Vector.ofFn fun e => (arc e).2.2.2
  numerator_pos := by intro e; simpa only [Vector.get_ofFn] using (hArc e).2.2.1
  denominator_pos := by intro e; simpa only [Vector.get_ofFn] using (hArc e).2.2.2

/-- Validate the dimensions, indexed endpoints, and positive weight fields
    before constructing the typed input used for decision and recovery. -/
def fromGraphWire (w : GraphWire) : Option (IndexedBinaryInput w.1.1 w.1.2.1 w.1.2.2) :=
  let arcs := w.2.2.1
  let demands := w.2.2.2
  if w.2.1.length = w.1.1 then
    if ha : arcs.length = w.1.2.1 then
      if hd : demands.length = w.1.2.2 then
        if hv : arcs.all (arcFits w.1.1) = true then
          if ht : demands.all (demandFits w.1.1) = true then
            let arc := readAt arcs ha
            let demand := readAt demands hd
            have hArc (e : Fin w.1.2.1) :
                (arc e).1 < w.1.1 ∧ (arc e).2.1 < w.1.1 ∧ 0 < (arc e).2.2.1 ∧ 0 < (arc e).2.2.2 :=
              of_decide_eq_true (List.all_eq_true.mp hv _ (List.get_mem _ _))
            have hDemand (i : Fin w.1.2.2) : (demand i).1 < w.1.1 ∧ (demand i).2 < w.1.1 :=
              of_decide_eq_true (List.all_eq_true.mp ht _ (List.get_mem _ _))
            some (graphWireFields arc demand hArc hDemand)
          else none
        else none
      else none
    else none
  else none

theorem fromGraphWire_toGraphWire : fromGraphWire B.toGraphWire = some B := by
  have ha : B.arcRecords.all (arcFits n) = true := by
    apply List.all_eq_true.mpr
    intro a hm
    obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hm
    simp [arcFits, B.numerator_pos e, B.denominator_pos e]
  have hd : B.demandRecords.all (demandFits n) = true := by
    apply List.all_eq_true.mpr
    intro d hm
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
    simp [demandFits]
  have hLenA : B.arcRecords.length = m := List.length_ofFn
  have hLenD : B.demandRecords.length = k := List.length_ofFn
  unfold fromGraphWire toGraphWire
  dsimp only
  simp only [List.length_replicate, ↓reduceIte]
  rw [dite_eq_left hLenA, dite_eq_left hLenD, dite_eq_left ha, dite_eq_left hd]
  apply congrArg some
  cases B
  simp [graphWireFields, arcRecords, demandRecords, readAt_ofFn, Vector.get]

private def wireLength {α : Type} (field : ℕ) : List α → PreparedBitRun ℕ
  | [] => (0, field)
  | _ :: xs =>
    let tail := wireLength field xs
    (tail.1 + 1, tail.2 + 5 * field)

private theorem wireLength_result {α : Type} (field : ℕ) (xs : List α) :
    (wireLength field xs).1 = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [wireLength, List.length_cons, ih]

private theorem wireLength_work {α : Type} (field : ℕ) (xs : List α) :
    (wireLength field xs).2 = (5 * xs.length + 1) * field := by
  induction xs with
  | nil => simp [wireLength]
  | cons a xs ih => simp only [wireLength, List.length_cons, ih]; ring

private def wireRead {α : Type} (field : ℕ) : (xs : List α) → Fin xs.length → PreparedBitRun α
  | [], i => Fin.elim0 i
  | a :: xs, i => Fin.cases (a, 4 * field)
      (fun j => let rest := wireRead field xs j; (rest.1, rest.2 + 5 * field)) i

private theorem wireRead_result {α : Type} (field : ℕ) (xs : List α) (i : Fin xs.length) :
    (wireRead field xs i).1 = xs.get i := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons a xs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih j

private theorem wireRead_work {α : Type} (field : ℕ) (xs : List α) (i : Fin xs.length) :
    (wireRead field xs i).2 ≤ 5 * (i.val + 1) * field := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons a xs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change 4 * field ≤ 5 * field
      omega
    · change (wireRead field xs j).2 + 5 * field ≤ 5 * (j.val + 1 + 1) * field
      calc
        _ ≤ 5 * (j.val + 1) * field + 5 * field := Nat.add_le_add_right (ih j) _
        _ = _ := by ring

private def wireArcTest (field n : ℕ) (e : ArcRecord) : PreparedBitRun Bool :=
  (arcFits n e, (ArithmeticStep.compare e.1 n).bitWork +
    (ArithmeticStep.compare e.2.1 n).bitWork + (ArithmeticStep.compare 0 e.2.2.1).bitWork +
    (ArithmeticStep.compare 0 e.2.2.2).bitWork + 12 * field)

private def wireDemandTest (field n : ℕ) (i : DemandRecord) : PreparedBitRun Bool :=
  (demandFits n i, (ArithmeticStep.compare i.1 n).bitWork +
    (ArithmeticStep.compare i.2 n).bitWork + 8 * field)

private theorem wireArcs_result (field n : ℕ) (xs : List ArcRecord) :
    (preparedAll (wireArcTest field n) field xs).1 = xs.all (arcFits n) :=
  preparedAll_result _ _ _

private theorem wireDemands_result (field n : ℕ) (xs : List DemandRecord) :
    (preparedAll (wireDemandTest field n) field xs).1 = xs.all (demandFits n) :=
  preparedAll_result _ _ _

private def wireDecodeFields (field : ℕ) (w : GraphWire)
    (ha : w.2.2.1.length = w.1.2.1) (hd : w.2.2.2.length = w.1.2.2)
    (hv : w.2.2.1.all (arcFits w.1.1) = true) (ht : w.2.2.2.all (demandFits w.1.1) = true) :
    PreparedBitRun (IndexedBinaryInput w.1.1 w.1.2.1 w.1.2.2) :=
  let a := fun e => wireRead field w.2.2.1 (Fin.cast ha.symm e)
  let d := fun i => wireRead field w.2.2.2 (Fin.cast hd.symm i)
  have hArc (e : Fin w.1.2.1) :
      (a e).1.1 < w.1.1 ∧ (a e).1.2.1 < w.1.1 ∧ 0 < (a e).1.2.2.1 ∧ 0 < (a e).1.2.2.2 := by
    simp only [a, wireRead_result]
    exact of_decide_eq_true (List.all_eq_true.mp hv _ (List.get_mem _ _))
  have hDemand (i : Fin w.1.2.2) : (d i).1.1 < w.1.1 ∧ (d i).1.2 < w.1.1 := by
    simp only [d, wireRead_result]
    exact of_decide_eq_true (List.all_eq_true.mp ht _ (List.get_mem _ _))
  (graphWireFields (fun e => (a e).1) (fun i => (d i).1) hArc hDemand,
    4 * (∑ e : Fin w.1.2.1, ((a e).2 + 8 * field)) +
      2 * (∑ i : Fin w.1.2.2, ((d i).2 + 8 * field)) + 24 * field)

private theorem wireDecodeFields_result (field : ℕ) (w : GraphWire)
    (ha : w.2.2.1.length = w.1.2.1) (hd : w.2.2.2.length = w.1.2.2)
    (hv : w.2.2.1.all (arcFits w.1.1) = true) (ht : w.2.2.2.all (demandFits w.1.1) = true) :
    (wireDecodeFields field w ha hd hv ht).1 =
      graphWireFields (readAt w.2.2.1 ha) (readAt w.2.2.2 hd)
        (fun _ => of_decide_eq_true (List.all_eq_true.mp hv _ (List.get_mem _ _)))
        (fun _ => of_decide_eq_true (List.all_eq_true.mp ht _ (List.get_mem _ _))) := by
  unfold wireDecodeFields graphWireFields readAt
  simp only [wireRead_result]

/-- Follow the wire driver's validation order. Padded fields include the
address, record tags and length/index counters. Arithmetic comparisons
use their actual binary operand widths. The six successful reconstruction
loops pay for their list reads and vector field writes separately. -/
def decodeGraphWireWithWork (field : ℕ) (w : GraphWire) :
    PreparedBitRun (Option (IndexedBinaryInput w.1.1 w.1.2.1 w.1.2.2)) :=
  let n := wireLength field w.2.1
  let nWork := n.2 + (ArithmeticStep.compare n.1 w.1.1).bitWork + 6 * field
  if hn : n.1 = w.1.1 then
    let a := wireLength field w.2.2.1
    let aWork := nWork + a.2 + (ArithmeticStep.compare a.1 w.1.2.1).bitWork + 6 * field
    if ha : a.1 = w.1.2.1 then
      let d := wireLength field w.2.2.2
      let dWork := aWork + d.2 + (ArithmeticStep.compare d.1 w.1.2.2).bitWork + 6 * field
      if hd : d.1 = w.1.2.2 then
        let arcs := preparedAll (wireArcTest field w.1.1) field w.2.2.1
        let aCheck := dWork + arcs.2 + 4 * field
        if hv : arcs.1 = true then
          let demands := preparedAll (wireDemandTest field w.1.1) field w.2.2.2
          let dCheck := aCheck + demands.2 + 4 * field
          if ht : demands.1 = true then
            let result := wireDecodeFields field w
              ((wireLength_result ..).symm.trans ha) ((wireLength_result ..).symm.trans hd)
              ((wireArcs_result ..).symm.trans hv) ((wireDemands_result ..).symm.trans ht)
            (some result.1, dCheck + result.2)
          else (none, dCheck)
        else (none, aCheck)
      else (none, dWork)
    else (none, aWork)
  else (none, nWork)

theorem decodeGraphWireWithWork_result (field : ℕ) (w : GraphWire) :
    (decodeGraphWireWithWork field w).1 = fromGraphWire w := by
  unfold decodeGraphWireWithWork fromGraphWire
  dsimp only
  simp only [wireLength_result, wireArcs_result, wireDemands_result]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  dsimp only
  rw [wireDecodeFields_result]

private theorem wireLen_element {α : Type} [Enc α] (xs : List α) {v : α} (hv : v ∈ xs) :
    len v ≤ len xs := by
  induction xs with
  | nil => simp at hv
  | cons a xs ih =>
    rw [len_cons]
    rcases List.mem_cons.mp hv with rfl | hv
    · omega
    · have h := ih hv
      omega

private theorem wireAll_work_on {α : Type} (p : α → PreparedBitRun Bool)
    (field : ℕ) (xs : List α) (cap : ℕ) (h : ∀ a ∈ xs, (p a).2 ≤ cap) :
    (preparedAll p field xs).2 ≤ xs.length * (cap + 3 * field) + field := by
  induction xs with
  | nil => simp [preparedAll]
  | cons a xs ih =>
    have hHead := h a (by simp)
    have hTail := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have hPad := Nat.zero_le (xs.length * (cap + 3 * field))
    simp only [preparedAll, List.length_cons]
    rw [show (xs.length + 1) * (cap + 3 * field) =
      xs.length * (cap + 3 * field) + (cap + 3 * field) by ring]
    split <;> omega

private theorem wireDecodeFields_work (field L : ℕ) (w : GraphWire)
    (ha : w.2.2.1.length = w.1.2.1) (hd : w.2.2.2.length = w.1.2.2)
    (hv : w.2.2.1.all (arcFits w.1.1) = true) (ht : w.2.2.2.all (demandFits w.1.1) = true)
    (hA : w.2.2.1.length ≤ L) (hD : w.2.2.2.length ≤ L) :
    (wireDecodeFields field w ha hd hv ht).2 ≤
      6 * L * (5 * L * field + 8 * field) + 24 * field := by
  have hRead {α : Type} (xs : List α) (h : xs.length ≤ L) (i : Fin xs.length) :
      (wireRead field xs i).2 + 8 * field ≤ 5 * L * field + 8 * field := by
    have hi : i.val + 1 ≤ L := (Nat.succ_le_of_lt i.isLt).trans h
    exact Nat.add_le_add_right ((wireRead_work field xs i).trans (by gcongr)) _
  have hS (c : ℕ) (f : Fin c → ℕ) (hc : c ≤ L)
      (hf : ∀ j, f j ≤ 5 * L * field + 8 * field) :
      (∑ j, f j) ≤ L * (5 * L * field + 8 * field) := by
    calc
      _ ≤ ∑ _j : Fin c, (5 * L * field + 8 * field) := Finset.sum_le_sum (fun j _ => hf j)
      _ = c * (5 * L * field + 8 * field) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hc
  unfold wireDecodeFields
  dsimp only
  calc
    _ ≤ 4 * (L * (5 * L * field + 8 * field)) + 2 * (L * (5 * L * field + 8 * field)) +
          24 * field := by
      gcongr
      · exact hS _ (fun j => (wireRead field w.2.2.1 (Fin.cast ha.symm j)).2 + 8 * field)
          (ha ▸ hA) (fun j => hRead _ hA _)
      · exact hS _ (fun j => (wireRead field w.2.2.2 (Fin.cast hd.symm j)).2 + 8 * field)
          (hd ▸ hD) (fun j => hRead _ hD _)
    _ = _ := by ring

/-- Every header field, list record, counter and address of the wire decoder
fits in padding linear in the encoded input length. -/
def graphWireFieldWork (w : GraphWire) : ℕ := 8 * (len w + 1)

theorem decodeGraphWireWithWork_le (w : GraphWire) :
    (decodeGraphWireWithWork (graphWireFieldWork w) w).2 ≤ 1024 * (len w + 1) ^ 3 := by
  rcases w with ⟨⟨n, m, k⟩, vertices, arcs, demands⟩
  let w : GraphWire := ((n, m, k), vertices, arcs, demands)
  let L := len w
  let f := graphWireFieldWork w
  change (decodeGraphWireWithWork f w).2 ≤ _
  have hFields : len n ≤ L ∧ len m ≤ L ∧ len k ≤ L ∧
      len vertices ≤ L ∧ len arcs ≤ L ∧ len demands ≤ L := by
    unfold L w
    simp only [len_pair]
    omega
  obtain ⟨hn, hm, hk, hv, ha, hd⟩ := hFields
  have hV := (length_le_len vertices).trans hv
  have hA := (length_le_len arcs).trans ha
  have hD := (length_le_len demands).trans hd
  have hSize (a : ℕ) (h : len a ≤ L) : a.size ≤ L := by
    rw [len_nat] at h
    omega
  have hCompare {a b : ℕ} (ha : a.size ≤ L) (hb : b.size ≤ L) :
      (ArithmeticStep.compare a b).bitWork ≤ f := by
    have h : max (a.size + 1) (b.size + 1) ≤ L + 1 := max_le (by omega) (by omega)
    have hf : L + 1 ≤ f := by unfold L f graphWireFieldWork; omega
    simpa [ArithmeticStep.bitWork, ArithmeticStep.width, ArithmeticStep.wordSize] using h.trans hf
  have hHeader {α : Type} (xs : List α) (j : ℕ) (hx : xs.length ≤ L) (hj : len j ≤ L) :
      (wireLength f xs).2 + (ArithmeticStep.compare (wireLength f xs).1 j).bitWork + 6 * f ≤
        (5 * L + 8) * f := by
    rw [wireLength_work, wireLength_result]
    have hc := hCompare ((preparedSize_le xs.length).trans hx) (hSize j hj)
    calc
      _ ≤ (5 * L + 1) * f + f + 6 * f := by gcongr
      _ = _ := by ring
  have hArcs : (preparedAll (wireArcTest f n) f arcs).2 + 4 * f ≤ (19 * L + 5) * f := by
    have hw := wireAll_work_on (wireArcTest f n) f arcs (16 * f) (by
      intro e he
      obtain ⟨u, v, p, q⟩ := e
      have h := (wireLen_element _ he).trans ha
      simp only [len_pair] at h
      have h₁ := hCompare (hSize u (by omega)) (hSize n hn)
      have h₂ := hCompare (hSize v (by omega)) (hSize n hn)
      have h₃ := hCompare (show (0 : ℕ).size ≤ L by simp) (hSize p (by omega))
      have h₄ := hCompare (show (0 : ℕ).size ≤ L by simp) (hSize q (by omega))
      change (ArithmeticStep.compare (0 : ℤ) p).bitWork ≤ f at h₃
      change (ArithmeticStep.compare (0 : ℤ) q).bitWork ≤ f at h₄
      unfold wireArcTest
      dsimp only
      omega)
    have hm := Nat.mul_le_mul_right (16 * f + 3 * f) hA
    calc
      _ ≤ L * (16 * f + 3 * f) + f + 4 * f := by omega
      _ = _ := by ring
  have hDemands : (preparedAll (wireDemandTest f n) f demands).2 + 4 * f ≤ (13 * L + 5) * f := by
    have hw := wireAll_work_on (wireDemandTest f n) f demands (10 * f) (by
      intro d hMem
      obtain ⟨u, v⟩ := d
      have h := (wireLen_element _ hMem).trans hd
      simp only [len_pair] at h
      have h₁ := hCompare (hSize u (by omega)) (hSize n hn)
      have h₂ := hCompare (hSize v (by omega)) (hSize n hn)
      unfold wireDemandTest
      dsimp only
      omega)
    have hm := Nat.mul_le_mul_right (10 * f + 3 * f) hD
    calc
      _ ≤ L * (10 * f + 3 * f) + f + 4 * f := by omega
      _ = _ := by ring
  have h₁ := hHeader vertices n hV hn
  have h₂ := hHeader arcs m hA hm
  have h₃ := hHeader demands k hD hk
  let C := 3 * ((5 * L + 8) * f) + (19 * L + 5) * f + (13 * L + 5) * f +
    (6 * L * (5 * L * f + 8 * f) + 24 * f)
  have hCap : (decodeGraphWireWithWork f w).2 ≤ C := by
    unfold decodeGraphWireWithWork
    dsimp only [w]
    unfold C
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> try omega
    rename_i _hn hArcLen hDemandLen hArcTest hDemandTest
    have h := wireDecodeFields_work f L w
      ((wireLength_result f arcs).symm.trans hArcLen)
      ((wireLength_result f demands).symm.trans hDemandLen)
      ((wireArcs_result f n arcs).symm.trans hArcTest)
      ((wireDemands_result f n demands).symm.trans hDemandTest) hA hD
    dsimp only [w] at h ⊢
    omega
  apply hCap.trans
  change C ≤ 1024 * (L + 1) ^ 3
  unfold C
  have hf : f = 8 * (L + 1) := rfl
  rw [hf]
  have hCube : 0 ≤ L * L * L := Nat.zero_le _
  have hSquare : 0 ≤ L * L := Nat.zero_le _
  nlinarith

private theorem listEncoding_le {α : Type} [Enc α] (xs : List α) (bound : ℕ)
    (hBound : ∀ a ∈ xs, len a ≤ bound) : len xs ≤ xs.length * (bound + 2) + 2 := by
  induction xs with
  | nil => simp [len_nil]
  | cons a xs ih =>
    have hHead := hBound a (by simp)
    have hRest := ih (fun v hv => hBound v (List.mem_cons_of_mem _ hv))
    rw [len_cons, List.length_cons, Nat.succ_mul]
    omega

theorem len_toGraphWire_le : len B.toGraphWire ≤ 64 * (B.explicitInputBits + 1) ^ 2 := by
  let L := B.explicitInputBits
  have hn : n ≤ L := by unfold L explicitInputBits; omega
  have hm : m ≤ L := by unfold L explicitInputBits; omega
  have hk : k ≤ L := by unfold L explicitInputBits; omega
  have hSize (a : ℕ) (h : a ≤ L) : a.size ≤ L := (Nat.size_le.mpr Nat.lt_two_pow_self).trans h
  have hWire (a : ℕ) (h : a.size ≤ L) : len a ≤ 3 * L + 2 := by
    rw [len_nat]
    omega
  have hIndex (i : Fin n) : len i.val ≤ 3 * L + 2 := hWire i.val (hSize i.val (i.isLt.le.trans hn))
  have hHeader : len (n, m, k) ≤ 9 * L + 10 := by
    simp only [len_pair]
    have h₁ := hWire n (hSize n hn)
    have h₂ := hWire m (hSize m hm)
    have h₃ := hWire k (hSize k hk)
    omega
  have hArc : len B.arcRecords ≤ m * (12 * L + 14 + 2) + 2 := by
    have hBound : ∀ a ∈ B.arcRecords, len a ≤ 12 * L + 14 := by
      intro a ha
      obtain ⟨e, rfl⟩ := List.mem_ofFn.mp ha
      have hn' : (B.numerators.get e).size ≤ B.weights.numeratorBits := by
        exact Finset.single_le_sum (fun j _ => Nat.zero_le ((B.numerators.get j).size)) (Finset.mem_univ e)
      have hd' : (B.denominators.get e).size ≤ B.weights.denominatorBits := by
        exact Finset.single_le_sum (fun j _ => Nat.zero_le ((B.denominators.get j).size)) (Finset.mem_univ e)
      have hNum : (B.numerators.get e).size ≤ L := by unfold L explicitInputBits; omega
      have hDen : (B.denominators.get e).size ≤ L := by unfold L explicitInputBits; omega
      simp only [len_pair]
      have h₁ := hIndex (B.tails.get e)
      have h₂ := hIndex (B.heads.get e)
      have h₃ := hWire _ hNum
      have h₄ := hWire _ hDen
      omega
    exact (listEncoding_le _ _ hBound).trans_eq (by rw [show B.arcRecords.length = m from List.length_ofFn])
  have hDemand : len B.demandRecords ≤ k * (6 * L + 6 + 2) + 2 := by
    have hBound : ∀ d ∈ B.demandRecords, len d ≤ 6 * L + 6 := by
      intro d hd
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
      simp only [len_pair]
      have h₁ := hIndex (B.sources.get i)
      have h₂ := hIndex (B.targets.get i)
      omega
    exact (listEncoding_le _ _ hBound).trans_eq (by rw [show B.demandRecords.length = k from List.length_ofFn])
  unfold toGraphWire
  rw [len_pair (n, m, k), len_pair (List.replicate n ()), len_pair B.arcRecords B.demandRecords,
    len_units, List.length_replicate]
  have hArc' := hArc.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) 2)
  have hDemand' := hDemand.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) 2)
  calc
    _ ≤ (9 * L + 10) + (4 * L + 2 +
          ((L * (12 * L + 14 + 2) + 2) + (L * (6 * L + 6 + 2) + 2) + 2) + 2) + 2 :=
      Nat.add_le_add_right (Nat.add_le_add hHeader
        (Nat.add_le_add_right (Nat.add_le_add (by omega)
          (Nat.add_le_add_right (Nat.add_le_add hArc' hDemand') 2)) 2)) 2
    _ ≤ _ := by change _ ≤ 64 * (L + 1) ^ 2; nlinarith

theorem explicitInputBits_le_len_toGraphWire : B.explicitInputBits ≤ len B.toGraphWire := by
  have hArc : m + B.weights.numeratorBits + B.weights.denominatorBits ≤ len B.arcRecords := by
    unfold arcRecords
    rw [len_list, List.map_ofFn, List.sum_ofFn]
    change m + (∑ e : Fin m, (B.numerators.get e).size) + (∑ e : Fin m, (B.denominators.get e).size) ≤ _
    calc
      _ = ∑ e : Fin m, (1 + (B.numerators.get e).size + (B.denominators.get e).size) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
          Nat.cast_id, mul_one]
      _ ≤ ∑ e : Fin m,
          (len ((B.tails.get e).val, (B.heads.get e).val, B.numerators.get e, B.denominators.get e) + 2) := by
        apply Finset.sum_le_sum
        intro e _
        simp only [len_pair, len_nat]
        omega
      _ ≤ _ := Nat.le_add_right _ _
  have hDemand : k ≤ len B.demandRecords := by
    simpa only [demandRecords, List.length_ofFn] using length_le_len B.demandRecords
  unfold toGraphWire explicitInputBits
  rw [len_pair (n, m, k), len_pair (List.replicate n ()), len_pair B.arcRecords B.demandRecords,
    len_units, List.length_replicate]
  omega

abbrev WitnessWire := List (List (ℕ × ℕ))
abbrev ResultWire := Bool × Option WitnessWire

def witnessWire (paths : Vector (List (Fin m × Fin n)) k) : WitnessWire :=
  paths.toList.map fun path => path.map fun step => (step.1.val, step.2.val)

def runSparseWire (M : Sparse.CountingMachine) (w : GraphWire) : Option ResultWire :=
  (fromGraphWire w).map fun input =>
    let result := input.runSparse M
    (result.1, result.2.map witnessWire)

theorem runSparseWire_toGraphWire (M : Sparse.CountingMachine) :
    runSparseWire M B.toGraphWire =
      some ((B.runSparse M).1, (B.runSparse M).2.map witnessWire) := by
  rw [runSparseWire, B.fromGraphWire_toGraphWire]
  rfl

example : Enc GraphWire := inferInstance
example : Enc (Option ResultWire) := inferInstance

end DSPP.Logarithmic.Preprocess.IndexedBinaryInput
