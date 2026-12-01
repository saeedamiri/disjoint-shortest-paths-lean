import DSPP.Sparse.SolverRationalCache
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
            some {
              tails := Vector.ofFn fun e => ⟨(arc e).1, (hArc e).1⟩
              heads := Vector.ofFn fun e => ⟨(arc e).2.1, (hArc e).2.1⟩
              sources := Vector.ofFn fun i => ⟨(demand i).1, (hDemand i).1⟩
              targets := Vector.ofFn fun i => ⟨(demand i).2, (hDemand i).2⟩
              numerators := Vector.ofFn fun e => (arc e).2.2.1
              denominators := Vector.ofFn fun e => (arc e).2.2.2
              numerator_pos := by intro e; simpa only [Vector.get_ofFn] using (hArc e).2.2.1
              denominator_pos := by intro e; simpa only [Vector.get_ofFn] using (hArc e).2.2.2 }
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
  simp [arcRecords, demandRecords, readAt_ofFn, Vector.get]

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
