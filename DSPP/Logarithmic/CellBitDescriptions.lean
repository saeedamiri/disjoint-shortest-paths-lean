import DSPP.Logarithmic.IndexedRecordTrace

namespace DSPP.Logarithmic.CellEnumeration

private theorem product_length {α β : Type*} (xs : List α) (ys : List β) :
    (xs.product ys).length = xs.length * ys.length := List.length_product xs ys

open Lean in
local macro "solverVectors" : term =>
  pure (mkIdent (mkPrivateNameCore `DSPP.Logarithmic.Solver
    `DSPP.Logarithmic.CellEnumeration.vectors))

private def vectorVisits {V : Type*} (xs : List V) :
    (k : Nat) → List (Fin k → V) × Nat
  | 0 => ([Fin.elim0], 1)
  | k + 1 =>
    let tail := vectorVisits xs k
    let layer := (xs.product tail.1).map fun (x, f) => Fin.cons x f
    (layer, tail.2 + layer.length + xs.length + 1)

private def permVisits {V : Type*} [DecidableEq V] :
    List V → List (Equiv.Perm V) × Nat
  | [] => ([Equiv.refl V], 1)
  | a :: xs =>
    let tail := permVisits xs
    let transposed := xs.flatMap fun b => tail.1.map fun f => Equiv.swap a b * f
    let next := tail.1 ++ transposed
    (next, tail.2 + next.length + xs.length + 1)

private theorem permVisits_result {V : Type*} [DecidableEq V] (xs : List V) :
    (permVisits xs).1 = permsOfList xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [permVisits, permsOfList, ih]

variable {V : Type*}

/-- Visit the same Cartesian batches as the description generator, sharing
each vector suffix and permutation tail. The count includes the records in
the intermediate batches even when the final description has no composite. -/
def descriptionsWithVisits (vertices : List V) (k : Nat) : List (CellIndex V k) × Nat :=
  let options : List (Option V) := none :: vertices.map some
  let bounds := vectorVisits options k
  let box := bounds.1.product bounds.1
  let cuts : List (CutIndex V k) := none :: (vertices.product (List.finRange k)).map some
  let cutOptions := (none : Option (CutIndex V k)) :: cuts.map some
  let band := cutOptions.product cutOptions
  let signed := List.finRange (2 * k + 1)
  let intervals := signed.product signed
  let perm := permVisits (List.finRange k)
  let code := perm.1.product intervals
  let radCode := cuts.product code
  let clipped := band.product radCode
  let center := vectorVisits vertices k
  let composite := center.1.product clipped
  let final := box.product ((none : Option (CompositeIndex V k)) :: composite.map some)
  (final, options.length + bounds.2 + box.length + cuts.length + cutOptions.length +
    band.length + signed.length + intervals.length + perm.2 + code.length +
    radCode.length + clipped.length + center.2 + composite.length + final.length)

private theorem vectorVisits_result (xs : List V) (k : Nat) :
    (vectorVisits xs k).1 = solverVectors xs k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((xs.product (vectorVisits xs k).1).map fun (x, f) => @Fin.cons k (fun _ => V) x f) =
      (xs.product (solverVectors xs k)).map
        (fun (x, f) => @Fin.cons k (fun _ => V) x f)
    rw [ih]

theorem descriptionsWithVisits_result (vertices : List V) (k : Nat) :
    (descriptionsWithVisits vertices k).1 = descriptions vertices k := by
  simp only [descriptionsWithVisits, descriptions, vectorVisits_result, permVisits_result]
  rfl

private theorem vectorVisits_work (xs : List V) (hxs : 1 ≤ xs.length) (k : Nat) :
    1 ≤ (vectorVisits xs k).1.length ∧
      (vectorVisits xs k).2 ≤ (k + 1) * ((vectorVisits xs k).1.length + xs.length + 1) := by
  induction k with
  | zero => simp [vectorVisits]
  | succ k ih =>
    simp only [vectorVisits, List.length_map, product_length]
    have hlen := Nat.le_mul_of_pos_left (vectorVisits xs k).1.length (by omega : 0 < xs.length)
    have hmul := Nat.mul_le_mul_left (k + 1)
      (Nat.add_le_add_right (Nat.add_le_add_right hlen xs.length) 1)
    constructor
    · omega
    · rw [Nat.succ_mul]
      omega

private theorem permVisits_work {α : Type*} [DecidableEq α] (xs : List α) :
    (permVisits xs).2 ≤ (xs.length + 1) * ((permVisits xs).1.length + xs.length + 1) := by
  induction xs with
  | nil => simp [permVisits]
  | cons a xs ih =>
    simp only [permVisits, List.length_cons, List.length_append]
    have hmul := Nat.mul_le_mul_left (xs.length + 1) (show (permVisits xs).1.length + xs.length + 1 ≤
      ((permVisits xs).1.length + (xs.flatMap fun b =>
        (permVisits xs).1.map fun f => Equiv.swap a b * f).length) + (xs.length + 1) + 1 by omega)
    rw [Nat.succ_mul]
    omega

theorem descriptionsWithVisits_work (vs : List V) (hvs : 1 ≤ vs.length) (k : Nat) :
    (descriptionsWithVisits vs k).2 ≤
      (20 * (k + 1) * (vs.length + k + 2)) * (descriptions vs k).length := by
  let o : List (Option V) := none :: vs.map some
  let b := (vectorVisits o k).1.length
  let c := (vectorVisits vs k).1.length
  let perm := (permVisits (List.finRange k)).1.length
  let signed := 2 * k + 1
  let cuts := vs.length * k + 1
  let code := perm * (signed * signed)
  let r := cuts * code
  let bc := (cuts + 1) * (cuts + 1)
  let clipped := bc * r
  let comp := c * clipped
  let total := (b * b) * (comp + 1)
  have ho : o.length = vs.length + 1 := by simp [o]
  obtain ⟨hb, hbw⟩ := vectorVisits_work o (by omega) k
  obtain ⟨hc, hcw⟩ := vectorVisits_work vs hvs k
  have hpw := permVisits_work (List.finRange k)
  simp only [List.length_finRange] at hpw
  have hp : 1 ≤ perm := by
    simp only [perm, permVisits_result, length_permsOfList, List.length_finRange]
    exact Nat.factorial_pos _
  have hs : 1 ≤ signed := by dsimp [signed]; omega
  have hcut : 1 ≤ cuts := by dsimp [cuts]; omega
  have hco : 1 ≤ code := Nat.mul_pos hp (Nat.mul_pos hs hs)
  have hrad : 1 ≤ r := Nat.mul_pos hcut hco
  have hband : 1 ≤ bc := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hcl : 1 ≤ clipped := Nat.mul_pos hband hrad
  have hcomp : 1 ≤ comp := Nat.mul_pos hc hcl
  have hbox : 1 ≤ b * b := Nat.mul_pos hb hb
  have ht : 1 ≤ total := Nat.mul_pos hbox (Nat.succ_pos _)
  have hh : comp ≤ total := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hbox)
  have hh' : b * b ≤ total := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hBounds : b ≤ total := (Nat.le_mul_of_pos_left _ hb).trans hh'
  have hCenter : c ≤ total := (Nat.le_mul_of_pos_right _ hcl).trans hh
  have hClipped : clipped ≤ total := (Nat.le_mul_of_pos_left _ hc).trans hh
  have hRadCode : r ≤ total := (Nat.le_mul_of_pos_left _ hband).trans hClipped
  have hBand : bc ≤ total := (Nat.le_mul_of_pos_right _ hrad).trans hClipped
  have hCode : code ≤ total := (Nat.le_mul_of_pos_left _ hcut).trans hRadCode
  have hPerm : perm ≤ total := (Nat.le_mul_of_pos_right _ (Nat.mul_pos hs hs)).trans hCode
  have hInterval : signed * signed ≤ total := (Nat.le_mul_of_pos_left _ hp).trans hCode
  have hSigned : signed ≤ total := (Nat.le_mul_of_pos_left _ hs).trans hInterval
  have hCutOptions : cuts + 1 ≤ total := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hBand
  have hCut : cuts ≤ total := (Nat.le_succ _).trans hCutOptions
  rw [← descriptionsWithVisits_result]
  unfold descriptionsWithVisits
  simp only [List.length_cons, List.length_map, product_length, List.length_finRange]
  change vs.length + 1 + (vectorVisits o k).2 + b * b + cuts + (cuts + 1) +
    bc + signed + signed * signed + (permVisits (List.finRange k)).2 + code + r + clipped +
    (vectorVisits vs k).2 + comp + total ≤ _ * total
  let f := vs.length + k + 2
  have ho' : o.length ≤ f * total := (show o.length ≤ f by omega).trans
    (Nat.le_mul_of_pos_right _ ht)
  have hsmall {t j : Nat} (h : t ≤ total) (hj : j + 1 ≤ f) :
      (k + 1) * (t + j + 1) ≤ 2 * ((k + 1) * (f * total)) := by
    calc
      _ ≤ (k + 1) * (total + f) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ (k + 1) * (f * total + f * total) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_mul_of_pos_left _ (by dsimp [f]; omega))
          (Nat.le_mul_of_pos_right _ ht))
      _ = _ := by ring
  have hv := hbw.trans (hsmall hBounds (by dsimp [f]; omega))
  have hc' := hcw.trans (hsmall hCenter (by dsimp [f]; omega))
  have hp' := hpw.trans (hsmall hPerm (by dsimp [f]; omega))
  have hw : total ≤ (k + 1) * (f * total) := by
    exact (Nat.le_mul_of_pos_left _ (by dsimp [f]; omega)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
  have hw' : f * total ≤ (k + 1) * (f * total) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
  change _ ≤ (20 * (k + 1) * f) * total
  rw [show (20 * (k + 1) * f) * total = 20 * ((k + 1) * (f * total)) by ring]
  omega

end DSPP.Logarithmic.CellEnumeration
