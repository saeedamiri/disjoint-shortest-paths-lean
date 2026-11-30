import DSPP.Logarithmic.ArithmeticTrace
import DSPP.Logarithmic.TraceBounds

namespace DSPP.Logarithmic.Preprocess

open ArithmeticStep

variable {V : Type*} {n k : Nat}

/-- Fetch two entries of the materialized coordinate array and take the
absolute difference. Reading the center vector and indexing the prepared
array are included in the fixed field accesses. -/
private def deviationWithWork (P : Prepared n k) (index : V ≃ Fin n) (field : Nat)
    (center : Fin k → V) (v : V) (j : Fin k) : ℤ × Nat :=
  let a := P.coordinate (index v) j
  let b := P.coordinate (index (center j)) j
  let d := a - b
  (|d|, 7 * field + (ArithmeticStep.subtract a b d).bitWork + wordSize d)

/-- The membership interpreter reads the very same materialized
coordinates as the prepared solver. Integer comparisons and absolute
differences are charged at their operand widths. -/
def cellQueryWithWork (P : Prepared n k) (index : V ≃ Fin n) (field : Nat) :
    CellQuery V k → Bool × Nat
  | .coordinate j u v =>
    let a := P.coordinate (index u) j
    let b := P.coordinate (index v) j
    (decide (a ≤ b), 6 * field + (ArithmeticStep.compare a b).bitWork)
  | .deviation center v j r =>
    let a := deviationWithWork P index field center v j
    let b := r.elim (0, 0) fun (w, l) => deviationWithWork P index field center w l
    (decide (a.1 ≤ b.1), field + a.2 + b.2 + (ArithmeticStep.compare a.1 b.1).bitWork)

theorem cellQueryWithWork_result [Fintype V] [DecidableEq V] (P : Prepared n k) (index : V ≃ Fin n)
    (field : Nat) (q : CellQuery V k) :
    (cellQueryWithWork P index field q).1 = q.answer (preparedCellTests P index) := by
  cases q with
  | coordinate => rfl
  | deviation center v j r =>
    cases r <;> rfl

private theorem subtraction_width (a b : ℤ) {bits : Nat}
    (ha : a.natAbs.size ≤ bits) (hb : b.natAbs.size ≤ bits) :
    (a - b).natAbs.size ≤ bits + 1 := by
  rw [Nat.size_le, pow_succ, Nat.mul_two]
  exact (Int.natAbs_sub_le ..).trans_lt (Nat.add_lt_add (Nat.size_le.mp ha) (Nat.size_le.mp hb))

theorem cellQueryWithWork_work (P : Prepared n k) (index : V ≃ Fin n)
    (field bits : Nat) (h : ∀ v j, (P.coordinate v j).natAbs.size ≤ bits)
    (q : CellQuery V k) :
    (cellQueryWithWork P index field q).2 ≤ 15 * field + 5 * (bits + 2) := by
  have hw (c : Fin k → V) (w : V) (l : Fin k) :
      wordSize (deviationWithWork P index field c w l).1 ≤ bits + 2 ∧
        (deviationWithWork P index field c w l).2 ≤ 7 * field + 2 * (bits + 2) := by
    let a := P.coordinate (index w) l
    let b := P.coordinate (index (c l)) l
    have ha : a.natAbs.size ≤ bits := h (index w) l
    have hb : b.natAbs.size ≤ bits := h (index (c l)) l
    have hd := subtraction_width a b ha hb
    have hd' : wordSize (a - b) ≤ bits + 2 := by unfold wordSize; omega
    constructor
    · change wordSize |a - b| ≤ bits + 2
      simpa only [wordSize, Int.natAbs_abs] using hd'
    · change 7 * field + (ArithmeticStep.subtract a b (a - b)).bitWork +
        wordSize (a - b) ≤ _
      have hstep : (ArithmeticStep.subtract a b (a - b)).bitWork ≤ bits + 2 := by
        simp only [bitWork, width, max_le_iff, wordSize]
        exact ⟨by omega, by omega, by omega⟩
      omega
  cases q with
  | coordinate j u v =>
    have hu := h (index u) j
    have hv := h (index v) j
    simp only [cellQueryWithWork, bitWork, width, wordSize]
    omega
  | deviation c v j r =>
    obtain ⟨ha, ha'⟩ := hw c v j
    cases r with
    | none =>
      simp only [cellQueryWithWork, Option.elim_none, bitWork, width]
      have hzero : wordSize 0 = 1 := rfl
      omega
    | some p =>
      obtain ⟨hb, hb'⟩ := hw c p.1 p.2
      simp only [cellQueryWithWork, Option.elim_some, bitWork, width]
      omega

end DSPP.Logarithmic.Preprocess
