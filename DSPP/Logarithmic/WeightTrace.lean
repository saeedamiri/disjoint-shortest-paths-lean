import DSPP.Logarithmic.ArithmeticTrace

namespace DSPP.Logarithmic.Preprocess

open DirectedInput

/-! Indexed word work charges each field load, store, copy, and tag test a
fixed number of bits for the index or address and the padded field itself.
Numbers use the separate arithmetic instructions with their actual widths. -/

variable {E : Type*} {n k : Nat}

private def arithmeticWork (xs : List ArithmeticStep) : Nat :=
  (xs.map ArithmeticStep.bitWork).sum

/-- Instructions for a call to the actual weight closure. A diagonal query
stops before reading the labels. At an occupied off-diagonal slot the scale
operation executes again. `access` charges a fixed-width word access or copy. -/
def weightTrace (B : BinaryWeights E) (denom : Nat) (labels : ArcScan.Table (Arc E k) n)
    (access : Nat) (u v : Fin n) : Option Nat × Nat :=
  let diagonal := ArithmeticStep.compare u.val v.val
  if u = v then (none, diagonal.bitWork + access)
  else
    let address := arcIndexArithmetic u v
    let front := diagonal.bitWork + arithmeticWork address.2 + 3 * access
    match ArcScan.get labels (finProdFinEquiv (u, v)) with
    | none => (none, front)
    | some e =>
      let scale := scaleArithmetic B denom e
      let fields := match e with | .inl _ => 2 | .inr _ => 0
      (some scale.1, front + arithmeticWork scale.2 + (fields + 1) * access)

theorem weightTrace_result (B : BinaryWeights E) (denom : Nat)
    (labels : ArcScan.Table (Arc E k) n) (access : Nat) (u v : Fin n) :
    (weightTrace B denom labels access u v).1 = looplessWeights labels (augmentedNatWeight B denom) u v := by
  by_cases h : u = v
  · simp [weightTrace, looplessWeights, h]
  · cases hlabel : ArcScan.get labels (finProdFinEquiv (u, v)) <;>
      simp [weightTrace, looplessWeights, h, hlabel, scaleArithmetic_result]

private theorem compareIndex_le (u v : Fin n) :
    (ArithmeticStep.compare u.val v.val).bitWork ≤ n.size + 1 := by
  have hu := Nat.size_le_size u.isLt.le
  have hv := Nat.size_le_size v.isLt.le
  simp only [ArithmeticStep.bitWork, ArithmeticStep.width, ArithmeticStep.wordSize,
    Int.natAbs_natCast, max_le_iff]
  omega

theorem weightTrace_work [Fintype E] (B : BinaryWeights E)
    (labels : ArcScan.Table (Arc E k) n) (access : Nat) (u v : Fin n) :
    (weightTrace B B.denominatorProduct labels access u v).2 ≤
      n.size + 1 + 2 * ((n * n).size + 1) ^ 2 +
        2 * (B.numeratorBits + B.denominatorBits + 2) ^ 2 + 6 * access := by
  have hc := compareIndex_le u v
  have ha := arcIndexArithmetic_bitWork u v
  unfold weightTrace
  dsimp only
  split
  · omega
  · split
    · dsimp only [arithmeticWork]
      omega
    · rename_i e he
      have hs := scaleArithmetic_bitWork B e
      cases e <;> simp only [arithmeticWork] <;> omega

end DSPP.Logarithmic.Preprocess
