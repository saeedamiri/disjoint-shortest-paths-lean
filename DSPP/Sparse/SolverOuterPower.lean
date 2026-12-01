import DSPP.Sparse.SolverOuterComposition
import DSPP.Sparse.SolverStructuralPower

namespace DSPP.Sparse.EncodedTable

open Structural

private theorem basePower (N a b : ℕ) (h : a ≤ b) : N ^ a ≤ (N + 2) ^ b :=
  (Nat.pow_le_pow_left (Nat.le_add_right _ _) _).trans (Nat.pow_le_pow_right (by omega) h)

private theorem quartic_bound (N a b c d e : ℕ) :
    a * N ^ 4 + b * N ^ 3 + c * N ^ 2 + d * N + e ≤
      (a + b + c + d + e) * (N + 2) ^ 4 := by
  have h4 := basePower N 4 4 le_rfl
  have h3 := basePower N 3 4 (by decide)
  have h2 := basePower N 2 4 (by decide)
  have h1 := basePower N 1 4 (by decide)
  have h0 := basePower N 0 4 (by decide)
  simp only [pow_one, pow_zero] at h1 h0
  calc
    _ ≤ a * (N + 2) ^ 4 + b * (N + 2) ^ 4 + c * (N + 2) ^ 4 + d * (N + 2) ^ 4 + e * (N + 2) ^ 4 := by
      calc
        _ ≤ a * (N + 2) ^ 4 + b * (N + 2) ^ 4 + c * (N + 2) ^ 4 + d * (N + 2) ^ 4 + e * 1 := by
          rw [Nat.mul_one]
          gcongr
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ h0) _
    _ = _ := by ring

theorem listedChildrenBudget_power (f N a : ℕ) :
    listedChildrenBudget f N a ≤ listedChildrenBudget 1 1 a * f * (N + 2) ^ 4 := by
  let c := 8 * (a + 1) ^ 2 + 4 * a + 37
  let d := 46 * (a + 1) ^ 2 + 7 * a + 34
  let e := 28 * (a + 1) ^ 2 + 18
  have he (f N : ℕ) : listedChildrenBudget f N a =
      f * (8 * N ^ 4 + 26 * N ^ 3 + c * N ^ 2 + d * N + e) := by
    unfold listedChildrenBudget childSortBudget maskCmpBudget maskKeyBudget c d e
    ring
  rw [he, he (1 : ℕ) 1]
  simp only [one_pow, Nat.mul_one, Nat.one_mul]
  exact (Nat.mul_le_mul_left f (quartic_bound N 8 26 c d e)).trans_eq (by ring)

theorem replayOuterBudget_power (f N k w s B : ℕ) :
    replayOuterBudget f N k w s B ≤ B + replayOuterBudget 1 1 k w s 0 * f * (N + 2) ^ 4 := by
  let a := 2 * k + 1
  let x := max (2 * w) s
  let c := replayChainCount w x
  let C := 8 * (a + 1) ^ 2 + 4 * a + 37 + 8 * a * c
  let D := 46 * (a + 1) ^ 2 + 7 * a + 34 + 18 * a * c
  let E := 28 * (a + 1) ^ 2 + 18 +
    a * (w * (34 * x + 21) + 8 * c + 14 * (c + 1) ^ 2 + 21) +
    w * (29 * x + 22 + (x + 1) * (15 * a + 13 * w + 26)) + 16
  have he (f N B : ℕ) : replayOuterBudget f N k w s B =
      B + f * (8 * N ^ 4 + 26 * N ^ 3 + C * N ^ 2 + D * N + E) := by
    unfold replayOuterBudget listedChildrenBudget childSortBudget maskCmpBudget maskKeyBudget
      replayChildKeyBudget replayChainBudget replayConcatBudget replayReadBudget C D E a x c replayChainCount
    ring
  rw [he, he 1 1 0]
  simp only [one_pow, Nat.mul_one, Nat.one_mul, Nat.zero_add]
  exact Nat.add_le_add_left ((Nat.mul_le_mul_left f (quartic_bound N 8 26 C D E)).trans_eq (by ring)) B

private theorem rootLookupBudget_power (f N k : ℕ) :
    rootLookupBudget f N k ≤ rootLookupBudget 1 1 k * f * (N + 2) ^ 4 := by
  let C := 32 * (k + 1) + 4 + k * (11 * k + 7) + 8 * k
  let D := 64 * (k + 1) + 28
  let E := 32 * (k + 1) + 30 * k + 33
  have he (f N : ℕ) : rootLookupBudget f N k =
      f * (0 * N ^ 4 + 0 * N ^ 3 + C * N ^ 2 + D * N + E) := by
    unfold rootLookupBudget keyBudget alphabetWork C D E
    ring
  rw [he, he 1 1]
  simp only [one_pow, Nat.mul_one, Nat.one_mul]
  exact (Nat.mul_le_mul_left f (quartic_bound N 0 0 C D E)).trans_eq (by ring)

theorem codeBuildBudget_power (f N c : ℕ) :
    codeBuildBudget f N c ≤ codeBuildBudget 1 1 c * f * (N + 2) ^ 4 := by
  let C := 18 + 5 * c
  let E := 10 * c ^ 2 + 26 * c + 19
  have he (f N : ℕ) : codeBuildBudget f N c =
      f * (0 * N ^ 4 + 0 * N ^ 3 + C * N ^ 2 + 11 * N + E) := by
    unfold codeBuildBudget EncodedTable.productBudget C E
    ring
  rw [he, he 1 1]
  simp only [one_pow, Nat.mul_one, Nat.one_mul]
  exact (Nat.mul_le_mul_left f (quartic_bound N 0 0 C 11 E)).trans_eq (by ring)

def joinProbeCoefficient (k w s : ℕ) : ℕ :=
  choosePatternBudget 1 1 k w s 0 + 4

theorem choosePatternBudget_power (f N k w s B : ℕ) (hf : 1 ≤ f) :
    choosePatternBudget f N k w s B ≤
      choosePatternBudget 1 1 k w s 0 * f * (N + 2) ^ 4 * (B + 1) := by
  let a := 2 * k + 1
  let R := patternSlots k w s
  let X := (N + 2) ^ 4
  let E := productBudget 1 a a + productBudget 1 w (a ^ 2) +
    16 * ((max (2 * w) s + 1) * R + max (2 * w) s * (w * a ^ 2)) + 8 * R + 16
  have he (f N B : ℕ) : choosePatternBudget f N k w s B =
      listedChildrenBudget f N a + f * E + R * (B + 1) := by
    unfold choosePatternBudget E a R productBudget
    ring
  have hC := listedChildrenBudget_power f N a
  have hX : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  let P := f * X * (B + 1)
  have hP (v : ℕ) : v * f * X ≤ v * P := by
    calc
      _ ≤ (v * f * X) * (B + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ = _ := by unfold P; ring
  have hE : f * E ≤ E * P := by
    calc
      _ = E * f := Nat.mul_comm ..
      _ ≤ E * f * X := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ _ := hP E
  have hR : R * (B + 1) ≤ R * P := by
    apply Nat.mul_le_mul_left
    unfold P
    have hmul := Nat.mul_le_mul hf hX
    simpa only [one_mul] using Nat.mul_le_mul_right (B + 1) hmul
  rw [he, he 1 1 0]
  simp only [Nat.one_mul, Nat.zero_add, Nat.mul_one]
  calc
    _ ≤ listedChildrenBudget 1 1 a * P + E * P + R * P :=
      Nat.add_le_add (Nat.add_le_add (hC.trans (hP _)) hE) hR
    _ = _ := by unfold P X; ring

theorem measuredTryJoinBudget_power (f N k w s B : ℕ) (hf : 1 ≤ f) :
    measuredTryJoinBudget f N k w s B ≤
      joinProbeCoefficient k w s * f * (N + 2) ^ 4 * (B + 1) := by
  let X := (N + 2) ^ 4
  have hX : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hPad : 4 * f ≤ 4 * f * X * (B + 1) := by
    exact (Nat.le_mul_of_pos_right _ (by omega : 0 < X)).trans (Nat.le_mul_of_pos_right _ (by omega))
  unfold measuredTryJoinBudget joinProbeCoefficient
  exact (Nat.add_le_add (choosePatternBudget_power f N k w s B hf) hPad).trans_eq (by unfold X; ring)

def traceProbeCoefficient (k w s : ℕ) : ℕ :=
  choosePatternBudget 1 1 k w s 0 + (max (2 * w) s + 1) + codeBuildBudget 1 1 (max (2 * w) s) + 12

theorem measuredTraceJoinBudget_power (f N k w s B : ℕ) (hf : 1 ≤ f) :
    measuredTraceJoinBudget f N k w s B ((N ^ 2 * max (2 * w) s + 1) * (B + 1)) ≤
      traceProbeCoefficient k w s * f * (N + 2) ^ 4 * (B + 1) := by
  let X := (N + 2) ^ 4
  let c := max (2 * w) s
  have hX : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hP : N ^ 2 * c + 1 ≤ (c + 1) * f * X := by
    calc
      _ ≤ X * c + X := Nat.add_le_add (Nat.mul_le_mul_right _ (basePower N 2 4 (by decide))) hX
      _ = (c + 1) * X := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (c + 1) hf)
  have hCode : codeBuildBudget f N c ≤ codeBuildBudget 1 1 c * f * X * (B + 1) :=
    (codeBuildBudget_power f N c).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hPad : 12 * f ≤ 12 * f * X * (B + 1) := by
    exact (Nat.le_mul_of_pos_right _ (by omega : 0 < X)).trans (Nat.le_mul_of_pos_right _ (by omega))
  unfold measuredTraceJoinBudget traceProbeCoefficient
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (choosePatternBudget_power f N k w s B hf)
    (Nat.mul_le_mul_right _ hP)) hCode) hPad).trans_eq (by unfold X c; ring)

private theorem validEndpointBudget_power (f N w : ℕ) :
    validEndpointBudget f N w ≤ validEndpointBudget 1 1 w * f * (N + 2) ^ 4 := by
  let d := 8 * w
  let e := 39 * w + (2 * w + 1) ^ 2 * 7 + 8
  have he (f N : ℕ) : validEndpointBudget f N w =
      f * (0 * N ^ 4 + 0 * N ^ 3 + 0 * N ^ 2 + d * N + e) := by
    unfold validEndpointBudget d e
    ring
  rw [he, he 1 1]
  simp only [one_pow, Nat.mul_one, Nat.one_mul]
  exact (Nat.mul_le_mul_left f (quartic_bound N 0 0 0 d e)).trans_eq (by ring)

def entryProbeCoefficient (k w s : ℕ) : ℕ :=
  validEndpointBudget 1 1 w + (6 * w + 1) + (4 + k.factorial) * (25 + joinProbeCoefficient k w s) + 16

theorem entryBudget_power (f N k w s B : ℕ) (hf : 1 ≤ f) :
    entryBudget f N k w (measuredTryJoinBudget f N k w s B) ≤
      entryProbeCoefficient k w s * f * (N + 2) ^ (8 * k + 4) * (B + 1) := by
  let X := N + 2
  let J := joinProbeCoefficient k w s
  let C := 4 + k.factorial
  let P := f * X ^ (8 * k + 4) * (B + 1)
  have hX : 0 < X := by unfold X; omega
  have hpow : X ^ 4 ≤ X ^ (8 * k + 4) := Nat.pow_le_pow_right hX (by omega)
  have hOne4 : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ hX
  have hN : N + 1 ≤ X ^ 4 :=
    (show N + 1 ≤ X by unfold X; omega).trans
      (by simpa only [pow_one] using Nat.pow_le_pow_right hX (by decide : 1 ≤ 4))
  have hVisit : 8 * f * (N + 1) + 8 * f + 1 ≤ 25 * f * X ^ 4 * (B + 1) := by
    have h₁ := Nat.mul_le_mul_left (8 * f) hN
    have h₂ : 8 * f ≤ 8 * f * X ^ 4 := Nat.le_mul_of_pos_right _ (by omega)
    have h₃ : 1 ≤ f * X ^ 4 := by simpa only [one_mul] using Nat.mul_le_mul hf hOne4
    calc
      _ ≤ 8 * f * X ^ 4 + 8 * f * X ^ 4 + f * X ^ 4 := Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃
      _ = 17 * f * X ^ 4 := by ring
      _ ≤ 25 * f * X ^ 4 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 17 ≤ 25))
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  have hJoin := measuredTryJoinBudget_power f N k w s B hf
  have hSplit : chooseSplitBudget f N k (measuredTryJoinBudget f N k w s B) ≤
      (C * (25 + J)) * P + 4 * f := by
    unfold chooseSplitBudget
    apply Nat.add_le_add_right
    calc
      _ ≤ (C * X ^ (8 * k)) * ((25 + J) * f * X ^ 4 * (B + 1)) := by
        apply Nat.mul_le_mul (splitSlots_le N k)
        change measuredTryJoinBudget f N k w s B ≤ J * f * X ^ 4 * (B + 1) at hJoin
        calc
          _ = (8 * f * (N + 1) + 8 * f + 1) + measuredTryJoinBudget f N k w s B := by ring
          _ ≤ 25 * f * X ^ 4 * (B + 1) + J * f * X ^ 4 * (B + 1) := Nat.add_le_add hVisit hJoin
          _ = _ := by ring
      _ = _ := by unfold P; rw [pow_add]; ring
  have he (A : ℕ) : A * f * X ^ 4 ≤ A * P :=
    (Nat.mul_le_mul_left _ hpow).trans <|
      (Nat.le_mul_of_pos_right _ (by omega : 0 < B + 1)).trans_eq (by unfold P; ring)
  have hLow (A : ℕ) : A * f ≤ A * P :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < X ^ 4)).trans (he A)
  have hEnd := (validEndpointBudget_power f N w).trans (he _)
  have hs : w * (6 * f) + f ≤ (6 * w + 1) * P :=
    (show w * (6 * f) + f = (6 * w + 1) * f by ring).le.trans (hLow _)
  unfold entryBudget entryProbeCoefficient
  calc
    _ ≤ validEndpointBudget 1 1 w * P + (6 * w + 1) * P + (C * (25 + J) * P + 4 * f) + 12 * f :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hEnd hs) hSplit) _
    _ ≤ validEndpointBudget 1 1 w * P + (6 * w + 1) * P + C * (25 + J) * P + 16 * P := by
      have h := hLow 16
      omega
    _ = _ := by unfold C J P; ring

def replayRowProbeCoefficient (k w : ℕ) : ℕ :=
  14 * (w + 1) ^ 2 + 22 * (w + k) ^ 2 + 10 * (w + k) + 15

theorem replayRowProbeBudget_power (f N k w entry : ℕ) :
    replayRowProbeBudget f N k w entry ≤ entry + replayRowProbeCoefficient k w * f * (N + 2) ^ 4 := by
  let X := N + 2
  let q := w + k
  let span := max w (k * N * N)
  have hX : 0 < X := by unfold X; omega
  have h4 : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ hX
  have h2 : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ hX
  have hSpan : span ≤ q * X ^ 2 := by
    unfold span q
    rw [Nat.add_mul]
    apply max_le
    · exact (Nat.le_mul_of_pos_right _ (by omega : 0 < X ^ 2)).trans (Nat.le_add_right _ _)
    · refine le_trans ?_ (Nat.le_add_left _ _)
      rw [mul_assoc, ← pow_two]
      exact Nat.mul_le_mul_left _ (basePower N 2 2 le_rfl)
  have hCompare : 2 * span * (span * (11 * f) + 5 * f) ≤ (22 * q ^ 2 + 10 * q) * f * X ^ 4 := by
    calc
      _ = f * (22 * span * span + 10 * span) := by ring
      _ ≤ f * (22 * (q * X ^ 2) * (q * X ^ 2) + 10 * (q * X ^ 4)) := by
        have hSpan4 := hSpan.trans (Nat.mul_le_mul_left q (Nat.pow_le_pow_right hX (by decide : 2 ≤ 4)))
        gcongr
      _ = _ := by rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]; ring
  unfold replayRowProbeBudget replayRowProbeCoefficient
  change ((w + 1) ^ 2 * (14 * f) + 3 * f) +
    (2 * span * (span * (11 * f) + 5 * f) + 3 * f) + entry + 9 * f ≤ _
  calc
    _ = entry + 2 * span * (span * (11 * f) + 5 * f) + (14 * (w + 1) ^ 2 + 15) * f := by ring
    _ ≤ entry + (22 * q ^ 2 + 10 * q) * f * X ^ 4 + (14 * (w + 1) ^ 2 + 15) * f * X ^ 4 :=
      Nat.add_le_add (Nat.add_le_add_left hCompare _) (Nat.le_mul_of_pos_right _ (by omega))
    _ = _ := by unfold q X; ring

private theorem baseParts_le_stage (f N k w : ℕ) :
    orderedSplitsBudget f N k + demandListsBudget f N k w ≤ stagesBudget f N k w (N + 1) 0 := by
  have hCells : 1 ≤ rowSlots N k 0 := by
    change 0 < rowSlots N k 0
    unfold rowSlots
    positivity
  have hRow : orderedSplitsBudget f N k + demandListsBudget f N k w ≤ cellRowBudget f N k w 0 := by
    unfold cellRowBudget
    dsimp only
    omega
  have hMul : cellRowBudget f N k w 0 ≤
      rowSlots N k 0 * (cellRowBudget f N k w 0 + 5 * f) := by
    have h := Nat.mul_le_mul hCells (Nat.le_add_right (cellRowBudget f N k w 0) (5 * f))
    simpa only [one_mul] using h
  have hStage : rowSlots N k 0 * (cellRowBudget f N k w 0 + 5 * f) ≤
      stageBudget f N k w (rowSlots N k 0) 0 := by
    unfold stageBudget stageRowsBudget
    omega
  have h := hRow.trans (hMul.trans (hStage.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < N + 1))))
  exact h.trans (by unfold stagesBudget; omega)

theorem rowsPerCell_power (N k w : ℕ) :
    rowsPerCell N k w ≤ (k + 1) ^ w * (N + 2) ^ (2 * w) := by
  have hBase : k * N ^ 2 + 1 ≤ (k + 1) * (N + 2) ^ 2 := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left k (basePower N 2 2 le_rfl)) (Nat.one_le_pow _ _ (by omega))
  have h := Nat.pow_le_pow_left hBase w
  rw [Nat.mul_pow, ← pow_mul] at h
  exact h

def sweepPowerCoefficient (structureCoeff k w s : ℕ) : ℕ :=
  structureCoeff + 2 * (k + 1) ^ w * entryProbeCoefficient k w s

theorem measuredSweepBudget_power (f N k w s B coefficient exponent : ℕ) (hf : 1 ≤ f)
    (hExp : 12 * k + 2 * w + 5 ≤ exponent)
    (hStructure : stagesBudget f N k w (N + 1) 0 ≤ coefficient * f * (N + 2) ^ exponent) :
    measuredSweepBudget f N k w s B ≤
      sweepPowerCoefficient coefficient k w s * f * (N + 2) ^ exponent * (B + 1) := by
  let X := N + 2
  let E := entryBudget f N k w (measuredTryJoinBudget f N k w s B)
  let C := (k + 1) ^ w
  let J := entryProbeCoefficient k w s
  have hX : 0 < X := by unfold X; omega
  have hN : N + 1 ≤ X := by unfold X; omega
  have hRows : rowSlots N k 0 ≤ 2 * X ^ (4 * k) := by simpa using rowSlots_le N k 0
  have hEntry : E ≤ J * f * X ^ (8 * k + 4) * (B + 1) := entryBudget_power f N k w s B hf
  have hCap : (N + 1) * rowSlots N k 0 * rowsPerCell N k w * E ≤
      (2 * C * J) * f * X ^ exponent * (B + 1) := by
    calc
      _ ≤ X * (2 * X ^ (4 * k)) * (C * X ^ (2 * w)) *
          (J * f * X ^ (8 * k + 4) * (B + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hN hRows) (rowsPerCell_power N k w)) hEntry
      _ = (2 * C * J) * f * X ^ (12 * k + 2 * w + 5) * (B + 1) := by
        rw [show 12 * k + 2 * w + 5 = 1 + 4 * k + 2 * w + (8 * k + 4) by omega]
        simp only [pow_add, pow_one]
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX hExp))
  unfold measuredSweepBudget
  rw [stagesBudget_entry]
  change stagesBudget f N k w (N + 1) 0 + (N + 1) * rowSlots N k 0 * rowsPerCell N k w * E ≤ _
  have h0 := hStructure.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < B + 1))
  exact (Nat.add_le_add h0 hCap).trans_eq (by unfold sweepPowerCoefficient C J X; ring)

private theorem scale_raise (A f N a b B : ℕ) (h : a ≤ b) :
    A * f * (N + 2) ^ a ≤ A * f * (N + 2) ^ b * (B + 1) :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)).trans
    (Nat.le_mul_of_pos_right _ (by omega))

private theorem scaleTrial_raise (A f N a b B : ℕ) (h : a ≤ b) :
    A * f * (N + 2) ^ a * (B + 1) ≤ A * f * (N + 2) ^ b * (B + 1) :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h))

def selectPowerCoefficient (structureCoeff k w s : ℕ) : ℕ :=
  sweepPowerCoefficient structureCoeff k w s + structureCoeff +
    (k + 1) ^ w * (entryProbeCoefficient k w s + replayRowProbeCoefficient k w + 1) +
    entryProbeCoefficient k w s + traceProbeCoefficient k w s + (6 * w + 35)

theorem measuredSelectBudget_power (f N k w s B coefficient exponent : ℕ) (hf : 1 ≤ f)
    (hExp : 12 * k + 2 * w + 5 ≤ exponent)
    (hStructure : stagesBudget f N k w (N + 1) 0 ≤ coefficient * f * (N + 2) ^ exponent) :
    measuredSelectBudget f N k w s B ≤
      selectPowerCoefficient coefficient k w s * f * (N + 2) ^ exponent * (B + 1) := by
  let X := N + 2
  let S := sweepPowerCoefficient coefficient k w s
  let J := entryProbeCoefficient k w s
  let R := replayRowProbeCoefficient k w
  let T := traceProbeCoefficient k w s
  let Q := measuredTryJoinBudget f N k w s B
  let E := entryBudget f N k w Q
  let v := 8 * f * (N + 1)
  let t := w * (6 * f) + f
  let L := measuredTraceJoinBudget f N k w s B ((N ^ 2 * max (2 * w) s + 1) * (B + 1))
  let P := f * X ^ exponent * (B + 1)
  let P₀ := f * X ^ (8 * k + 4) * (B + 1)
  have hX : 0 < X := by unfold X; omega
  have hEN : 8 * k + 4 ≤ exponent := by omega
  have hSweep : measuredSweepBudget f N k w s B ≤ S * P := by
    simpa only [P, ← Nat.mul_assoc] using measuredSweepBudget_power f N k w s B coefficient exponent hf hExp hStructure
  have hBase : orderedSplitsBudget f N k + demandListsBudget f N k w ≤ coefficient * P := by
    have h := (baseParts_le_stage f N k w).trans hStructure
    simpa only [P, ← Nat.mul_assoc] using h.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < B + 1))
  have hEntry : E ≤ J * P₀ := by
    simpa only [P₀, ← Nat.mul_assoc] using entryBudget_power f N k w s B hf
  have hR : R * f * X ^ 4 ≤ R * P₀ := by
    simpa only [P₀, ← Nat.mul_assoc] using scale_raise R f N 4 (8 * k + 4) B (by omega)
  have h₁ : 1 ≤ P₀ :=
    (show 1 ≤ f * X ^ (8 * k + 4) by
      simpa only [one_mul] using Nat.mul_le_mul hf (Nat.one_le_pow _ _ hX)).trans
        (Nat.le_mul_of_pos_right _ (by omega))
  have hProbe : replayRowProbeBudget f N k w E + 1 ≤ (J + R + 1) * P₀ := by
    exact (Nat.add_le_add ((replayRowProbeBudget_power f N k w E).trans (Nat.add_le_add hEntry hR)) h₁).trans_eq (by ring)
  have hRows : rowsPerCell N k w * (replayRowProbeBudget f N k w E + 1) ≤
      ((k + 1) ^ w * (J + R + 1)) * P := by
    calc
      _ ≤ ((k + 1) ^ w * X ^ (2 * w)) * ((J + R + 1) * P₀) :=
        Nat.mul_le_mul (rowsPerCell_power N k w) hProbe
      _ = ((k + 1) ^ w * (J + R + 1)) * f * X ^ (2 * w + (8 * k + 4)) * (B + 1) := by
        unfold P₀
        rw [pow_add]
        ring
      _ ≤ _ := by simpa only [P, ← Nat.mul_assoc] using
        scaleTrial_raise ((k + 1) ^ w * (J + R + 1)) f N (2 * w + (8 * k + 4)) exponent B (by omega)
  have hSplit : chooseSplitBudget f N k Q ≤ J * P := by
    have h : chooseSplitBudget f N k Q ≤ E := by unfold E entryBudget; omega
    refine (h.trans hEntry).trans ?_
    simpa only [P₀, P, ← Nat.mul_assoc] using scaleTrial_raise J f N (8 * k + 4) exponent B hEN
  have hTrace : L ≤ T * P := by
    refine (measuredTraceJoinBudget_power f N k w s B hf).trans ?_
    simpa only [P, ← Nat.mul_assoc] using scaleTrial_raise T f N 4 exponent B (by omega)
  have hVisit : v ≤ 8 * P := by
    unfold v
    have hN : N + 1 ≤ X ^ 1 := by unfold X; simp only [pow_one]; omega
    exact (Nat.mul_le_mul_left _ hN).trans <| by
      simpa only [P, ← Nat.mul_assoc] using scale_raise 8 f N 1 exponent B (by omega)
  have hPad (A : ℕ) : A * f ≤ A * P := by
    simpa only [P, pow_zero, Nat.mul_one, ← Nat.mul_assoc] using scale_raise A f N 0 exponent B (by omega)
  have hTerm : t ≤ (6 * w + 1) * P := by
    unfold t
    exact (show w * (6 * f) + f = (6 * w + 1) * f by ring).le.trans (hPad _)
  unfold measuredSelectBudget selectReplayBudget
  change measuredSweepBudget f N k w s B + orderedSplitsBudget f N k + demandListsBudget f N k w +
    rowsPerCell N k w * (replayRowProbeBudget f N k w E + 1) + v + t +
    chooseSplitBudget f N k Q + L + 26 * f ≤ _
  calc
    _ = measuredSweepBudget f N k w s B + (orderedSplitsBudget f N k + demandListsBudget f N k w) +
      rowsPerCell N k w * (replayRowProbeBudget f N k w E + 1) + v + t +
      chooseSplitBudget f N k Q + L + 26 * f := by ring
    _ ≤ S * P + coefficient * P + ((k + 1) ^ w * (J + R + 1)) * P + 8 * P +
        (6 * w + 1) * P + J * P + T * P + 26 * P := by
      gcongr
      simpa only [one_mul] using hPad 1
    _ = _ := by unfold S J R T P X selectPowerCoefficient; ring

def readyPowerCoefficient (structureCoeff k w s : ℕ) : ℕ :=
  sweepPowerCoefficient structureCoeff k w s + selectPowerCoefficient structureCoeff k w s +
    replayOuterBudget 1 1 k w s 0 + rootLookupBudget 1 1 k + (17 * k + 8) +
    14 * (k + 1) ^ 2 + k * (13 * w + 33) + 24

theorem measuredReadyBudget_power (f N k w s B coefficient exponent : ℕ) (hf : 1 ≤ f)
    (hExp : 12 * k + 2 * w + 5 ≤ exponent)
    (hStructure : stagesBudget f N k w (N + 1) 0 ≤ coefficient * f * (N + 2) ^ exponent) :
    measuredReadyBudget f N k w s B ≤
      readyPowerCoefficient coefficient k w s * f * (N + 2) ^ (exponent + 2) * (B + 1) := by
  let X := N + 2
  let P := f * X ^ (exponent + 2) * (B + 1)
  let P₀ := f * X ^ exponent * (B + 1)
  let S := sweepPowerCoefficient coefficient k w s
  let A := selectPowerCoefficient coefficient k w s
  let R := replayOuterBudget 1 1 k w s 0
  let root := rootLookupBudget 1 1 k
  have hX : 0 < X := by unfold X; omega
  have hN₁ : N + 1 ≤ X := by unfold X; omega
  have hN : N ≤ X := by unfold X; omega
  have hVol : (N + 1) * N ≤ X ^ 2 := (Nat.mul_le_mul hN₁ hN).trans_eq (pow_two X).symm
  have hSweep : measuredSweepBudget f N k w s B ≤ S * P := by
    have h := (measuredSweepBudget_power f N k w s B coefficient exponent hf hExp hStructure).trans
      (scaleTrial_raise S f N exponent (exponent + 2) B (by omega))
    simpa only [P, ← Nat.mul_assoc] using h
  have hRoot : rootLookupBudget f N k ≤ root * P := by
    have h := (rootLookupBudget_power f N k).trans (scale_raise root f N 4 (exponent + 2) B (by omega))
    simpa only [P, ← Nat.mul_assoc] using h
  have hReplay : (N + 1) * N * replayOuterBudget f N k w s (measuredSelectBudget f N k w s B) ≤ (A + R) * P := by
    have ha := measuredSelectBudget_power f N k w s B coefficient exponent hf hExp hStructure
    have hR := scale_raise R f N 4 exponent B (by omega)
    have hr := (replayOuterBudget_power f N k w s _).trans (Nat.add_le_add ha hR)
    have hLocal : replayOuterBudget f N k w s (measuredSelectBudget f N k w s B) ≤ (A + R) * P₀ :=
      hr.trans_eq (by unfold P₀ X; ring)
    calc
      _ ≤ X ^ 2 * ((A + R) * P₀) := Nat.mul_le_mul hVol hLocal
      _ = _ := by unfold P P₀; rw [pow_add]; ring
  have hPad (b : ℕ) : b * f ≤ b * P := by
    simpa only [P, pow_zero, Nat.mul_one, ← Nat.mul_assoc] using scale_raise b f N 0 (exponent + 2) B (by omega)
  have hKey : (17 * k + 8) * f + (k + 1) ^ 2 * (14 * f) ≤ (17 * k + 8 + 14 * (k + 1) ^ 2) * P :=
    (show _ = (17 * k + 8 + 14 * (k + 1) ^ 2) * f by ring).le.trans (hPad _)
  have hFlat : k * (w * (13 * f) + N * (16 * f) + 17 * f) + 4 * f ≤ (k * (13 * w + 33) + 4) * P := by
    have hRaised := scale_raise (16 * k) f N 1 (exponent + 2) B (by omega)
    have hLinear : 16 * k * f * N ≤ 16 * k * P := (Nat.mul_le_mul_left _ hN).trans (by
      simpa only [P, pow_one, ← Nat.mul_assoc] using hRaised)
    calc
      _ = (k * (13 * w + 17) + 4) * f + 16 * k * f * N := by ring
      _ ≤ (k * (13 * w + 17) + 4) * P + 16 * k * P := Nat.add_le_add (hPad _) hLinear
      _ = _ := by ring
  unfold measuredReadyBudget readyStageBudget
  calc
    _ ≤ S * P + root * P + (17 * k + 8 + 14 * (k + 1) ^ 2) * P +
        (A + R) * P + (k * (13 * w + 33) + 4) * P + 20 * P := by
      gcongr
      simpa only [one_mul] using hPad 1
    _ = _ := by unfold readyPowerCoefficient S A R root P X; ring

/-- The unit-priced outer arena, with join internals kept in the subroutine's
own workspace. Each retained record is created by a charged field write. -/
def outerArenaFields (vertices roles width sparseLimit : ℕ) : ℕ :=
  measuredReadyBudget 1 vertices roles width sparseLimit 0

def outerFieldWork (vertices roles width sparseLimit : ℕ) : ℕ :=
  16 * ((outerArenaFields vertices roles width sparseLimit).size +
    ((vertices + roles + width + sparseLimit + 32) ^ 3).size + 1)

theorem outerFieldWork_pos (vertices roles width sparseLimit : ℕ) :
    1 ≤ outerFieldWork vertices roles width sparseLimit := by
  unfold outerFieldWork
  omega

theorem outerFieldWork_fits (vertices roles width sparseLimit address data : ℕ)
    (ha : address ≤ outerArenaFields vertices roles width sparseLimit)
    (hd : data ≤ (vertices + roles + width + sparseLimit + 32) ^ 3) :
    (address.size + 1) + (data.size + 1) ≤ outerFieldWork vertices roles width sparseLimit := by
  have h1 := Nat.size_le_size ha
  have h2 := Nat.size_le_size hd
  unfold outerFieldWork
  omega

private theorem productSize (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self a) (Nat.lt_size_self b).le (by positivity)

private theorem powerSize (a e : ℕ) : (a ^ e).size ≤ e * a.size + 1 := by
  induction e with
  | zero =>
    simpa only [pow_zero, Nat.zero_mul, Nat.zero_add] using (show (1 : ℕ).size ≤ 1 by decide)
  | succ e ih =>
    rw [pow_succ]
    have h := (productSize (a ^ e) a).trans (Nat.add_le_add_right ih _)
    rw [show (e + 1) * a.size + 1 = e * a.size + 1 + a.size by ring]
    exact h

def outerFieldCoefficient (k w s : ℕ) : ℕ :=
  let C := readyPowerCoefficient (stagesVertexCoefficient k w) k w s
  16 * (C + structuralExponent k w + 3 * k + 3 * w + 3 * s + 110)

private theorem stagesBudget_structural (f N k w : ℕ) :
    stagesBudget f N k w (N + 1) 0 ≤
      stagesVertexCoefficient k w * f * (N + 2) ^ structuralExponent k w := by
  simpa only [structuralExponent, Nat.mul_assoc] using stagesBudget_vertex f N k w

theorem outerFieldWork_power (N k w s : ℕ) :
    outerFieldWork N k w s ≤ outerFieldCoefficient k w s * (N + 2) := by
  let C := readyPowerCoefficient (stagesVertexCoefficient k w) k w s
  let E := structuralExponent k w
  let X := N + 2
  have hExp : 12 * k + 2 * w + 5 ≤ E := by unfold E structuralExponent; omega
  have hPlan : outerArenaFields N k w s ≤ C * X ^ (E + 2) := by
    simpa only [outerArenaFields, Nat.mul_one, Nat.zero_add] using
      measuredReadyBudget_power 1 N k w s 0 (stagesVertexCoefficient k w) E le_rfl hExp
        (stagesBudget_structural 1 N k w)
  have hBits := (Nat.size_le_size hPlan).trans (productSize C (X ^ (E + 2)))
  have hPowBits := (powerSize X (E + 2)).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Logarithmic.Preprocess.preparedSize_le X)) _)
  have hC := Logarithmic.Preprocess.preparedSize_le C
  have ha := (powerSize (N + k + w + s + 32) 3).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3
      (Logarithmic.Preprocess.preparedSize_le (N + k + w + s + 32))) _)
  change 16 * ((outerArenaFields N k w s).size + ((N + k + w + s + 32) ^ 3).size + 1) ≤
    (16 * (C + E + 3 * k + 3 * w + 3 * s + 110)) * X
  rw [Nat.mul_assoc 16 (C + E + 3 * k + 3 * w + 3 * s + 110) X]
  refine Nat.mul_le_mul_left 16 ?_
  calc
    _ ≤ C + (E + 2) * X + 1 + (3 * (N + k + w + s + 32) + 1) + 1 := by omega
    _ ≤ (C + E + 3 * k + 3 * w + 3 * s + 110) * X := by
      have h := Nat.le_mul_of_pos_right (C + 3 * k + 3 * w + 3 * s + 99) (show 0 < X by unfold X; omega)
      have he : (C + E + 3 * k + 3 * w + 3 * s + 110) * X =
        (C + 3 * k + 3 * w + 3 * s + 99) * X + (E + 2) * X + 9 * X := by ring
      rw [he]
      unfold X at *
      omega

def measuredReadyCoefficient (k w s : ℕ) : ℕ :=
  readyPowerCoefficient (stagesVertexCoefficient k w) k w s * outerFieldCoefficient k w s

theorem measuredReadyBudget_selectedField (N k w s B : ℕ) :
    measuredReadyBudget (outerFieldWork N k w s) N k w s B ≤
      measuredReadyCoefficient k w s * (N + 2) ^ (structuralExponent k w + 3) * (B + 1) := by
  let f := outerFieldWork N k w s
  let E := structuralExponent k w
  let C := readyPowerCoefficient (stagesVertexCoefficient k w) k w s
  let F := outerFieldCoefficient k w s
  have hExp : 12 * k + 2 * w + 5 ≤ E := by unfold E structuralExponent; omega
  calc
    _ ≤ C * f * (N + 2) ^ (E + 2) * (B + 1) :=
      measuredReadyBudget_power f N k w s B (stagesVertexCoefficient k w) E
        (outerFieldWork_pos N k w s) hExp (stagesBudget_structural f N k w)
    _ ≤ C * (F * (N + 2)) * (N + 2) ^ (E + 2) * (B + 1) := by gcongr; exact outerFieldWork_power N k w s
    _ = _ := by
      change _ = C * F * (N + 2) ^ (E + 3) * (B + 1)
      rw [show E + 3 = 1 + (E + 2) by omega, pow_add (N + 2) 1 (E + 2), pow_one]
      ring

noncomputable def measuredReadyExponent (M : CountingMachine) (R : ℝ)
    (k C₀ C₁ degree preparation : ℕ) : ℝ :=
  (structuralExponent k (solverWidth k) + 3 : ℕ) + localBitExponent M R k C₀ C₁ degree preparation

theorem roundedBitBudget_add_one_le (M : CountingMachine) (R : ℝ)
    (N k C₀ C₁ degree preparation : ℕ) :
    (roundedBitBudget M R N k C₀ C₁ degree preparation : ℝ) + 1 ≤
      (localBitCoefficient M k C₁ degree + 2) *
        ((N : ℝ) + 2) ^ localBitExponent M R k C₀ C₁ degree preparation := by
  let A := localBitCoefficient M k C₁ degree
  let X := (N : ℝ) + 2
  let eta := localBitExponent M R k C₀ C₁ degree preparation
  have hX : 1 ≤ X := by unfold X; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hPow : 1 ≤ X ^ eta := Real.one_le_rpow hX
    (localBitExponent_nonnegative M R k C₀ C₁ degree preparation)
  have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (A : ℝ) * X ^ eta)).le
  change (⌈(A : ℝ) * X ^ eta⌉₊ : ℝ) + 1 ≤ ((A : ℝ) + 2) * X ^ eta
  nlinarith

theorem measuredReadyBudget_real (M : CountingMachine) (R : ℝ)
    (N k C₀ C₁ degree preparation : ℕ) :
    let w := solverWidth k
    let s := solverCrossings k
    let b := roundedBitBudget M R N k C₀ C₁ degree preparation
    (measuredReadyBudget (outerFieldWork N k w s) N k w s b : ℝ) ≤
      (measuredReadyCoefficient k w s * (localBitCoefficient M k C₁ degree + 2) : ℕ) *
        ((N : ℝ) + 2) ^ measuredReadyExponent M R k C₀ C₁ degree preparation := by
  let w := solverWidth k
  let s := solverCrossings k
  let b := roundedBitBudget M R N k C₀ C₁ degree preparation
  let E := structuralExponent k w + 3
  let X := (N : ℝ) + 2
  let C := measuredReadyCoefficient k w s
  have h₁ := measuredReadyBudget_selectedField N k w s b
  have h : (measuredReadyBudget (outerFieldWork N k w s) N k w s b : ℝ) ≤ (C : ℝ) * X ^ E * ((b : ℝ) + 1) := by
    unfold X C E
    exact_mod_cast h₁
  refine h.trans ((mul_le_mul_of_nonneg_left (roundedBitBudget_add_one_le M R N k C₀ C₁ degree preparation)
    (by positivity : 0 ≤ (C : ℝ) * X ^ E)).trans_eq ?_)
  unfold measuredReadyExponent
  rw [Real.rpow_add (by positivity : 0 < (N : ℝ) + 2), Real.rpow_natCast]
  push_cast
  unfold C X E w s
  ring

end DSPP.Sparse.EncodedTable
