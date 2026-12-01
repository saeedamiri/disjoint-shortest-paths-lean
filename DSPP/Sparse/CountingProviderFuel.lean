import DSPP.Sparse.CountingAdapterNumbers
import Mathlib.Data.Nat.Size

namespace DSPP.Sparse.CountingAdapter

open scoped BigOperators

theorem fuel_size (K g P B lam width C₀ C₁ : ℕ) :
    (fuel K g P B lam width C₀ C₁).size = fuelExponent K g P B lam width C₀ C₁ + 1 := by
  unfold fuel
  apply le_antisymm
  · apply Nat.size_le.mpr
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  · exact Nat.succ_le_iff.mpr (Nat.lt_size.mpr le_rfl)

/-- The coarse transition fuel is exponentially large as a number, with a
polynomial number of binary digits in the network metadata. -/
theorem fuel_size_le (x K g P B U C₀ C₁ : ℕ) (hK : K ≤ x) (hg : g ≤ x) (hP : P ≤ x) (hB : B ≤ x)
    (hU : U ≤ x ^ 2) :
    (fuel K g P B (CountingMachine.labelBits K g P U) (CountingMachine.cliqueBits K g P B) C₀ C₁).size ≤
      (8 + 7 * C₀ + 2 * C₁) * (x + 1) ^ 6 := by
  let X := x + 1
  let lam := CountingMachine.labelBits K g P U
  let width := CountingMachine.cliqueBits K g P B
  have hX : 1 ≤ X := by dsimp [X]; omega
  have hx : x ≤ X := by dsimp [X]; omega
  have hU' := hU.trans (Nat.pow_le_pow_left hx 2)
  have hX₂ : X ^ 2 ≤ X ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hLam : lam ≤ 3 * X ^ 3 := by
    unfold lam CountingMachine.labelBits
    calc
      _ ≤ K * U + g * P + K ^ 3 := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
      _ ≤ X * X ^ 2 + X * X + X ^ 3 := by
        gcongr <;> omega
      _ ≤ _ := by nlinarith only [hX₂]
  have hWidth : width ≤ 4 * X ^ 3 := by
    unfold width CountingMachine.cliqueBits
    have hX₁ : X ≤ X ^ 3 := by simpa using Nat.pow_le_pow_right (by omega : 0 < X) (by decide : 1 ≤ 3)
    calc
      _ ≤ 2 * g * P + K + g ^ 2 * B := Nat.add_le_add_right ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)) _
      _ ≤ 2 * X * X + X + X ^ 2 * X := by
        gcongr <;> omega
      _ ≤ _ := by nlinarith only [hX₁, hX₂]
  rw [fuel_size]
  change fuelExponent K g P B lam width C₀ C₁ + 1 ≤ _
  have h₂ : X ^ 2 ≤ X ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₅ : X ^ 5 ≤ X ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₆ : 1 ≤ X ^ 6 := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ X * X + X ^ 2 * (3 * X ^ 3) + X * (3 * X ^ 3 + 4 * X ^ 3) * (C₀ * X ^ 2) +
        2 * X * X + X * (X + X) * C₁ + 1 + 1 := by
      unfold fuelExponent
      gcongr <;> omega
    _ = 3 * X ^ 2 + 3 * X ^ 5 + 7 * C₀ * X ^ 6 + 2 * C₁ * X ^ 2 + 2 := by ring
    _ ≤ 3 * X ^ 6 + 3 * X ^ 6 + 7 * C₀ * X ^ 6 + 2 * C₁ * X ^ 6 + 2 := by gcongr
    _ ≤ 3 * X ^ 6 + 3 * X ^ 6 + 7 * C₀ * X ^ 6 + 2 * C₁ * X ^ 6 + 2 * X ^ 6 :=
      Nat.add_le_add_left (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 2 h₆) _
    _ = _ := by dsimp [X]; ring

theorem input_bits_envelope {g P B : ℕ} (j : ℕ) (N : CountingNetwork g) (h : N.Valid P B) :
    let X := (CountingMachineInput.ofNetwork j P B N).bits
    g ≤ X ∧ P ≤ X ∧ B ≤ X ∧ N.totalCapacity ≤ X ^ 2 := by
  let I := CountingMachineInput.ofNetwork j P B N
  have hLen : I.lengths.length = g := List.length_ofFn
  have hSum (xs : List (List Unit)) : xs.length ≤ (xs.map (fun x => 1 + x.length)).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  have hG : g ≤ I.bits := by
    have hs := hSum I.lengths
    rw [hLen] at hs
    unfold CountingMachineInput.bits
    omega
  have hP : P ≤ I.bits := by
    simp [I, CountingMachineInput.bits, CountingMachineInput.ofNetwork] <;> omega
  have hB : B ≤ I.bits := by
    simp [I, CountingMachineInput.bits, CountingMachineInput.ofNetwork] <;> omega
  have hU : N.totalCapacity ≤ g * P := by
    calc
      _ ≤ ∑ _ : Fin g, P := Finset.sum_le_sum (fun a _ => h.capacityBound a)
      _ = _ := by simp
  exact ⟨hG, hP, hB, hU.trans (by simpa [pow_two] using Nat.mul_le_mul hG hP)⟩

end DSPP.Sparse.CountingAdapter
