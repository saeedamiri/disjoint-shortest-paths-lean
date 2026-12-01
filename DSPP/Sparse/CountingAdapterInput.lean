import DSPP.Sparse.CountingAdapterNetwork
import ToTuring.EncLemmas

namespace DSPP.Sparse.CountingAdapter

open Groundwork Printed ExplicitCost

private def wordsBits (words : List (List Unit)) : ℕ := (words.map (fun word => 1 + word.length)).sum

private def matrixBits (rows : List (List (List Unit))) : ℕ := (rows.map (fun row => 1 + wordsBits row)).sum

private theorem len_words (words : List (List Unit)) : len words = 4 * wordsBits words + 2 := by
  induction words with
  | nil => rfl
  | cons word words ih =>
    rw [len_cons, len_units, ih]
    simp only [wordsBits, List.map_cons, List.sum_cons]
    omega

private theorem len_matrix (rows : List (List (List Unit))) : len rows = 4 * matrixBits rows + 2 := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rw [len_cons, len_words, ih]
    simp only [matrixBits, List.map_cons, List.sum_cons]
    omega

private theorem wordsBits_set_empty (words : List (List Unit)) (i : ℕ) :
    wordsBits (words.set i []) ≤ wordsBits words := by
  induction i generalizing words with
  | zero =>
    cases words with
    | nil => rfl
    | cons word words => simp [wordsBits]
  | succ i ih =>
    cases words with
    | nil => rfl
    | cons word words =>
      have h := ih words
      simp only [wordsBits, List.set_cons_succ, List.map_cons, List.sum_cons] at h ⊢
      omega

private theorem normalized_matrixBits (rows : List (List (List Unit))) (offset : ℕ) :
    matrixBits (rows.mapIdx (fun i row => row.set (i + offset) [])) ≤ matrixBits rows := by
  induction rows generalizing offset with
  | nil => rfl
  | cons row rows ih =>
    rw [List.mapIdx_cons]
    have hRow := wordsBits_set_empty row offset
    have hRest := ih (1 + offset)
    simp only [matrixBits, List.map_cons, List.sum_cons, Nat.zero_add, Nat.add_assoc] at hRest ⊢
    omega

theorem groupingInputOn_len_le (I : CountingMachineInput) (K : ℕ) (hK : K ≤ I.lengths.length) :
    len (groupingInputOn K I) ≤ 40 * (I.bits + 1) := by
  have hSize : (2 * K).size ≤ 2 * K := Nat.size_le.2 Nat.lt_two_pow_self
  have hNodes (words : List (List Unit)) : words.length ≤ wordsBits words := by
    induction words with
    | nil => rfl
    | cons word words ih =>
      simp only [wordsBits, List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
      omega
  have hDiag : matrixBits (I.capacities.mapIdx (fun i row => row.set i [])) ≤ matrixBits I.capacities := by
    simpa only [Nat.add_zero] using normalized_matrixBits I.capacities 0
  have hCount := hNodes I.lengths
  unfold groupingInputOn
  simp only [len_pair, len_nat, Nat.size_one, len_units, len_words, len_matrix, unary, List.length_replicate]
  change _ ≤ 40 * (I.level + 1 + I.lengthBudget.length + I.bitBudget.length +
    wordsBits I.lengths + matrixBits I.capacities + 1)
  omega

end DSPP.Sparse.CountingAdapter
