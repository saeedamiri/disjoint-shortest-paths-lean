import DSPP.Sparse.EncodedPreparation
import DSPP.Sparse.CountingLevels
import DSPP.Sparse.CountingBounds

namespace DSPP.Sparse

open scoped BigOperators

/-- The network portion of the grouped machine's input. Lengths and capacities
    are unary, and the level is the index supplied to the clique machine. -/
structure CountingMachineInput where
  level : ℕ
  lengths : List (List Unit)
  capacities : List (List (List Unit))
  lengthBudget : List Unit
  bitBudget : List Unit

namespace CountingMachineInput

def ofNetwork {g : ℕ} (level P B : ℕ) (N : CountingNetwork g) : CountingMachineInput :=
  ⟨level, List.ofFn fun i : Fin g => List.replicate (N.length i) (),
    List.ofFn fun i : Fin g => List.ofFn fun j : Fin g => List.replicate (N.capacity i j) (),
    List.replicate P (), List.replicate B ()⟩

def bits (I : CountingMachineInput) : ℕ :=
  I.level + 1 + I.lengthBudget.length + I.bitBudget.length +
    (I.lengths.map fun xs => 1 + xs.length).sum +
    (I.capacities.map fun row => 1 + (row.map fun xs => 1 + xs.length).sum).sum

end CountingMachineInput

structure CountingMachineResult where
  value : ℤ
  operations : ℕ
  stateSize : ℕ
  bitSteps : ℕ

/-- This parameter is the uniform grouped counting implementation. The executable
    receives metadata and the priced wire callback; the finite sum is available
    only in the verification contract. -/
structure CountingMachine where
  seed : ℕ
  run : CountingMachineInput → (CountingQuery.Wire → Option ℤ × ℕ) → CountingMachineResult

namespace CountingMachine

def level (M : CountingMachine) (j : ℕ) : ℕ := countingLevel M.seed j

def groups (M : CountingMachine) (j : ℕ) : ℕ := 3 * M.level j ^ 8

theorem groups_pos (M : CountingMachine) (j : ℕ) : 0 < M.groups j := by
  unfold groups level countingLevel
  positivity

/-- Integer forms of the label and output widths for grouping with ζ = 1/(2K). -/
def labelBits (K g P U : ℕ) : ℕ := (K * U + g * P + K ^ 3 - 1) / K ^ 3

def cliqueBits (K g P B : ℕ) : ℕ := (2 * g * P + K - 1) / K + g ^ 2 * B

noncomputable def cliqueBound (e : ℝ) (K C₀ lam B' : ℕ) : ℝ :=
  (2 : ℝ) ^ (e * (K : ℝ) ^ 2 * lam) * ((K : ℝ) * (lam + (B' : ℝ))) ^ (C₀ * K ^ 2)

/-- The manuscript's integral clique budget. The real expression is retained
    separately for the logarithmic estimates. -/
noncomputable def cliqueCeiling (e : ℝ) (K C₀ lam B' : ℕ) : ℕ :=
  ⌈cliqueBound e K C₀ lam B'⌉₊

theorem cliqueBound_le_ceiling (e : ℝ) (K C₀ lam B' : ℕ) :
    cliqueBound e K C₀ lam B' ≤ cliqueCeiling e K C₀ lam B' := Nat.le_ceil _

theorem cliqueCeiling_le_add_one (e : ℝ) (K C₀ lam B' : ℕ) :
    (cliqueCeiling e K C₀ lam B' : ℝ) ≤ cliqueBound e K C₀ lam B' + 1 := by
  apply (Nat.ceil_lt_add_one ?_).le
  unfold cliqueBound
  positivity

/-- Correctness is restricted to the valid grouped networks accepted by the machine.
    The implementation of this hypothesis is supplied separately. -/
def Exact (M : CountingMachine) : Prop :=
  ∀ (j P B : ℕ) (N : CountingNetwork (M.groups j))
    (query : CountingQuery.Wire → Option ℤ × ℕ),
    N.Valid P B → (∀ w, (query w).1 = N.wireAnswer w) →
    (M.run (.ofNetwork j P B N) query).value = N.value

/-- The native grouping bounds count the clique operations and retained state.
    A tape simulation also needs the finite representation of the prepared
    callback. An arbitrary function of type `CountingQuery.Wire → Option ℤ × ℕ`
    carries no bound on that representation. -/
structure Counted (M : CountingMachine) (e : ℕ → ℝ) (R : ℝ) (C₀ C₁ : ℕ) : Prop where
  positiveSeed : 1 ≤ M.seed
  rate_nonnegative : ∀ j, 0 ≤ e j
  rate : ∀ j, e j ≤ R / Real.sqrt (Real.logb 2 (M.level j))
  exact : M.Exact
  work : ∀ (j P B queryBound : ℕ) (N : CountingNetwork (M.groups j))
      (query : CountingQuery.Wire → Option ℤ × ℕ),
    N.Valid P B → (∀ w, (query w).1 = N.wireAnswer w) → 1 ≤ queryBound →
    (∀ w, (N.wireAnswer w).isSome = true → (query w).2 ≤ queryBound) →
    let K := M.level j
    let g := M.groups j
    let lam := labelBits K g P N.totalCapacity
    let B' := cliqueBits K g P B
    let bound : ℝ := cliqueCeiling (e j) K C₀ lam B'
    let I := CountingMachineInput.ofNetwork j P B N
    let result := M.run I query
    (result.operations : ℝ) ≤ ((K : ℝ) ^ g + bound * (2 : ℝ) ^ (2 * (g : ℝ) * P / K) * queryBound) *
      ((g : ℝ) * (P + B)) ^ C₁ ∧
    (result.stateSize : ℝ) ≤ bound + ((g : ℝ) * (P + B) + (2 * K).size + 1) ^ C₁

end CountingMachine
end DSPP.Sparse
