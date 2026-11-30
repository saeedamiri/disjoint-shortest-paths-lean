import DSPP.Sparse.EncodedPreparation
import DSPP.Sparse.CountingLevels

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
  queries : List CountingQuery.Wire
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

/-- Correctness is restricted to the valid grouped networks accepted by the machine.
    The implementation of this hypothesis is supplied separately. -/
def Exact (M : CountingMachine) : Prop :=
  ∀ (j P B : ℕ) (N : CountingNetwork (M.groups j))
    (query : CountingQuery.Wire → Option ℤ × ℕ),
    N.Valid P B → (∀ w, (query w).1 = N.wireAnswer w) →
    (M.run (.ofNetwork j P B N) query).value = N.value

/-- Grouping uses the clique operation and state bounds separately. The priced run
    charges the network callback through `queryBound`. The last inequality is the
    finite-alphabet simulation with its additional encoded input and query state. -/
structure Counted (M : CountingMachine) (e : ℕ → ℝ) (R : ℝ) (C₀ C₁ degree : ℕ) : Prop where
  positiveSeed : 1 ≤ M.seed
  rate_nonnegative : ∀ j, 0 ≤ e j
  rate : ∀ j, e j ≤ R / Real.sqrt (Real.logb 2 (M.level j))
  exact : M.Exact
  work : ∀ (j P B queryBound encodingBits : ℕ) (N : CountingNetwork (M.groups j))
      (query : CountingQuery.Wire → Option ℤ × ℕ),
    N.Valid P B → (∀ w, (query w).1 = N.wireAnswer w) → 1 ≤ queryBound →
    (∀ w ∈ (M.run (.ofNetwork j P B N) query).queries, (query w).2 ≤ queryBound) →
    let K := M.level j
    let g := M.groups j
    let lam := labelBits K g P N.totalCapacity
    let B' := cliqueBits K g P B
    let bound := cliqueBound (e j) K C₀ lam B'
    let I := CountingMachineInput.ofNetwork j P B N
    let result := M.run I query
    (result.operations : ℝ) ≤ ((K : ℝ) ^ g + bound * (2 : ℝ) ^ (2 * (g : ℝ) * P / K) * queryBound) *
      ((g : ℝ) * (P + B)) ^ C₁ ∧
    (result.stateSize : ℝ) ≤ bound + ((g : ℝ) * (P + B) + (2 * K).size + 1) ^ C₁ ∧
    result.bitSteps ≤ degree * (result.operations + 1) *
      (I.bits + encodingBits + queryBound + result.stateSize + 1) ^ degree

end CountingMachine
end DSPP.Sparse
