import DSPP.Sparse.SolverBitMeter
import DSPP.Sparse.SolverOperationCharge

namespace DSPP.Sparse

private theorem boundedListSum {α : Type*} (xs : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ a ∈ xs, f a ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hHead := h a (by simp)
    have hTail := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    calc
      _ ≤ B + xs.length * B := Nat.add_le_add hHead hTail
      _ = _ := by simp [Nat.succ_mul, Nat.add_comm]

namespace CountingMachineInput

theorem network_bits_le {g j P B D : ℕ} (N : CountingNetwork g)
    (hD : 1 ≤ D) (hg : g ≤ D) (hP : P ≤ D ^ 2) (hB : B ≤ D ^ 2)
    (hLength : ∀ i, N.length i ≤ D ^ 2) (hCapacity : ∀ i j, N.capacity i j ≤ D ^ 2) :
    (ofNetwork j P B N).bits ≤ (j + 10) * D ^ 4 := by
  let unary := fun n : ℕ => List.replicate n ()
  let lengths := List.ofFn fun i : Fin g => unary (N.length i)
  let capacities := fun i : Fin g => List.ofFn fun j : Fin g => unary (N.capacity i j)
  let oneRow := fun row : List (List Unit) => 1 + (row.map fun xs => 1 + xs.length).sum
  have hLengths : (lengths.map fun xs => 1 + xs.length).sum ≤ g * (1 + D ^ 2) := by
    have h := boundedListSum lengths (fun xs => 1 + xs.length) (1 + D ^ 2) fun xs hm => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
      simpa only [unary, List.length_replicate] using Nat.add_le_add_left (hLength i) 1
    simpa only [lengths, List.length_ofFn] using h
  have hRow (i : Fin g) : oneRow (capacities i) ≤ 1 + g * (1 + D ^ 2) := by
    unfold oneRow
    apply Nat.add_le_add_left
    have h := boundedListSum (capacities i) (fun xs => 1 + xs.length) (1 + D ^ 2) fun xs hm => by
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hm
      simpa only [unary, List.length_replicate] using Nat.add_le_add_left (hCapacity i t) 1
    simpa only [capacities, List.length_ofFn] using h
  have hRows : ((List.ofFn capacities).map oneRow).sum ≤ g * (1 + g * (1 + D ^ 2)) := by
    have h := boundedListSum (List.ofFn capacities) oneRow (1 + g * (1 + D ^ 2)) fun row hm => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
      exact hRow i
    simpa only [List.length_ofFn] using h
  have h₀ : 1 ≤ D ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h₁ : D ≤ D ^ 4 := by simpa using Nat.pow_le_pow_right (by omega : 0 < D) (by decide : 1 ≤ 4)
  have h₂ : D ^ 2 ≤ D ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₃ : D ^ 3 ≤ D ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hJ : j ≤ j * D ^ 4 := by simpa using Nat.mul_le_mul_left j h₀
  unfold ofNetwork bits
  simp only [List.length_replicate]
  change j + 1 + P + B + (lengths.map fun xs => 1 + xs.length).sum +
    ((List.ofFn capacities).map oneRow).sum ≤ _
  calc
    _ ≤ j + 1 + D ^ 2 + D ^ 2 + D * (1 + D ^ 2) + D * (1 + D * (1 + D ^ 2)) := by
      gcongr
      · exact hLengths.trans (Nat.mul_le_mul_right _ hg)
      · exact hRows.trans (Nat.mul_le_mul hg (Nat.add_le_add_left (Nat.mul_le_mul_right _ hg) _))
    _ ≤ _ := by nlinarith only [h₀, h₁, h₂, h₃, hJ]

end CountingMachineInput

namespace PreparedQueries

variable {n k c x a g : ℕ}

theorem metadata_bits_le (j : ℕ) (Q : PreparedQueries n k c x a g) {d : ℕ}
    (hf : Q.plan.Fits Q.factors d) (hb : Q.width ≤ d) :
    let N := (Q.plan.countingJoin Q.width Q.factors).network
    (CountingMachineInput.ofNetwork j Q.budget 1 N).bits ≤ (j + 10) * (d + 1) ^ 4 := by
  apply CountingMachineInput.network_bits_le _ (by omega) (by have := hf.groups; omega)
  · exact Q.budget_le_dimension hf hb
  · exact Nat.one_le_pow _ _ (Nat.succ_pos d)
  · intro i
    change (Q.plan.scope.get i).length * Q.width ≤ (d + 1) ^ 2
    rw [pow_two]
    exact Nat.mul_le_mul ((hf.scope i).trans (by omega)) (hb.trans (by omega))
  · intro i j
    change ((Q.plan.shared.get i).get j).length * Q.width ≤ (d + 1) ^ 2
    rw [pow_two]
    exact Nat.mul_le_mul ((hf.shared i j).trans (by omega)) (hb.trans (by omega))

def retainedCoefficient (j g A rows : ℕ) : ℕ :=
  468 * A ^ 4 + 27 * rows ^ 2 + 40 * ((j + 10) * A ^ 4 + 1) + 6 * (g + A ^ 2) + 50

theorem retainedTapeEnvelope_le (j : ℕ) (Q : PreparedQueries n k c x a g) {d N A rows r : ℕ}
    (hf : Q.plan.Fits Q.factors d) (hb : Q.width ≤ d)
    (hDim : d + 1 ≤ A * (N + 2) ^ 2) (hTrie : Q.factors.rows.bits + 1 ≤ rows * (N + 2) ^ r) :
    let net := (Q.plan.countingJoin Q.width Q.factors).network
    let I := CountingMachineInput.ofNetwork j Q.budget 1 net
    Q.retainedTapeEnvelope d (40 * (I.bits + 1)) + 2 ≤ retainedCoefficient j g A rows * (N + 2) ^ max 8 (2 * r) := by
  let net := (Q.plan.countingJoin Q.width Q.factors).network
  let I := CountingMachineInput.ofNetwork j Q.budget 1 net
  let X := N + 2
  let exp := max 8 (2 * r)
  have hX : 0 < X := by unfold X; omega
  have hOne : 1 ≤ X ^ exp := Nat.one_le_pow _ _ hX
  have hWiden {u : ℕ} (h : u ≤ exp) : X ^ u ≤ X ^ exp := Nat.pow_le_pow_right hX h
  have hFoot : Q.sequentialFootprint d ≤ (468 * A ^ 4 + 27 * rows ^ 2) * X ^ exp :=
    Q.sequentialFootprint_le_pow (dimExp := 2) hDim hTrie
  have hMeta : I.bits ≤ (j + 10) * A ^ 4 * X ^ exp := by
    apply (Q.metadata_bits_le j hf hb).trans
    calc
      _ ≤ (j + 10) * (A * X ^ 2) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hDim _)
      _ = (j + 10) * A ^ 4 * X ^ 8 := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hWiden (le_max_left _ _))
  have hBudget : Q.budget ≤ A ^ 2 * X ^ exp := by
    apply (Q.budget_le_dimension hf hb).trans
    calc
      _ ≤ (A * X ^ 2) ^ 2 := Nat.pow_le_pow_left hDim _
      _ = A ^ 2 * X ^ 4 := by rw [mul_pow, ← pow_mul]
      _ ≤ _ := Nat.mul_le_mul_left _ (hWiden (by unfold exp; omega))
  have hg : g ≤ g * X ^ exp := by simpa using Nat.mul_le_mul_left g hOne
  have hConst : 50 ≤ 50 * X ^ exp := by simpa using Nat.mul_le_mul_left 50 hOne
  unfold retainedTapeEnvelope retainedCoefficient
  change Q.sequentialFootprint d + 40 * (I.bits + 1) + 6 * (g + Q.budget) + 48 + 2 ≤ _
  calc
    _ = Q.sequentialFootprint d + 40 * (I.bits + 1) + 6 * (g + Q.budget) + 50 := by ring
    _ ≤ (468 * A ^ 4 + 27 * rows ^ 2) * X ^ exp + 40 * ((j + 10) * A ^ 4 * X ^ exp + X ^ exp) +
        6 * (g * X ^ exp + A ^ 2 * X ^ exp) + 50 * X ^ exp := by gcongr
    _ = _ := by ring

end PreparedQueries

set_option maxRecDepth 1500 in
set_option maxHeartbeats 450000 in
theorem preparedBitCharge_le_growth {n k c x a N A rows r degree C₁ j d : ℕ}
    (M : CountingMachine) (Q : PreparedQueries n k c x a (M.groups j))
    (hf : Q.plan.Fits Q.factors d) (hb : Q.width ≤ d)
    (hDim : d + 1 ≤ A * (N + 2) ^ 2) (hRows : Q.factors.rows.bits + 1 ≤ rows * (N + 2) ^ r)
    {u T E : ℝ} (hT : 0 ≤ T) (hE : 0 ≤ E)
    (hOps : ((Q.run M j d).operations : ℝ) + 1 ≤ T * ((N : ℝ) + 2) ^ (u + 28))
    (hState : ((Q.run M j d).stateSize : ℝ) ≤
      2 * ((N : ℝ) + 2) ^ u + E * ((N : ℝ) + 2) ^ (4 * C₁ : ℕ)) :
    let payload := max (max 8 (2 * r)) (4 * C₁)
    let coefficient := (PreparedQueries.retainedCoefficient j (M.groups j) A rows : ℝ) + E
    (preparedBitCharge M j d degree Q : ℝ) ≤
      ((degree : ℝ) * T * (coefficient + 2) ^ degree) * ((N : ℝ) + 2) ^ (u + 28 + degree * max (payload : ℝ) u) := by
  let X := (N : ℝ) + 2
  let out := Q.run M j d
  let I := CountingMachineInput.ofNetwork j Q.budget 1 (Q.plan.countingJoin Q.width Q.factors).network
  let retained := Q.retainedTapeEnvelope d (40 * (I.bits + 1))
  let A' := PreparedQueries.retainedCoefficient j (M.groups j) A rows
  let r' := max 8 (2 * r)
  let payload := max r' (4 * C₁)
  have hX : 1 ≤ X := by unfold X; linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N]
  have hRet : (retained : ℝ) + 2 ≤ (A' : ℝ) * X ^ (r' : ℝ) := by
    rw [Real.rpow_natCast]
    have hNat : retained + 2 ≤ A' * (N + 2) ^ r' := Q.retainedTapeEnvelope_le j hf hb hDim hRows
    simpa only [X, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hNat
  have hPayload : (retained : ℝ) + out.stateSize + 2 ≤ ((A' : ℝ) + E) * X ^ (payload : ℝ) + 2 * X ^ u := by
    have h₁ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX
      (show (r' : ℝ) ≤ payload by exact_mod_cast le_max_left r' (4 * C₁))) (Nat.cast_nonneg A')
    have h₂ : E * X ^ (4 * C₁ : ℕ) ≤ E * X ^ (payload : ℝ) := by
      rw [← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX
        (by exact_mod_cast le_max_right r' (4 * C₁))) hE
    change (out.stateSize : ℝ) ≤ 2 * X ^ u + E * X ^ (4 * C₁ : ℕ) at hState
    rw [add_mul]
    linarith only [hRet.trans h₁, hState, h₂]
  change (finiteTapeCharge degree out.operations retained out.stateSize : ℝ) ≤ _
  exact grouped_tape_growth hX hT (by positivity) hOps hPayload

end DSPP.Sparse
