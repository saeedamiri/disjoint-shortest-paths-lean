import DSPP.Sparse.SolverJoin

namespace DSPP.Sparse

open scoped BigOperators

namespace CountingNetwork

variable {g P B : ℕ} (N : CountingNetwork g)

theorem capacity_le (hv : N.Valid P B) {i j : Fin g} (hne : i ≠ j) : N.capacity i j ≤ P :=
  (Finset.single_le_sum (fun t _ => Nat.zero_le (N.capacity i t))
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)).trans (hv.capacityBound i)

private theorem settingLen_of_legal {i : Fin g} {w : List Bool}
    (h : (decide (w.length = N.length i) && N.legal i w) = true) : w.length = N.length i :=
  of_decide_eq_true (Bool.and_eq_true.mp h).1

theorem queryPayload_le (hv : N.Valid P B) (q : CountingQuery g) (hq : (N.answer q).isSome = true) :
    EncodedGroupPlan.queryPayload q ≤ 2 * P := by
  cases q with
  | member i w =>
    simp only [answer] at hq
    split at hq
    next h =>
      change w.length ≤ 2 * P
      rw [h]
      have := hv.lengthBound i
      omega
    next => contradiction
  | weight i w =>
    simp only [answer] at hq
    split at hq
    next h =>
      change w.length ≤ 2 * P
      rw [settingLen_of_legal N h]
      have := hv.lengthBound i
      omega
    next => contradiction
  | interaction i j w v =>
    simp only [answer] at hq
    split at hq
    next h =>
      change w.length + v.length ≤ 2 * P
      rw [settingLen_of_legal N h.2.1, settingLen_of_legal N h.2.2]
      have hi := hv.lengthBound i
      have hj := hv.lengthBound j
      omega
    next => contradiction
  | factor i j w v =>
    simp only [answer] at hq
    split at hq
    next h =>
      change w.length + v.length ≤ 2 * P
      rw [settingLen_of_legal N h.2.1, h.2.2]
      have hi := hv.lengthBound i
      have hj := N.capacity_le hv h.1
      omega
    next => contradiction

end CountingNetwork

namespace EncodedGroupPlan

theorem wireIndices_le {g : ℕ} (w : CountingQuery.Wire) {q : CountingQuery g}
    (hd : CountingQuery.decode w = some q) : wireIndices w ≤ 2 * (g + 1) := by
  rcases w with ⟨i, w⟩ | (⟨i, w⟩ | (⟨⟨i, j⟩, w, v⟩ | ⟨⟨i, j⟩, w, v⟩))
  · by_cases hi : i < g
    · have h := Nat.log2_le_self i
      simp only [wireIndices, indexBits]
      omega
    · simp [CountingQuery.decode, hi] at hd
  · by_cases hi : i < g
    · have h := Nat.log2_le_self i
      simp only [wireIndices, indexBits]
      omega
    · simp [CountingQuery.decode, hi] at hd
  · by_cases hij : i < g ∧ j < g
    · have hi := Nat.log2_le_self i
      have hj := Nat.log2_le_self j
      simp only [wireIndices, indexBits]
      omega
    · simp [CountingQuery.decode, hij] at hd
  · by_cases hij : i < g ∧ j < g
    · have hi := Nat.log2_le_self i
      have hj := Nat.log2_le_self j
      simp only [wireIndices, indexBits]
      omega
    · simp [CountingQuery.decode, hij] at hd

def pricedQueryBound (groups budget dimensions width : ℕ) : ℕ :=
  5 + 2 * budget + 4 * (groups + 1) +
    queryUnitBound dimensions width (2 * budget) *
      (4 * (dimensions + width + 2 * budget + 2 * (groups + 1) + 1) ^ 2)

theorem pricedQueryBound_pos (groups budget dimensions width : ℕ) :
    1 ≤ pricedQueryBound groups budget dimensions width := by unfold pricedQueryBound; omega

theorem wireQueryAnswer_work_valid {n k c x a g b P B : ℕ} {E : EncodedFactors n k c x a}
    {Q : EncodedGroupPlan c x g} (hFit : Q.Fits E b) (width : ℕ)
    (hValid : (Q.countingJoin width E).network.Valid P B) (w : CountingQuery.Wire)
    (hAns : ((Q.countingJoin width E).network.wireAnswer w).isSome = true) :
    (Q.wireQueryAnswer E width b w).2 ≤ pricedQueryBound g P b width := by
  let N := (Q.countingJoin width E).network
  have hDecode : ∃ q : CountingQuery g, CountingQuery.decode w = some q ∧ (N.answer q).isSome = true := by
    change ((CountingQuery.decode w).bind N.answer).isSome = true at hAns
    cases h : CountingQuery.decode (g := g) w with
    | none => simp [h] at hAns
    | some q => exact ⟨q, rfl, by simpa [h] using hAns⟩
  obtain ⟨q, hd, hq⟩ := hDecode
  have hPayload : wirePayload w ≤ 2 * P := (decode_payload hd) ▸ N.queryPayload_le hValid q hq
  have hIndices := wireIndices_le w hd
  have hHeader : headerWork g w ≤ 5 + 2 * P + 4 * (g + 1) := by
    have hg := Nat.log2_le_self g
    unfold headerWork indexBits
    omega
  have hUnit : queryUnitBound b width (wirePayload w) ≤ queryUnitBound b width (2 * P) := by
    unfold queryUnitBound
    gcongr
    exact nodeWork_mono le_rfl hPayload
  have hBit : recordBitWork b width w ≤ 4 * (b + width + 2 * P + 2 * (g + 1) + 1) ^ 2 := by
    unfold recordBitWork
    gcongr
  exact (wireQueryAnswer_work hFit width w).trans (Nat.add_le_add hHeader (Nat.mul_le_mul hUnit hBit))

end EncodedGroupPlan
end DSPP.Sparse
