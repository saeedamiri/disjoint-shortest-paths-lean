import DSPP.Sparse.CountingProviderExact
import DSPP.Sparse.CountingProviderPoly
import DSPP.Sparse.CountingAdapterSimulation
import QueryMachines.Poly

namespace DSPP.Sparse.CountingProvider

open Groundwork Groundwork.TM QueryMachines CountingAdapter

private theorem size_bits_le_len (bits : List Bool) : size bits ≤ len bits := by
  induction bits with
  | nil => decide
  | cons b bits ih =>
    have h : size (b :: bits) = size bits + 2 := by simp
    rw [h, len_cons, len_bool]
    omega

theorem size_wire_le_len (w : CountingQuery.Wire) : size w ≤ len w := by
  rcases w with ⟨i, w⟩ | (⟨i, w⟩ | (⟨⟨i, j⟩, w, v⟩ | ⟨⟨i, j⟩, w, v⟩))
  · have := size_bits_le_len w
    simp only [size_inl, size_prod, size_nat, len_inl, len_pair, len_nat]
    omega
  · have := size_bits_le_len w
    simp only [size_inr, size_inl, size_prod, size_nat, len_inr, len_inl, len_pair, len_nat]
    omega
  · have := size_bits_le_len w
    have := size_bits_le_len v
    simp only [size_inr, size_inl, size_prod, size_nat, len_inr, len_inl, len_pair, len_nat]
    omega
  · have := size_bits_le_len w
    have := size_bits_le_len v
    simp only [size_inr, size_prod, size_nat, len_inr, len_pair, len_nat]
    omega

def providerSpace (data : Record) (g P : ℕ) : ℕ := size data + 6 * (g + P) + 40

theorem provided_run {n k c x a g b : ℕ} (Q : PreparedQueries n k c x a g)
    (hv : (Q.plan.countingJoin Q.width Q.factors).network.Valid Q.budget 1)
    (w : CountingQuery.Wire) (v : ℤ) (h : (Q.wire b w).1 = some v) :
    program.Runs (encode Q, w) (price (Q.wire b) w) (providerSpace (encode Q) g Q.budget) v := by
  have hr := program_runs (encode Q) w v ((answer_agrees Q b w).trans h)
  have hAnswer := (Q.wire_value b w).symm.trans h
  have hSome : ((Q.plan.countingJoin Q.width Q.factors).network.wireAnswer w).isSome = true := by
    rw [hAnswer]
    rfl
  have hQuery := (size_wire_le_len w).trans (wire_word_le_valid hv w hSome)
  have hLen := answer_word_le hv hAnswer
  have hVal : size v ≤ 8 := by
    rw [len_int] at hLen
    rw [size_int]
    omega
  apply hr.mono (le_max_left _ _)
  unfold providerSpace
  omega

/-- The finite program takes the complete record as data. The scan is charged
through the length and retained size of that record in the tape estimate. -/
theorem exists_prepared_tape {α : Type} [Enc α]
    (M : QueryMachine CountingQuery.Wire ℤ α ℤ) (hM : M.PolyTimeSteps) :
    ∃ (tape : Host.FrIO) (degree : ℕ),
      ∀ {n k c x a g b : ℕ} (Q : PreparedQueries n k c x a g)
        (hv : (Q.plan.countingJoin Q.width Q.factors).network.Valid Q.budget 1)
        (input : α) (fuel : ℕ) (v : ℤ) (p : Profile),
        drive M (Q.wire b) fuel (M.init input) {} = some (v, p) →
        tape.Within (withIO [] (st (wd (encode Q, input) ++ []) [] [] []))
          (degree * (p.operations + 1) * (len (encode Q, input) + size (encode Q) +
            p.stateSize + providerSpace (encode Q) g Q.budget + 2) ^ degree)
          (withIO [true] (st (wd (some v : Option ℤ) ++ []) [] [] [])) := by
  obtain ⟨cert⟩ := QueryMachines.stPolyPlug _ _ _ _ _ M program hM ⟨inferInstance⟩
  let _ : IsPolyT (M.plug program) := cert
  obtain ⟨tape, d, hTape⟩ := exists_priced_simulation M program
  exact ⟨tape, d, fun Q hv input fuel v p hr =>
    hTape (encode Q) input _ fuel v p (providerSpace _ _ _) hr (provided_run Q hv)⟩

end DSPP.Sparse.CountingProvider
