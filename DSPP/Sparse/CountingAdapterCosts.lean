import DSPP.Sparse.SolverNetworkWork
import DSPP.Sparse.CountingAdapterRun
import QueryMachines.Runs
import ToTuring.EncLemmas

namespace DSPP.Sparse.CountingAdapter

open Groundwork QueryMachines

theorem wire_word_le (w : CountingQuery.Wire) :
    len w ≤ 3 * (EncodedGroupPlan.wireIndices w + EncodedGroupPlan.wirePayload w) + 23 := by
  have hIndex (i : ℕ) : i.size ≤ EncodedGroupPlan.indexBits i := by
    cases i with
    | zero => decide
    | succ i =>
      apply Nat.size_le.2
      exact ((Nat.log2_eq_iff (Nat.succ_ne_zero i)).mp rfl).2
  rcases w with ⟨i, w⟩ | (⟨i, w⟩ | (⟨⟨i, j⟩, w, v⟩ | ⟨⟨i, j⟩, w, v⟩))
  · simp only [len_inl, len_pair, len_nat, len_bools, EncodedGroupPlan.wireIndices, EncodedGroupPlan.wirePayload]
    have := hIndex i
    omega
  · simp only [len_inl, len_inr, len_pair, len_nat, len_bools, EncodedGroupPlan.wireIndices, EncodedGroupPlan.wirePayload]
    have := hIndex i
    omega
  · simp only [len_inl, len_inr, len_pair, len_nat, len_bools, EncodedGroupPlan.wireIndices, EncodedGroupPlan.wirePayload]
    have := hIndex i
    have := hIndex j
    omega
  · simp only [len_inr, len_pair, len_nat, len_bools, EncodedGroupPlan.wireIndices, EncodedGroupPlan.wirePayload]
    have := hIndex i
    have := hIndex j
    omega

theorem wire_word_le_valid {g P B : ℕ} {N : CountingNetwork g} (hN : N.Valid P B)
    (w : CountingQuery.Wire) (hw : (N.wireAnswer w).isSome = true) :
    len w ≤ 6 * (g + P) + 29 := by
  cases h : CountingQuery.decode (g := g) w with
  | none => simp [CountingNetwork.wireAnswer, h] at hw
  | some q =>
    have hq : (N.answer q).isSome = true := by simpa [CountingNetwork.wireAnswer, h] using hw
    have hi := EncodedGroupPlan.wireIndices_le w h
    have hp := N.queryPayload_le hN q hq
    rw [EncodedGroupPlan.decode_payload h] at hp
    exact (wire_word_le w).trans (by omega)

private theorem mem_of_legal {g : ℕ} {N : CountingNetwork g} {i : Fin g} {w : List Bool}
    (h : (decide (w.length = N.length i) && N.legal i w) = true) : w ∈ N.settings i := by
  rw [Bool.and_eq_true] at h
  exact (CountingNetwork.mem_settings N).mpr ⟨of_decide_eq_true h.1, h.2⟩

private theorem answer_abs_lt {g P B : ℕ} {N : CountingNetwork g} (hN : N.Valid P B)
    {q : CountingQuery g} {a : ℤ} (h : N.answer q = some a) : |a| < 2 ^ B := by
  cases q with
  | member i w =>
    simp only [CountingNetwork.answer] at h
    split at h
    · have hTwo : (2 : ℤ) ≤ 2 ^ B := by
        have hNat : (2 : ℕ) ^ 1 ≤ 2 ^ B :=
          Nat.pow_le_pow_right (by decide : 0 < 2) hN.positiveBitBudget
        exact_mod_cast hNat
      split at h <;> simp only [Option.some.injEq] at h <;> subst a <;> norm_num <;> omega
    · contradiction
  | weight i w =>
    simp only [CountingNetwork.answer] at h
    split at h
    next hh =>
      obtain rfl := Option.some.inj h
      exact hN.weightBound i w (mem_of_legal hh)
    next => contradiction
  | interaction i j w v =>
    simp only [CountingNetwork.answer] at h
    split at h
    next hh =>
      obtain rfl := Option.some.inj h
      exact hN.interactionBound i j hh.1 w (mem_of_legal hh.2.1) v (mem_of_legal hh.2.2)
    next => contradiction
  | factor i j w v =>
    simp only [CountingNetwork.answer] at h
    split at h
    next hh =>
      obtain rfl := Option.some.inj h
      exact hN.factorBound i j hh.1 w (mem_of_legal hh.2.1) v (mem_bitWords.mpr hh.2.2)
    next => contradiction

theorem answer_word_le {g P B : ℕ} {N : CountingNetwork g} (hN : N.Valid P B)
    {w : CountingQuery.Wire} {a : ℤ} (h : N.wireAnswer w = some a) : len a ≤ 3 * B + 5 := by
  have hAbs : |a| < (2 : ℤ) ^ B := by
    cases hq : CountingQuery.decode (g := g) w with
    | none => simp [CountingNetwork.wireAnswer, hq] at h
    | some q => exact answer_abs_lt hN (by simpa [CountingNetwork.wireAnswer, hq] using h)
  rw [← Int.natCast_natAbs] at hAbs
  have hSize : a.natAbs.size ≤ B := Nat.size_le.2 (by exact_mod_cast hAbs)
  rw [len_int]
  omega

theorem prepared_provider {n k c x a g b : ℕ} (Q : PreparedQueries n k c x a g)
    (hFit : Q.plan.Fits Q.factors b)
    (hN : (Q.plan.countingJoin Q.width Q.factors).network.Valid Q.budget 1) :
    let N := (Q.plan.countingJoin Q.width Q.factors).network
    let bound := EncodedGroupPlan.pricedQueryBound g Q.budget b Q.width
    (∀ w, (Q.wire b w).1 = N.wireAnswer w) ∧
    (∀ w z, (Q.wire b w).1 = some z → price (Q.wire b) w ≤ bound ∧
      len w ≤ 6 * (g + Q.budget) + 29 ∧ len z ≤ 8) := by
  dsimp only
  refine ⟨Q.wire_value b, ?_⟩
  intro w z h
  have hAnswer := (Q.wire_value b w).symm.trans h
  have hSome : ((Q.plan.countingJoin Q.width Q.factors).network.wireAnswer w).isSome = true := by
    rw [hAnswer]
    rfl
  exact ⟨max_le (EncodedGroupPlan.pricedQueryBound_pos _ _ _ _)
    (EncodedGroupPlan.wireQueryAnswer_work_valid hFit Q.width hN w hSome), wire_word_le_valid hN w hSome,
    by simpa using answer_word_le hN hAnswer⟩

/-- A certificate for a primitive on the shared finite alphabet. It preserves
the other stack contents and the data stored below its input. -/
def FragmentBound {α β : Type} [Enc α] [Enc β] (f : α → β) (degree : ℕ) : Prop :=
  ∃ P : TM.Fr, ∀ (x : α) (M A B N : List TM.Sym),
    P.Within (TM.st (wd x ++ M) A B N) (degree * (len x + 1) ^ degree)
      (TM.st (wd (f x) ++ M) A B N)

theorem FragmentBound.mono {α β : Type} [Enc α] [Enc β] {f : α → β} {d e : ℕ}
    (h : FragmentBound f d) (hle : d ≤ e) : FragmentBound f e := by
  obtain ⟨P, hP⟩ := h
  refine ⟨P, fun x M A B N => ?_⟩
  obtain ⟨n, hn, hr⟩ := hP x M A B N
  exact ⟨n, hn.trans (PB.bound_le hle hle), hr⟩

theorem PolyT.exists_fragmentBound {α β : Type} [Enc α] [Enc β] {f : α → β} (h : PolyT f) :
    ∃ d, FragmentBound f d := by
  obtain ⟨P, d, hP, _⟩ := h
  exact ⟨d, P, hP⟩

theorem exists_kernel_fragments {Q A α β : Type} [Enc Q] [Enc A] [Enc α] [Enc β]
    {M : QueryMachine Q A α β} (hM : M.PolyTimeSteps) :
    ∃ cert : QueryMachine.IsPolyQ M,
      letI := cert.enc
      ∃ d : ℕ, FragmentBound M.init d ∧ FragmentBound M.step d ∧ FragmentBound M.out d ∧
        FragmentBound M.ask d ∧ FragmentBound (fun p : M.σ × A => M.resume p.1 p.2) d := by
  obtain ⟨cert⟩ := hM
  let _ : Enc M.σ := cert.enc
  obtain ⟨di, hi⟩ := PolyT.exists_fragmentBound cert.init
  obtain ⟨ds, hs⟩ := PolyT.exists_fragmentBound cert.step
  obtain ⟨doUt, ho⟩ := PolyT.exists_fragmentBound cert.out
  obtain ⟨da, ha⟩ := PolyT.exists_fragmentBound cert.ask
  obtain ⟨dr, hr⟩ := PolyT.exists_fragmentBound cert.resume
  refine ⟨cert, di + ds + doUt + da + dr,
    hi.mono (by omega), hs.mono (by omega), ho.mono (by omega), ha.mono (by omega), hr.mono (by omega)⟩

theorem state_word_le {Q A α β : Type} [Enc Q] [Enc A] [Enc α] [Enc β]
    {M : QueryMachine Q A α β} (cert : QueryMachine.IsPolyQ M) (s : M.σ) (S : ℕ)
    (hs : size s ≤ S) : @len M.σ cert.enc s + 2 ≤ 7 * S := by
  let _ : Enc M.σ := cert.enc
  let _ : Carried M.σ := cert.carried
  exact (Carried.le s).trans (Nat.mul_le_mul_left _ hs)

/-- Compose the measured run with a stepped implementation of the wire
provider. The factor three pays for suspending and resuming each query. -/
theorem plug_measured_run {α C : Type} [HasSize C] (M : QueryMachine CountingQuery.Wire ℤ α ℤ)
    (R : Stepped (C × CountingQuery.Wire) ℤ) (context : C) (input : α)
    (wire : WireProvider) (fuel : ℕ) (v : ℤ) (p : Profile) (providerSpace : ℕ)
    (h : drive M wire fuel (M.init input) {} = some (v, p))
    (hProvider : ∀ q a, (wire q).1 = some a → R.Runs (context, q) (price wire q) providerSpace a) :
    (M.plug R).Runs (context, input) (3 * p.operations)
      (size context + p.stateSize + providerSpace + 1) v := by
  obtain ⟨own, L, hRun, hOperations, _⟩ := drive_trace M wire fuel (M.init input) {} v p h
  have hPlug := stPlug _ _ _ _ _ M R (fun q => (wire q).1) context input own
    p.stateSize providerSpace L v (price wire) hRun (fun q _ a ha => hProvider q a ha)
  have hQuerySum : (L.map fun q => price wire q + 2).sum ≤ 3 * (L.map (price wire)).sum := by
    clear hRun hOperations hPlug
    induction L with
    | nil => simp
    | cons q L ih =>
      have hq : 1 ≤ price wire q := le_max_left _ _
      simp only [List.map_cons, List.sum_cons] at *
      omega
  apply hPlug.mono _ le_rfl
  change p.operations = 0 + own + (L.map (price wire)).sum at hOperations
  omega

end DSPP.Sparse.CountingAdapter
