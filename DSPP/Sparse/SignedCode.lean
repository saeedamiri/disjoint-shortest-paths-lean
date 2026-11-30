import DSPP.Sparse.HarmonicPriority

open Classical

namespace DSPP.Sparse

open Logarithmic

noncomputable section

variable {k : ℕ}

/-- `none` denotes the box. A nonzero code records a coordinate and its violated side. -/
abbrev Code (k : ℕ) := Option (Fin k × Bool)

def signedStatus (r z : ℝ) : Option Bool :=
  if r < z then some true else if r < -z then some false else none

theorem signedStatus_true {r z : ℝ} : signedStatus r z = some true ↔ r < z := by
  by_cases h : r < z
  · simp [signedStatus, h]
  · by_cases h' : r < -z <;> simp [signedStatus, h, h']

theorem signedStatus_false {r z : ℝ} (hr : 0 ≤ r) :
    signedStatus r z = some false ↔ r < -z := by
  by_cases h : r < -z
  · have hn : ¬r < z := by linarith
    simp [signedStatus, h, hn]
  · by_cases h' : r < z <;> simp [signedStatus, h, h']

theorem signedStatus_none {r z : ℝ} : signedStatus r z = none ↔ |z| ≤ r := by
  unfold signedStatus
  split_ifs with h h' <;> simp_all [abs_le] <;> linarith

theorem signedStatus_persists {r s z : ℝ} (hs : 0 ≤ s) (h : s ≤ r) {b : Bool}
    (hb : signedStatus r z = some b) : signedStatus s z = some b := by
  cases b
  · exact (signedStatus_false hs).2 (h.trans_lt ((signedStatus_false (hs.trans h)).1 hb))
  · exact signedStatus_true.2 (h.trans_lt (signedStatus_true.1 hb))

def signSet (state : Fin k → Option Bool) (b : Bool) : Finset (Fin k) :=
  Finset.univ.filter fun j => state j = some b

def deviationSet (z : Fin k → ℝ) (r : ℝ) : Finset (Fin k) :=
  Finset.univ.filter fun j => r < z j

theorem signSet_true (z : Fin k → ℝ) (r : ℝ) :
    signSet (fun j => signedStatus r (z j)) true = deviationSet z r := by
  ext j
  simp [signSet, deviationSet, signedStatus_true]

theorem signSet_false (z : Fin k → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    signSet (fun j => signedStatus r (z j)) false = deviationSet (fun j => -z j) r := by
  ext j
  simp [signSet, deviationSet, signedStatus_false hr]

def active (state : Fin k → Option Bool) : Finset (Fin k) :=
  Finset.univ.filter fun j => state j ≠ none

def signedCode (state : Fin k → Option Bool) (σ : Equiv.Perm (Fin k)) : Code k :=
  (priorityFirst σ (active state)).bind fun j => (state j).map (fun b => (j, b))

theorem signedCode_some {state : Fin k → Option Bool} {σ : Equiv.Perm (Fin k)}
    {j : Fin k} {b : Bool} : signedCode state σ = some (j, b) ↔
      state j = some b ∧ ∀ i, σ i < σ j → state i = none := by
  unfold signedCode
  cases he : priorityFirst σ (active state) with
  | none =>
    have h := priorityFirst_eq_none.mp he
    have hj : state j = none := by
      have hn : j ∉ active state := by simp [h]
      simpa [active] using hn
    simp [hj]
  | some i =>
    have hi := priorityFirst_eq_some.mp he
    have hia : state i ≠ none := (Finset.mem_filter.mp hi.1).2
    cases hs : state i with
    | none => exact (hia hs).elim
    | some bi =>
      simp only [Option.bind_some, hs, Option.map_some, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨hs, fun j hj => by
          by_contra hn
          have hm : j ∈ active state := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
          exact (not_le_of_gt hj) (hi.2 j hm)⟩
      · rintro ⟨hj, hmin⟩
        have hfirst : IsFirst σ (active state) j := by
          refine ⟨by simp [active, hj], fun a ha => ?_⟩
          by_contra! hlt
          exact (Finset.mem_filter.mp ha).2 (hmin a hlt)
        have hij := hi.eq hfirst
        subst j
        simp_all

theorem signedCode_none {state : Fin k → Option Bool} {σ : Equiv.Perm (Fin k)} :
    signedCode state σ = none ↔ ∀ j, state j = none := by
  unfold signedCode
  cases he : priorityFirst σ (active state) with
  | none =>
    have h := priorityFirst_eq_none.mp he
    simp only [Option.bind_none, true_iff]
    intro j
    have hn : j ∉ active state := by simp [h]
    simpa [active] using hn
  | some j =>
    have hj := (Finset.mem_filter.mp (priorityFirst_eq_some.mp he).1).2
    cases hs : state j with
    | none => exact (hj hs).elim
    | some b =>
      simp only [Option.bind_some, hs, Option.map_some, reduceCtorEq, false_iff]
      exact fun ha => hj (ha j)

theorem first_sign_of_signedCode {state : Fin k → Option Bool} {σ : Equiv.Perm (Fin k)}
    {j : Fin k} {b : Bool} (h : signedCode state σ = some (j, b)) :
    priorityFirst σ (signSet state b) = some j := by
  obtain ⟨hj, hmin⟩ := signedCode_some.mp h
  apply priorityFirst_eq_some.mpr
  refine ⟨by simp [signSet, hj], fun i hi => ?_⟩
  by_contra! hlt
  have he := (Finset.mem_filter.mp hi).2
  rw [hmin i hlt] at he
  contradiction

theorem signedCode_eq_of_first_sign_eq {s t : Fin k → Option Bool} {σ : Equiv.Perm (Fin k)}
    (h : ∀ b : Bool, priorityFirst σ (signSet s b) = priorityFirst σ (signSet t b)) :
    signedCode s σ = signedCode t σ := by
  cases hs : signedCode s σ with
  | none =>
    symm
    apply signedCode_none.mpr
    have hn := signedCode_none.mp hs
    intro j
    cases ht : t j with
    | none => rfl
    | some b =>
      have hempty : signSet s b = ∅ := by ext i; simp [signSet, hn i]
      have hte := priorityFirst_eq_none.mp ((h b).symm.trans (by simp [hempty]))
      have hj : j ∈ signSet t b := by simp [signSet, ht]
      simp [hte] at hj
  | some p =>
    obtain ⟨j, b⟩ := p
    have hmin := (signedCode_some.mp hs).2
    symm
    apply signedCode_some.mpr
    have hj := priorityFirst_eq_some.mp ((h b).symm.trans (first_sign_of_signedCode hs))
    refine ⟨by simpa [signSet] using hj.1, fun i hi => ?_⟩
    cases ht : t i with
    | none => rfl
    | some bi =>
      have hia : i ∈ signSet t bi := by simp [signSet, ht]
      let a := first σ (signSet t bi) ⟨i, hia⟩
      have ha := first_isFirst σ (signSet t bi) ⟨i, hia⟩
      have hal : σ a < σ j := (ha.2 i hia).trans_lt hi
      have ha' := priorityFirst_eq_some.mp ((h bi).trans (priorityFirst_eq_some.mpr ha))
      have hsa : s a = some bi := (Finset.mem_filter.mp ha'.1).2
      rw [hmin a hal] at hsa
      contradiction

theorem indicator_signedCode_change (s t : Fin k → Option Bool) (σ : Equiv.Perm (Fin k)) :
    indicator (signedCode s σ ≠ signedCode t σ) ≤
      indicator (priorityFirst σ (signSet s true) ≠ priorityFirst σ (signSet t true)) +
      indicator (priorityFirst σ (signSet s false) ≠ priorityFirst σ (signSet t false)) := by
  apply indicator_le_add_of_imp
  contrapose!
  rintro ⟨ht, hf⟩
  exact signedCode_eq_of_first_sign_eq fun b => by cases b <;> assumption

variable {V : Type*}

def cutoffCode (x : V → Fin k → ℝ) (c r : Fin k → ℝ) (σ : Equiv.Perm (Fin k)) (v : V) :
    Code k :=
  signedCode (fun j => signedStatus (r j) (x v j - c j)) σ

def inBox (x : V → Fin k → ℝ) (c r : Fin k → ℝ) (v : V) : Prop :=
  ∀ j, |x v j - c j| ≤ r j

theorem cutoffCode_none {x : V → Fin k → ℝ} {c r : Fin k → ℝ} {σ : Equiv.Perm (Fin k)} {v : V} :
    cutoffCode x c r σ v = none ↔ inBox x c r v := by
  rw [cutoffCode, signedCode_none, inBox]
  simp_rw [signedStatus_none]

end

end DSPP.Sparse
