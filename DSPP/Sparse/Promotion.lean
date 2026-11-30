import DSPP.Sparse.CommonCut

open Classical

namespace DSPP.Sparse

open Logarithmic

noncomputable section

variable {V : Type*} {k : ℕ}

theorem count_partition (R : Fin k → List V) (P Q : V → V → Prop) :
    count P R = count (fun u v => P u v ∧ Q u v) R +
      count (fun u v => P u v ∧ ¬Q u v) R := by
  suffices hh : (count P R : ℝ) = (count (fun u v => P u v ∧ Q u v) R : ℝ) +
      (count (fun u v => P u v ∧ ¬Q u v) R : ℝ) by exact_mod_cast hh
  simp only [count_real, ← Finset.sum_add_distrib, ← arcSum_add]
  apply Finset.sum_congr rfl
  intro i _
  apply arcSum_congr
  intro u v _
  by_cases hp : P u v <;> by_cases hq : Q u v <;> simp [indicator, hp, hq]

theorem front_order (σ : Equiv.Perm (Fin k)) (j : Fin k) :
    ∃ π : Equiv.Perm (Fin k), (∀ i, i ≠ j → π j < π i) ∧
      ∀ i q, i ≠ j → q ≠ j → (π i < π q ↔ σ i < σ q) := by
  let w := fun i : Fin k => if i = j then (0 : ℝ) else -((σ i : ℕ) : ℝ) - 1
  obtain ⟨π, hπ⟩ := exists_decreasing_rank w
  refine ⟨π, fun i hi => ?_, fun i q hi hq => ?_⟩
  · by_contra! h
    have h' := hπ i j h
    simp [w, hi] at h'
    have hn : (0 : ℝ) ≤ ((σ i : ℕ) : ℝ) := by positivity
    linarith
  · have hlt (u v : Fin k) (h : w v < w u) : π u < π v := by
      by_contra! hn
      exact (not_le_of_gt h) (hπ v u hn)
    constructor
    · intro h
      rcases lt_trichotomy (σ i) (σ q) with h' | h' | h'
      · exact h'
      · have : i = q := σ.injective h'
        simp [this] at h
      · have h' : (σ q : ℕ) < (σ i : ℕ) := h'
        have hreal : ((σ q : ℕ) : ℝ) < ((σ i : ℕ) : ℝ) := by exact_mod_cast h'
        have hrev : w i < w q := by
          dsimp only [w]
          rw [ite_eq_right hi, ite_eq_right hq]
          linarith only [hreal]
        exact (lt_asymm h (hlt q i hrev)).elim
    · intro h
      have h' : (σ i : ℕ) < (σ q : ℕ) := h
      have hreal : ((σ i : ℕ) : ℝ) < ((σ q : ℕ) : ℝ) := by exact_mod_cast h'
      apply hlt
      dsimp only [w]
      rw [ite_eq_right hi, ite_eq_right hq]
      linarith only [hreal]

theorem signedCode_of_promotion {s t : Fin k → Option Bool} {j : Fin k}
    {σ π : Equiv.Perm (Fin k)}
    (hfront : ∀ i, i ≠ j → π j < π i)
    (horder : ∀ i q, i ≠ j → q ≠ j → (π i < π q ↔ σ i < σ q))
    (hrest : ∀ i, i ≠ j → s i = t i)
    (hpreserve : ∀ b, s j = some b → t j = some b) :
    (∀ b, t j = some b → signedCode t π = some (j, b)) ∧
      (t j = none → signedCode t π = signedCode s σ ∧
        ∀ b, signedCode s σ ≠ some (j, b)) := by
  constructor
  · intro b hb
    apply signedCode_some.mpr
    refine ⟨hb, fun i hi => ?_⟩
    by_cases he : i = j
    · simp [he] at hi
    · exact (lt_asymm hi (hfront i he)).elim
  · intro ht
    have hs : s j = none := by
      cases hb : s j with
      | none => rfl
      | some b => simpa [ht] using hpreserve b hb
    have hnot (b : Bool) : signedCode s σ ≠ some (j, b) := by
      intro he
      have hh := (signedCode_some.mp he).1
      rw [hs] at hh
      contradiction
    refine ⟨?_, hnot⟩
    cases he : signedCode s σ with
    | none =>
      apply signedCode_none.mpr
      intro i
      by_cases hi : i = j
      · exact hi ▸ ht
      · rw [← hrest i hi]
        exact signedCode_none.mp he i
    | some p =>
      obtain ⟨i, b⟩ := p
      have hi : i ≠ j := by intro h; exact hnot b (h ▸ he)
      obtain ⟨hb, hearlier⟩ := signedCode_some.mp he
      refine signedCode_some.mpr ⟨(hrest i hi) ▸ hb, fun q hq => ?_⟩
      by_cases hqj : q = j
      · exact hqj ▸ ht
      · rw [← hrest q hqj]
        exact hearlier q ((horder q i hqj hi).mp hq)

def incident (j : Fin k) (a b : Code k) : Prop :=
  ∃ s : Bool, a = some (j, s) ∨ b = some (j, s)

theorem promotion_step {s t : V → Fin k → Option Bool} {j : Fin k}
    {σ π : Equiv.Perm (Fin k)}
    (hfront : ∀ i, i ≠ j → π j < π i)
    (horder : ∀ i q, i ≠ j → q ≠ j → (π i < π q ↔ σ i < σ q))
    (hrest : ∀ v i, i ≠ j → s v i = t v i)
    (hpreserve : ∀ v b, s v j = some b → t v j = some b)
    {u v : V} (hne : signedCode (t u) π ≠ signedCode (t v) π) :
    (signedCode (s u) σ ≠ signedCode (s v) σ ∧
      ¬incident j (signedCode (s u) σ) (signedCode (s v) σ)) ∨ t u j ≠ t v j := by
  by_cases ht : t u j = t v j
  · left
    have hu := signedCode_of_promotion hfront horder (hrest u) (hpreserve u)
    have hv := signedCode_of_promotion hfront horder (hrest v) (hpreserve v)
    cases he : t u j with
    | none =>
      obtain ⟨hu₁, hu₂⟩ := hu.2 he
      obtain ⟨hv₁, hv₂⟩ := hv.2 (ht.symm.trans he)
      rw [hu₁, hv₁] at hne
      exact ⟨hne, fun ⟨b, hb⟩ => hb.elim (hu₂ b) (hv₂ b)⟩
    | some b => exact (hne ((hu.1 b he).trans (hv.1 b (ht.symm.trans he)).symm)).elim
  · exact Or.inr ht

def incidentChanges (f : V → Code k) (R : Fin k → List V) (j : Fin k) : ℕ :=
  count (fun u v => f u ≠ f v ∧ incident j (f u) (f v)) R

theorem promotion_count {s t : V → Fin k → Option Bool} {j : Fin k}
    {σ π : Equiv.Perm (Fin k)}
    (hfront : ∀ i, i ≠ j → π j < π i)
    (horder : ∀ i q, i ≠ j → q ≠ j → (π i < π q ↔ σ i < σ q))
    (hrest : ∀ v i, i ≠ j → s v i = t v i)
    (hpreserve : ∀ v b, s v j = some b → t v j = some b)
    (R : Fin k → List V) :
    changes (fun v => signedCode (t v) π) R +
      incidentChanges (fun v => signedCode (s v) σ) R j ≤
      changes (fun v => signedCode (s v) σ) R + changes (fun v => t v j) R := by
  let P := fun u v => signedCode (s u) σ ≠ signedCode (s v) σ
  let Q := fun u v => incident j (signedCode (s u) σ) (signedCode (s v) σ)
  let T := fun u v => t u j ≠ t v j
  have h := count_bound_add R (Q := fun u v => P u v ∧ ¬Q u v) (T := T)
    (fun _ _ h => promotion_step hfront horder hrest hpreserve h)
  have he := count_partition R P Q
  change changes (fun v => signedCode (t v) π) R ≤ _ at h
  change changes (fun v => signedCode (t v) π) R +
      count (fun u v => P u v ∧ Q u v) R ≤ count P R + count T R
  omega

def chosenCutoffs (large : ℝ) (small : Fin k → ℝ) (J : Finset (Fin k)) (j : Fin k) :=
  if j ∈ J then small j else large

/-- A finite minimum with a penalty for each reduced cutoff implements the descending
promotion argument and bounds the number of distinct reduced coordinates. -/
theorem promote (x : V → Fin k → ℝ) (c : Fin k → ℝ) (R : Fin k → List V)
    (large : ℝ) (small : Fin k → ℝ) (hsmall : ∀ j, 0 ≤ small j ∧ small j ≤ large)
    (hchange : ∀ j, changes (fun v => signedStatus (small j) (x v j - c j)) R ≤ 192 * k)
    (σ : Equiv.Perm (Fin k)) :
    ∃ (J : Finset (Fin k)) (π : Equiv.Perm (Fin k)),
      let r := chosenCutoffs large small J
      (changes (cutoffCode x c r π) R + (192 * k * τ k) * J.card ≤
        changes (cutoffCode x c (fun _ => large) σ) R) ∧
      ∀ j, incidentChanges (cutoffCode x c r π) R j ≤ 384 * k * τ k := by
  let β := Finset (Fin k) × Equiv.Perm (Fin k)
  let cost := fun (q : β) => changes (cutoffCode x c (chosenCutoffs large small q.1) q.2) R +
    (192 * k * τ k) * q.1.card
  obtain ⟨q, _, hq⟩ := Finset.exists_min_image (Finset.univ : Finset β) cost Finset.univ_nonempty
  rcases q with ⟨J, π⟩
  refine ⟨J, π, ?_, ?_⟩
  · have h := hq (∅, σ) (Finset.mem_univ _)
    have he : chosenCutoffs large small ∅ = fun _ => large := by
      funext i
      simp [chosenCutoffs]
    simpa [cost, he] using h
  · intro j
    obtain ⟨π', hf, ho⟩ := front_order π j
    let J' := insert j J
    let s := fun v i => signedStatus (chosenCutoffs large small J i) (x v i - c i)
    let t := fun v i => signedStatus (chosenCutoffs large small J' i) (x v i - c i)
    have ht (v : V) : t v j = signedStatus (small j) (x v j - c j) := by
      simp [t, J', chosenCutoffs]
    have hstep := promotion_count (s := s) (t := t) hf ho
      (fun v i hi => by simp [s, t, J', chosenCutoffs, hi]) (fun v b hb => by
        rw [ht]
        apply signedStatus_persists (hsmall j).1 _ hb
        by_cases hj : j ∈ J <;> simp [chosenCutoffs, hj, (hsmall j).2]) R
    simp only [ht] at hstep
    have hmin := hq (J', π') (Finset.mem_univ _)
    change changes (fun v => signedCode (s v) π) R + (192 * k * τ k) * J.card ≤
      changes (fun v => signedCode (t v) π') R + (192 * k * τ k) * J'.card at hmin
    have hcard := Nat.mul_le_mul_left (192 * k * τ k) (Finset.card_insert_le (s := J) (a := j))
    rw [Nat.mul_add, Nat.mul_one] at hcard
    change (192 * k * τ k) * J'.card ≤ (192 * k * τ k) * J.card + (192 * k * τ k) at hcard
    have hτ : 192 * k ≤ 192 * k * τ k := by
      simpa using Nat.mul_le_mul_left (192 * k) (show 1 ≤ τ k by have := two_le_τ k; omega)
    have hc := hchange j
    change incidentChanges (fun v => signedCode (s v) π) R j ≤ _
    rw [show 384 * k * τ k = 2 * (192 * k * τ k) by ring]
    omega

end

end DSPP.Sparse
