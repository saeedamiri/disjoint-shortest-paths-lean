import DSPP.Sparse.Promotion

open Classical

namespace DSPP.Sparse

open Logarithmic

noncomputable section

variable {V : Type*} {k : ℕ}

theorem count_inside_le_filled (R : Fin k → List V) (Q : V → Prop)
    (F : ∀ i, FilledInterval Q (R i)) (P : V → V → Prop) :
    count (fun u v => Q u ∧ Q v ∧ P u v) R ≤ count P (fun i => (F i).core) := by
  suffices hh : (count (fun u v => Q u ∧ Q v ∧ P u v) R : ℝ) ≤
      (count P (fun i => (F i).core) : ℝ) by exact_mod_cast hh
  simp only [count_real]
  apply Finset.sum_le_sum
  intro i _
  rw [(F i).arcSum_preserved _ (fun u v hn => by
    by_contra hq
    have hnot : ¬(Q u ∧ Q v ∧ P u v) := fun h => hq ⟨h.1, h.2.1⟩
    exact hn (by simp [indicator, hnot]))]
  exact arcSum_mono fun u v _ => indicator_mono fun h => h.2.2

theorem crosses_symm {P : V → Prop} {u v : V} (h : crosses P u v) : crosses P v u :=
  Ne.symm h

theorem crosses_imp_of_same {P Q : V → Prop} {u v : V}
    (hu : P u ↔ Q u) (hv : P v ↔ Q v) :
    crosses P u v → crosses Q u v := by
  simpa only [crosses, propext hu, propext hv] using (id : crosses Q u v → crosses Q u v)

theorem crosses_inside_or_outside {P Q : V → Prop} {u v : V}
    (hsub : ∀ v, P v → Q v) (hc : crosses P u v) :
    crosses Q u v ∨ (Q u ∧ Q v) := by
  by_cases hu : Q u
  · by_cases hv : Q v
    · exact Or.inr ⟨hu, hv⟩
    · exact Or.inl (fun he => hv (he ▸ hu))
  · by_cases hv : Q v
    · exact Or.inl (fun he => hu (he.symm ▸ hv))
    · exact (hc (propext ⟨fun h => (hu (hsub _ h)).elim, fun h => (hv (hsub _ h)).elim⟩)).elim

variable [Fintype V] [NeZero k]

def radialBound (k : ℕ) : ℕ := 500 * k * τ k

def incidenceBound (k : ℕ) : ℕ := 384 * k * τ k

omit [Fintype V] in
theorem promoted_radial_bound (x : V → Fin k → ℝ) (c : Fin k → ℝ)
    (R : Fin k → List V) {a r : ℝ} (ha : 0 < a) (hr : r < 2 * a)
    (F : ∀ i, FilledInterval (fun v => radius x c v ≤ 8 * a) (R i))
    (s : Fin k → ℝ) (hs : ∀ j, s j ≤ r) (J : Finset (Fin k))
    (hbase : radialCount x c r R ≤ 104 * k)
    (hstatus : ∀ j, changes (fun v => signedStatus (s j) (x v j - c j))
      (fun i => (F i).core) ≤ 192 * k)
    (hcard : (192 * k * τ k) * J.card ≤ sparseCrossingBound k) :
    count (crosses (inBox x c (chosenCutoffs r s J))) R ≤ radialBound k := by
  let r' := chosenCutoffs r s J
  let Q := fun v => radius x c v ≤ r
  let Q₈ := fun v => radius x c v ≤ 8 * a
  let P := inBox x c r'
  let B := fun j u v => signedStatus (s j) (x u j - c j) ≠ signedStatus (s j) (x v j - c j)
  let T := fun u v => ∃ j ∈ J, Q₈ u ∧ Q₈ v ∧ B j u v
  have hr' (j : Fin k) : r' j ≤ r := by
    by_cases hj : j ∈ J <;> simp [r', chosenCutoffs, hj, hs j]
  have hsub (v : V) (h : P v) : Q v :=
    (radius_le_iff x c v r).mpr fun j => (h j).trans (hr' j)
  have hbound : count (crosses P) R ≤ count (crosses Q) R + count T R := by
    apply count_bound_add
    intro u v hc
    rcases crosses_inside_or_outside hsub hc with he | ⟨hu, hv⟩
    · exact Or.inl he
    · right
      suffices hh : ∃ j ∈ J, B j u v by
        obtain ⟨j, hj, hb⟩ := hh
        exact ⟨j, hj, hu.trans (by linarith), hv.trans (by linarith), hb⟩
      by_contra! hh
      apply hc
      apply propext
      have he (j : Fin k) : signedStatus (r' j) (x u j - c j) =
          signedStatus (r' j) (x v j - c j) := by
        by_cases hj : j ∈ J
        · simpa only [r', chosenCutoffs, ite_eq_left hj] using not_ne_iff.mp (hh j hj)
        · have hu' := signedStatus_none.mpr ((radius_le_iff x c u r).mp hu j)
          have hv' := signedStatus_none.mpr ((radius_le_iff x c v r).mp hv j)
          simpa only [r', chosenCutoffs, ite_eq_right hj] using hu'.trans hv'.symm
      constructor <;> intro hp j
      · exact signedStatus_none.mp ((he j).symm.trans (signedStatus_none.mpr (hp j)))
      · exact signedStatus_none.mp ((he j).trans (signedStatus_none.mpr (hp j)))
  have hJ : count T R ≤ J.card * (192 * k) := by
    calc
      _ ≤ ∑ j ∈ J, count (fun u v => Q₈ u ∧ Q₈ v ∧ B j u v) R :=
        count_bound_union R J (fun j u v => Q₈ u ∧ Q₈ v ∧ B j u v) (fun _ _ h => h)
      _ ≤ ∑ _ ∈ J, 192 * k := Finset.sum_le_sum fun j _ =>
        (count_inside_le_filled R Q₈ F (B j)).trans (hstatus j)
      _ = _ := by simp
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hτ : (0 : ℝ) < τ k := by exact_mod_cast (show 0 < τ k by have := two_le_τ k; omega)
  have hceil : (sparseCrossingBound k : ℝ) ≤ 384 * k * harmonicReal k := by
    have hH := one_le_harmonicReal k
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
    have h := mul_le_mul hk' hH zero_le_one hk.le
    have ht := Nat.ceil_lt_add_one (show 0 ≤ 264 * (k : ℝ) * harmonicReal k by positivity)
    unfold sparseCrossingBound
    nlinarith only [h, ht]
  have hcard' : 192 * (k : ℝ) * (τ k : ℝ) * (J.card : ℝ) ≤ 384 * k * harmonicReal k := by
    have hh : ((192 * k * τ k) * J.card : ℕ) ≤ sparseCrossingBound k := hcard
    exact (by exact_mod_cast hh : 192 * (k : ℝ) * (τ k : ℝ) * (J.card : ℝ) ≤
      (sparseCrossingBound k : ℝ)).trans hceil
  have hp := mul_le_mul_of_nonneg_left (harmonic_le_tau_sq k) (show 0 ≤ 384 * (k : ℝ) by positivity)
  have hmul : (J.card : ℝ) * (192 * k) ≤ 384 * k * τ k := by
    apply le_of_mul_le_mul_left _ hτ
    nlinarith only [hcard', hp]
  have h₁ : count (crosses Q) R ≤ 104 * k := hbase
  have h₂ : (104 : ℝ) * k ≤ 116 * k * τ k := by
    have ht : (2 : ℝ) ≤ τ k := by exact_mod_cast two_le_τ k
    have hm := mul_le_mul_of_nonneg_left ht (show 0 ≤ (k : ℝ) by positivity)
    nlinarith only [hm, hk]
  have hc' : count (crosses P) R ≤ 104 * k + J.card * (192 * k) :=
    hbound.trans (Nat.add_le_add h₁ hJ)
  have hlim : 104 * k + J.card * (192 * k) ≤ radialBound k := by
    unfold radialBound
    suffices h : (104 : ℝ) * k + (J.card : ℝ) * (192 * k) ≤ 500 * k * τ k by exact_mod_cast h
    linarith only [hmul, h₂]
  exact hc'.trans hlim

/-- Realizes both signed tests at each cutoff and records the three crossing budgets. -/
structure CutAt (x : V → Fin k → ℝ) (c : Fin k → ℝ) (R : Fin k → List V) (a : ℝ) where
  cutoff : Fin k → ℝ
  priority : Equiv.Perm (Fin k)
  filling : ∀ i, FilledInterval (fun v => radius x c v ≤ 8 * a) (R i)
  lower : ∀ j, a / 2 < cutoff j
  upper : ∀ j, cutoff j < 2 * a
  generic : ∀ j, cutoff j ∉ levels x c
  radial : count (crosses (inBox x c cutoff)) R ≤ radialBound k
  total : changes (cutoffCode x c cutoff priority) (fun i => (filling i).core) ≤ sparseCrossingBound k
  each : ∀ j, incidentChanges (cutoffCode x c cutoff priority) (fun i => (filling i).core) j ≤
    incidenceBound k

theorem exists_cut (x : V → Fin k → ℝ) (c : Fin k → ℝ) (R : Fin k → List V)
    (hR : OnOwnerArcs x R) {a : ℝ} (ha : 0 < a) : Nonempty (CutAt x c R a) := by
  obtain ⟨F, r, σ, hr, hr', hrgen, hrad, htotal⟩ := commonCut x c R hR ha
  obtain ⟨s, hs⟩ := smallerCutoffs x c R hR ha F
  have hsmall (j : Fin k) : 0 ≤ s j ∧ s j ≤ r :=
    ⟨by linarith [(hs j).1], ((hs j).2.1.trans hr).le⟩
  obtain ⟨J, π, hbudget, heach⟩ := promote x c (fun i => (F i).core) r s hsmall
    (fun j => (hs j).2.2.2) σ
  have hj : (192 * k * τ k) * J.card ≤ sparseCrossingBound k :=
    (Nat.le_add_left _ _).trans (hbudget.trans htotal)
  refine ⟨⟨chosenCutoffs r s J, π, F, ?_, ?_, ?_, ?_, ?_, heach⟩⟩
  · intro j
    have ha' : a / 2 < r := by linarith
    by_cases he : j ∈ J <;> simp [chosenCutoffs, he, (hs j).1, ha']
  · intro j
    have hs' : s j < 2 * a := (hs j).2.1.trans (hr.trans hr')
    by_cases he : j ∈ J <;> simp [chosenCutoffs, he, hs', hr']
  · intro j
    by_cases he : j ∈ J <;> simp [chosenCutoffs, he, (hs j).2.2.1, hrgen]
  · exact promoted_radial_bound x c R ha hr' F s (fun j => (hsmall j).2) J hrad
      (fun j => (hs j).2.2.2) hj
  · exact (Nat.le_add_right _ _).trans (hbudget.trans htotal)

namespace CutAt

variable {x : V → Fin k → ℝ} {c : Fin k → ℝ} {R : Fin k → List V} {a : ℝ}

def code (C : CutAt x c R a) := cutoffCode x c C.cutoff C.priority

theorem code_zero (C : CutAt x c R a) (v : V) : C.code v = none ↔ inBox x c C.cutoff v :=
  cutoffCode_none

theorem radius_inner (C : CutAt x c R a) {v : V} (h : radius x c v ≤ a / 2) :
    inBox x c C.cutoff v :=
  fun j => ((radius_le_iff x c v _).mp h j).trans (C.lower j).le

theorem radius_outer (C : CutAt x c R a) {v : V} (h : inBox x c C.cutoff v) :
    radius x c v < 2 * a := by
  unfold radius
  rw [max_lt_iff]
  constructor
  · unfold posDeviation
    rw [Finset.sup'_lt_iff]
    exact fun j _ => (le_abs_self _).trans_lt ((h j).trans_lt (C.upper j))
  · unfold negDeviation
    rw [Finset.sup'_lt_iff]
    intro j _
    have h' := (neg_le_abs (x v j - c j)).trans_lt ((h j).trans_lt (C.upper j))
    linarith only [h']

theorem total_inside (C : CutAt x c R a) :
    count (fun u v => radius x c u ≤ 8 * a ∧ radius x c v ≤ 8 * a ∧ C.code u ≠ C.code v)
      R ≤ sparseCrossingBound k :=
  (count_inside_le_filled R _ C.filling _).trans C.total

theorem each_inside (C : CutAt x c R a) (j : Fin k) :
    count (fun u v => radius x c u ≤ 8 * a ∧ radius x c v ≤ 8 * a ∧
      (C.code u ≠ C.code v ∧ incident j (C.code u) (C.code v))) R ≤ incidenceBound k :=
  (count_inside_le_filled R _ C.filling _).trans (C.each j)

end CutAt

end

end DSPP.Sparse
