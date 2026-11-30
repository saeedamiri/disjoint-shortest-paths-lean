import DSPP.Logarithmic.Regions
import DSPP.Logarithmic.Balance

open Classical

namespace DSPP.Logarithmic

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]

/-- A description of a radial band restricted to a consecutive interval of signed codes. -/
def composite (x : V → Fin k → ℝ) (U : Finset V) (c : Fin k → ℝ)
    (lo hi : Option ℝ) (r : ℝ) (σ : Equiv.Perm (Fin k)) (p q : ℤ) : Finset V :=
  codeInterval (band U (radius x c) lo hi) (cutCode x c r σ) p q

def Nonnegative (o : Option ℝ) : Prop := o.elim True (fun r => 0 ≤ r)

def CenterFromInput (x : V → Fin k → ℝ) (c : Fin k → ℝ) : Prop :=
  ∀ j, ∃ v, x v j = c j

/-- The set of descriptions used by the construction before discretizing thresholds. -/
def Describable (x : V → Fin k → ℝ) (S : Finset V) : Prop :=
  Regular x S ∨ ∃ U c lo hi r σ p q, Regular x U ∧ CenterFromInput x c ∧
    Nonnegative lo ∧ Nonnegative hi ∧ 0 ≤ r ∧ -(k : ℤ) ≤ p ∧ p ≤ q ∧ q ≤ k ∧
    S = composite x U c lo hi r σ p q

omit [Fintype V] in
theorem describable_band {x : V → Fin k → ℝ} {U : Finset V} (hU : Regular x U)
    {c : Fin k → ℝ} (hc : CenterFromInput x c)
    {lo hi : Option ℝ} (hl : Nonnegative lo) (hh : Nonnegative hi) :
    Describable x (band U (radius x c) lo hi) := by
  right
  refine ⟨U, c, lo, hi, 0, Equiv.refl _, -(k : ℤ), k, hU, hc, hl, hh, le_rfl,
    le_rfl, by omega, le_rfl, ?_⟩
  exact (codeInterval_full _ x c 0 _).symm

omit [Fintype V] [DecidableEq V] in
theorem band_subset (U : Finset V) (ρ : V → ℝ) (lo hi : Option ℝ) :
    band U ρ lo hi ⊆ U := Finset.filter_subset _ _

omit [Fintype V] [DecidableEq V] in
theorem codeInterval_subset (U : Finset V) (f : V → ℤ) (p q : ℤ) :
    codeInterval U f p q ⊆ U := Finset.filter_subset _ _

omit [Fintype V] in
theorem Regular.single_code {x : V → Fin k → ℝ} {U : Finset V} (hU : Regular x U)
    (c : Fin k → ℝ) {r : ℝ} (hr : 0 ≤ r) (σ : Equiv.Perm (Fin k)) (p : ℤ)
    (hne : (codeInterval U (cutCode x c r σ) p p).Nonempty) :
    Regular x (codeInterval U (cutCode x c r σ) p p) := by
  by_cases hp : p = 0
  · subst p
    convert hU.core c r using 1
    ext v
    simp only [mem_codeInterval, mem_band, InBand, Option.elim_none, Option.elim_some, true_and]
    apply and_congr_right
    intro _
    rw [← cutCode_eq_zero_iff x c hr σ v]
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
  · obtain ⟨v, hv⟩ := hne
    have he : cutCode x c r σ v = p :=
      le_antisymm (mem_codeInterval.mp hv).2.2 (mem_codeInterval.mp hv).2.1
    obtain ⟨A, hA, hbox, _⟩ := nonzero_fiber_box x c hr σ (fun h => hp (he.symm.trans h))
    convert hU.filter_box A hA using 1
    ext w
    simp only [mem_codeInterval, Finset.mem_filter, ← hbox, he]
    constructor
    · rintro ⟨hw, h₁, h₂⟩
      exact ⟨hw, le_antisymm h₂ h₁⟩
    · rintro ⟨hw, h⟩
      exact ⟨hw, h.ge, h.le⟩

omit [Fintype V] [DecidableEq V] in
theorem shell_zero (x : V → Fin k → ℝ) (U : Finset V) (c : Fin k → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (σ : Equiv.Perm (Fin k)) (b : ℝ) :
    composite x U c (some r) (some b) r σ 0 0 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hb, h₁, h₂⟩ := mem_codeInterval.mp hv
  have he := (cutCode_eq_zero_iff x c hr σ v).mp (le_antisymm h₂ h₁)
  exact (not_lt_of_ge he) (mem_band.mp hb).2.1

omit [Fintype V] in
theorem Regular.shell_single_code {x : V → Fin k → ℝ} {U : Finset V} (hU : Regular x U)
    (c : Fin k → ℝ) {r : ℝ} (hr : 0 ≤ r) (σ : Equiv.Perm (Fin k)) (b : ℝ) {p : ℤ}
    (hne : (composite x U c (some r) (some b) r σ p p).Nonempty) :
    Regular x (composite x U c (some r) (some b) r σ p p) := by
  have hp : p ≠ 0 := by rintro rfl; simpa [shell_zero x U c hr σ b] using hne
  have he : composite x U c (some r) (some b) r σ p p =
      codeInterval (band U (radius x c) none (some b)) (cutCode x c r σ) p p := by
    ext v
    simp only [composite, mem_codeInterval, mem_band, InBand, Option.elim_some,
      Option.elim_none, true_and]
    constructor
    · rintro ⟨⟨hu, _, hb⟩, h₁, h₂⟩
      exact ⟨⟨hu, hb⟩, h₁, h₂⟩
    · rintro ⟨⟨hu, hb⟩, h₁, h₂⟩
      refine ⟨⟨hu, lt_of_not_ge fun hl => hp ?_, hb⟩, h₁, h₂⟩
      exact (le_antisymm h₂ h₁).symm.trans ((cutCode_eq_zero_iff x c hr σ v).mpr hl)
  rw [he] at hne ⊢
  exact (hU.core c b).single_code c hr σ p hne

/-- The simultaneous estimates at a chosen dyadic scale. -/
structure CutAt (x : V → Fin k → ℝ) (c : Fin k → ℝ) (R : Fin k → List V) (a : ℝ) where
  r : ℝ
  σ : Equiv.Perm (Fin k)
  filled : ∀ i, FilledInterval (fun v => radius x c v ≤ 4 * a) (R i)
  lower : a < r
  upper : r < 2 * a
  radial : radialCount x c r R ≤ cutBound k
  ordered : codeIncreaseCount x c r σ (fun i => (filled i).core) ≤ cutBound k

omit [DecidableEq V] in
theorem exists_cutAt (x : V → Fin k → ℝ) (c : Fin k → ℝ) (R : Fin k → List V)
    (hR : OnOwnerArcs x R) {a : ℝ} (ha : 0 < a) : Nonempty (CutAt x c R a) := by
  obtain ⟨F, r, σ, hl, hu, _, hb, hc⟩ := simultaneous_cut x c R hR ha
  exact ⟨⟨r, σ, F, hl, hu, hb, hc⟩⟩

omit [Fintype V] [DecidableEq V] [NeZero k] in
theorem sum_countArcs_le_add {P Q T : V → V → Prop} (R : Fin k → List V)
    (h : ∀ u v, P u v → Q u v ∨ T u v) :
    (∑ i, countArcs P (R i)) ≤ (∑ i, countArcs Q (R i)) + ∑ i, countArcs T (R i) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hreal : (countArcs P (R i) : ℝ) ≤ (countArcs Q (R i) : ℝ) + countArcs T (R i) := by
    simp only [countArcs_real, ← arcSum_add]
    apply arcSum_mono
    intro u v _
    apply indicator_le_add_of_imp
    exact h u v
  exact_mod_cast hreal

omit [Fintype V] [NeZero k] in
theorem total_newEnds_eq (R : Fin k → List V) (U S : Finset V) :
    (∑ i, newEnds U S (R i)) =
      ∑ i, countArcs (fun u v => u ∈ U ∧ v ∈ U ∧ crosses (fun w => w ∈ S) u v) (R i) := by
  unfold newEnds countArcs
  have same_decision (p : Prop) (d₁ d₂ : Decidable p) :
      (@decide p d₁ = true) ↔ (@decide p d₂ = true) := by
    rw [Subsingleton.elim d₁ d₂]
  refine Finset.sum_congr rfl fun i _ => List.countP_congr fun e _ => ?_
  exact same_decision (e.1 ∈ U ∧ e.2 ∈ U ∧ ((e.1 ∈ S) ≠ (e.2 ∈ S))) _ _

def HasRadialBound (x : V → Fin k → ℝ) (c : Fin k → ℝ) (R : Fin k → List V)
    (o : Option ℝ) : Prop :=
  o.elim True (fun r => radialCount x c r R ≤ cutBound k)

def RadialCross (ρ : V → ℝ) (o : Option ℝ) (u v : V) : Prop :=
  o.elim False (fun r => crosses (fun w => ρ w ≤ r) u v)

omit [Fintype V] [DecidableEq V] in
theorem radial_cross_bound {x : V → Fin k → ℝ} {c : Fin k → ℝ} {R : Fin k → List V}
    {o : Option ℝ} (ho : HasRadialBound x c R o) :
    (∑ i, countArcs (RadialCross (radius x c) o) (R i)) ≤ cutBound k := by
  cases o with
  | none =>
    have h (i : Fin k) : countArcs (RadialCross (radius x c) none) (R i) = 0 := by
      unfold countArcs
      change occurrences (arcs (R i)) (fun _ => False) = 0
      exact occurrences_zero fun _ _ => id
    simp [h]
  | some b => exact ho

omit [Fintype V] [DecidableEq V] in
theorem crosses_band {ρ : V → ℝ} {lo hi : Option ℝ} {u v : V}
    (h : crosses (fun w => InBand (ρ w) lo hi) u v) :
    RadialCross ρ lo u v ∨ RadialCross ρ hi u v := by
  cases lo <;> cases hi <;> simp only [InBand, RadialCross, crosses, Option.elim_none,
    Option.elim_some, true_and, and_true, ← not_le] at h ⊢ <;> tauto

theorem band_newEnds {x : V → Fin k → ℝ} {c : Fin k → ℝ} {R : Fin k → List V}
    (U : Finset V) {lo hi : Option ℝ} (hl : HasRadialBound x c R lo)
    (hh : HasRadialBound x c R hi) :
    (∑ i, newEnds U (band U (radius x c) lo hi) (R i)) ≤ 2 * cutBound k := by
  rw [total_newEnds_eq]
  refine (sum_countArcs_le_add R (Q := RadialCross (radius x c) lo)
    (T := RadialCross (radius x c) hi) fun u v h => ?_).trans ?_
  · apply crosses_band
    simpa only [crosses, mem_band, h.1, h.2.1, true_and] using h.2.2
  · have hl' := radial_cross_bound hl
    have hh' := radial_cross_bound hh
    omega

theorem composite_newEnds {x : V → Fin k → ℝ} {c : Fin k → ℝ} {R : Fin k → List V}
    {a : ℝ} (C : CutAt x c R a) (U : Finset V)
    {lo hi : Option ℝ} (hl : HasRadialBound x c R lo) (hh : HasRadialBound x c R hi)
    (hQ : ∀ v ∈ band U (radius x c) lo hi, radius x c v ≤ 4 * a) (p q : ℤ) :
    (∑ i, newEnds U (composite x U c lo hi C.r C.σ p q) (R i)) ≤ 8 * cutBound k := by
  let S := band U (radius x c) lo hi
  let f := cutCode x c C.r C.σ
  let P := fun u v => u ∈ U ∧ v ∈ U ∧ crosses (fun w => w ∈ S) u v
  let Q := fun u v => radius x c u ≤ 4 * a ∧ radius x c v ≤ 4 * a ∧
      crosses (fun w => p ≤ f w ∧ f w ≤ q) u v
  have hsplit : (∑ i, newEnds U (composite x U c lo hi C.r C.σ p q) (R i)) ≤
      (∑ i, countArcs P (R i)) + ∑ i, countArcs Q (R i) := by
    rw [total_newEnds_eq]
    apply sum_countArcs_le_add
    intro u v h
    rcases h with ⟨hu, hv, h⟩
    change ((u ∈ codeInterval S f p q) ≠ (v ∈ codeInterval S f p q)) at h
    by_cases hu' : u ∈ S <;> by_cases hv' : v ∈ S
    · exact Or.inr ⟨hQ u hu', hQ v hv', by
        simpa only [crosses, mem_codeInterval, hu', hv', true_and] using h⟩
    · exact Or.inl ⟨hu, hv, by simp [crosses, hu', hv']⟩
    · exact Or.inl ⟨hu, hv, by simp [crosses, hu', hv']⟩
    · simp only [mem_codeInterval, hu', hv', false_and, ne_self_iff_false] at h
  have hP : (∑ i, countArcs P (R i)) ≤ 2 * cutBound k := by
    rw [← total_newEnds_eq]
    exact band_newEnds U hl hh
  have hQc : (∑ i, countArcs Q (R i)) ≤ 4 * cutBound k + 2 * k :=
    total_crossing_interval_inside _ f p q R C.filled C.ordered
  have hk := le_cutBound k
  omega

end

end DSPP.Logarithmic
