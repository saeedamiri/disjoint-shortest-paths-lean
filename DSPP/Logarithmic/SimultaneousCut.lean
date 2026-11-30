import DSPP.Logarithmic.OrderedAverage
import DSPP.Logarithmic.Crossings

open Classical

namespace DSPP.Logarithmic

noncomputable section

variable {V : Type*} [Fintype V] {k : ℕ} [NeZero k]

def harmonicReal (k : ℕ) : ℝ := ∑ j : Fin k, (((j : ℕ) : ℝ) + 1)⁻¹

theorem one_le_harmonicReal (k : ℕ) [NeZero k] : 1 ≤ harmonicReal k := by
  unfold harmonicReal
  simpa using Finset.single_le_sum (f := fun j : Fin k => (((j : ℕ) : ℝ) + 1)⁻¹)
    (fun j _ => by positivity) (Finset.mem_univ 0)

def cutBound (k : ℕ) : ℕ := ⌈42 * (k : ℝ) * harmonicReal k⌉₊

theorem harmonicReal_eq (k : ℕ) : harmonicReal k = (harmonic k : ℝ) := by
  rw [harmonicReal, Fin.sum_univ_eq_sum_range (fun j : ℕ => ((j : ℝ) + 1)⁻¹),
    harmonic, Rat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Nat.cast_add, Nat.cast_one]

theorem le_cutBound (k : ℕ) [NeZero k] : k ≤ cutBound k := by
  have h₁ : (k : ℝ) ≤ 42 * (k : ℝ) * harmonicReal k := by
    have h₂ := mul_nonneg (by positivity : (0 : ℝ) ≤ k)
      (sub_nonneg.mpr (one_le_harmonicReal k))
    nlinarith only [h₂, (by positivity : (0 : ℝ) ≤ k)]
  have h : (k : ℝ) ≤ (cutBound k : ℝ) := h₁.trans (Nat.le_ceil _)
  exact_mod_cast h

theorem cutBound_le_log2 (k : ℕ) [NeZero k] : cutBound k ≤ 42 * k * (k.log2 + 2) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne k))
  have hp : (k : ℝ) < 2 ^ (k.log2 + 1) := by exact_mod_cast (Nat.lt_log2_self (n := k))
  have hlog := (Real.log_lt_log hk hp).le
  rw [Real.log_pow] at hlog
  have hm : Real.log (k : ℝ) ≤ (k.log2 : ℝ) + 1 := by
    have h2 : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hm := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (↑(k.log2 + 1) : ℝ))
    simpa using hlog.trans hm
  have hH : harmonicReal k ≤ (k.log2 : ℝ) + 2 := by
    rw [harmonicReal_eq]
    linarith [harmonic_le_one_add_log k]
  unfold cutBound
  apply Nat.ceil_le.mpr
  push_cast
  exact mul_le_mul_of_nonneg_left hH (by positivity)

def OnOwnerArcs (x : V → Fin k → ℝ) (Rs : Fin k → List V) : Prop :=
  ∀ i, (Rs i).IsChain fun u v =>
    (∀ j, x v j - x u j ≤ x v i - x u i) ∧ 0 ≤ x v i - x u i

def levels (x : V → Fin k → ℝ) (c : Fin k → ℝ) : Finset ℝ :=
  (Finset.univ.image (radius x c)) ∪
  (Finset.univ : Finset (V × Fin k)).image (fun e => x e.1 e.2 - c e.2) ∪
  (Finset.univ : Finset (V × Fin k)).image (fun e => -(x e.1 e.2 - c e.2)) ∪
  (Finset.univ : Finset (V × Fin k)).image (fun e => |x e.1 e.2 - c e.2|)

theorem radius_mem_levels (x : V → Fin k → ℝ) (c : Fin k → ℝ) (u : V) :
    radius x c u ∈ levels x c := by simp [levels]

theorem signed_mem_levels (x : V → Fin k → ℝ) (c : Fin k → ℝ) (u : V) (j : Fin k) :
    x u j - c j ∈ levels x c ∧ -(x u j - c j) ∈ levels x c := by
  unfold levels
  exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (u, j))))),
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (u, j))))⟩

theorem abs_mem_levels (x : V → Fin k → ℝ) (c : Fin k → ℝ) (u : V) (j : Fin k) :
    |x u j - c j| ∈ levels x c :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (u, j)))

def cutCode (x : V → Fin k → ℝ) (c : Fin k → ℝ) (r : ℝ) (σ : Equiv.Perm (Fin k)) (u : V) : ℤ :=
  code (fun j => x u j - c j) r σ

theorem radial_avg_path (x : V → Fin k → ℝ) (c : Fin k → ℝ) (i : Fin k)
    (R : List V) (hR : R.IsChain fun u v =>
      (∀ j, x v j - x u j ≤ x v i - x u i) ∧ 0 ≤ x v i - x u i)
    {a : ℝ} (ha : 0 < a) (grid : RadiusGrid a (2 * a) (levels x c))
    (F : FilledInterval (fun u => radius x c u ≤ 2 * a) R) :
    grid.weighted (fun r => crossingCount (fun u => radius x c u ≤ r) R) ≤ 26 * a := by
  have hab : a < 2 * a := by linarith
  have hext : grid.weighted (fun r => crossingCount (fun u => radius x c u ≤ r) R) ≤
      grid.weighted (fun r => crossingCount (fun u => radius x c u ≤ r) F.core) + 2 * a := by
    have h := grid.weighted_mono (fun r => crossingCount (fun u => radius x c u ≤ r) R)
      (fun r => crossingCount (fun u => radius x c u ≤ r) F.core + 2) hab
      (fun _ _ hr _ => F.crossingCount_le fun _ hu => hu.trans hr.le)
    rw [grid.weighted_add, grid.weighted_const hab] at h
    linarith
  have hins : grid.weighted (fun r => crossingCount (fun u => radius x c u ≤ r) F.core) ≤
      arcSum (fun u v => |radius x c v - radius x c u|) F.core := by
    unfold crossingCount crosses
    rw [grid.weighted_arcSum hab]
    exact arcSum_mono fun u v _ => grid.weighted_radial_arc hab
      (radius_mem_levels x c u) (radius_mem_levels x c v)
  have hvar : arcSum (fun u v => |radius x c v - radius x c u|) F.core ≤ 24 * a := by
    cases hf : F.core with
    | nil => simp; positivity
    | cons u T =>
      obtain ⟨hu, hv⟩ := F.core_ends hf
      have hc := F.core_chain hR
      rw [hf] at hc
      linarith [radial_variation x c i u T (2 * a) hc hu hv]
  linarith

theorem ordered_avg_path (x : V → Fin k → ℝ) (c : Fin k → ℝ) (i : Fin k)
    (R : List V) (hR : R.IsChain fun u v =>
      (∀ j, x v j - x u j ≤ x v i - x u i) ∧ 0 ≤ x v i - x u i)
    {a : ℝ} (ha : 0 < a) (grid : RadiusGrid a (2 * a) (levels x c))
    (F : FilledInterval (fun u => radius x c u ≤ 4 * a) R) :
    grid.weighted (fun r => ∑ σ : Equiv.Perm (Fin k),
      (countArcs (fun u v => cutCode x c r σ u < cutCode x c r σ v) F.core : ℝ)) ≤
      (Fintype.card (Equiv.Perm (Fin k)) : ℝ) * (16 * a * harmonicReal k) := by
  have hab : a < 2 * a := by linarith
  let K := (Fintype.card (Equiv.Perm (Fin k)) : ℝ)
  have hK : 0 ≤ K := by positivity
  have hH : 0 ≤ harmonicReal k := (zero_le_one : (0 : ℝ) ≤ 1).trans (one_le_harmonicReal k)
  have hc := F.core_chain hR
  have ht : arcSum (fun u v => x v i - x u i) F.core ≤ 8 * a := by
    cases hf : F.core with
    | nil => simp; positivity
    | cons u T =>
      obtain ⟨hu, hv⟩ := F.core_ends hf
      have hu' := abs_le.mp ((radius_le_iff x c u _).1 hu i)
      have hv' := abs_le.mp ((radius_le_iff x c (T.getLastD u) _).1 hv i)
      change ((arcs (u :: T)).map fun e => x e.2 i - x e.1 i).sum ≤ _
      rw [sum_arc_differences (fun w => x w i) u T]
      linarith [hu'.1, hv'.2]
  calc
    _ = grid.weighted (fun r => arcSum (fun u v => ∑ σ : Equiv.Perm (Fin k),
      indicator (cutCode x c r σ u < cutCode x c r σ v)) F.core) := by
      congr 1
      funext r
      simp only [arcSum_finset_sum, countArcs_real]
    _ ≤ arcSum (fun u v => (K * (2 * harmonicReal k)) * (x v i - x u i)) F.core := by
      rw [grid.weighted_arcSum hab]
      apply arcSum_mono
      intro u v he
      obtain ⟨hle, hn⟩ := chain_rel_of_mem_arcs hc he
      have hd (j : Fin k) : (x v j - c j) - (x u j - c j) ≤ x v i - x u i := by
        linarith [hle j]
      have h := weighted_code_increases grid (fun j => x u j - c j) (fun j => x v j - c j)
        ha.le hab (signed_mem_levels x c u) (signed_mem_levels x c v) hn hd
      change grid.weighted _ ≤ K * (2 * (x v i - x u i)) * harmonicReal k at h
      unfold cutCode
      linear_combination h
    _ ≤ _ := by
      rw [arcSum_mul]
      calc
        _ ≤ (K * (2 * harmonicReal k)) * (8 * a) :=
          mul_le_mul_of_nonneg_left ht (by positivity)
        _ = _ := by unfold K; ring

def radialCount (x : V → Fin k → ℝ) (c : Fin k → ℝ) (r : ℝ) (Rs : Fin k → List V) : ℕ :=
  ∑ i, countArcs (fun u v => crosses (fun w => radius x c w ≤ r) u v) (Rs i)

def codeIncreaseCount (x : V → Fin k → ℝ) (c : Fin k → ℝ) (r : ℝ)
    (σ : Equiv.Perm (Fin k)) (Rs : Fin k → List V) : ℕ :=
  ∑ i, countArcs (fun u v => cutCode x c r σ u < cutCode x c r σ v) (Rs i)

/-- One generic radius and priority order simultaneously bound radial crossings and increasing
codes on the complete filled subpaths, including excursions from the containing box. -/
theorem simultaneous_cut (x : V → Fin k → ℝ) (c : Fin k → ℝ) (Rs : Fin k → List V)
    (hR : OnOwnerArcs x Rs) {a : ℝ} (ha : 0 < a) :
    ∃ (F : ∀ i, FilledInterval (fun u => radius x c u ≤ 4 * a) (Rs i))
      (r : ℝ) (σ : Equiv.Perm (Fin k)),
      a < r ∧ r < 2 * a ∧ r ∉ levels x c ∧ radialCount x c r Rs ≤ cutBound k ∧
      codeIncreaseCount x c r σ (fun i => (F i).core) ≤ cutBound k := by
  let grid := RadiusGrid.ofFinset a (2 * a) (levels x c)
  let F₂ (i) := Classical.choice (exists_filled (fun u => radius x c u ≤ 2 * a) (Rs i))
  let F₄ (i) := Classical.choice (exists_filled (fun u => radius x c u ≤ 4 * a) (Rs i))
  let R₄ := fun i => (F₄ i).core
  let K := (Fintype.card (Equiv.Perm (Fin k)) : ℝ)
  have hK : 0 ≤ K := by positivity
  have hab : a < 2 * a := by linarith
  let cnt := fun r σ => radialCount x c r Rs + codeIncreaseCount x c r σ R₄
  have hradial : grid.weighted (fun r => (radialCount x c r Rs : ℝ)) ≤ 26 * a * k := by
    have hc (r : ℝ) (i : Fin k) : (countArcs (fun u v => crosses (fun w => radius x c w ≤ r) u v)
        (Rs i) : ℝ) = crossingCount (fun w => radius x c w ≤ r) (Rs i) := countArcs_real _ _
    simp only [radialCount, Nat.cast_sum, hc, grid.weighted_sum]
    calc
      _ ≤ ∑ _ : Fin k, (26 * a) := Finset.sum_le_sum fun i _ =>
        radial_avg_path x c i (Rs i) (hR i) ha grid (F₂ i)
      _ = _ := by simp [nsmul_eq_mul, mul_comm, mul_left_comm]
  have hordered : grid.weighted (fun r => ∑ σ : Equiv.Perm (Fin k),
      (codeIncreaseCount x c r σ R₄ : ℝ)) ≤ K * (16 * a * harmonicReal k) * k := by
    simp only [codeIncreaseCount, Nat.cast_sum]
    have hsum (r : ℝ) : (∑ σ : Equiv.Perm (Fin k), ∑ i : Fin k,
        (countArcs (fun u v => cutCode x c r σ u < cutCode x c r σ v) (R₄ i) : ℝ)) =
        ∑ i : Fin k, ∑ σ : Equiv.Perm (Fin k),
          (countArcs (fun u v => cutCode x c r σ u < cutCode x c r σ v) (R₄ i) : ℝ) := Finset.sum_comm
    simp_rw [hsum]
    rw [grid.weighted_sum]
    calc
      _ ≤ ∑ _ : Fin k, K * (16 * a * harmonicReal k) := Finset.sum_le_sum fun i _ =>
        ordered_avg_path x c i (Rs i) (hR i) ha grid (F₄ i)
      _ = _ := by simp [nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
  have hsum : grid.weighted (fun r => ∑ σ : Equiv.Perm (Fin k), (cnt r σ : ℝ)) ≤
      (2 * a - a) * (Finset.univ : Finset (Equiv.Perm (Fin k))).card * cutBound k := by
    simp only [cnt, Nat.cast_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, grid.weighted_add, grid.weighted_mul]
    calc
      _ ≤ K * (26 * a * k) + K * (16 * a * harmonicReal k) * k := by gcongr
      _ ≤ a * K * (42 * k * harmonicReal k) := by
        have h := mul_nonneg (mul_nonneg (mul_nonneg ha.le hK) (by positivity : (0 : ℝ) ≤ k))
          (sub_nonneg.mpr (one_le_harmonicReal k))
        nlinarith only [h]
      _ ≤ _ := by
        rw [show 2 * a - a = a by ring]
        exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (mul_nonneg ha.le hK)
  obtain ⟨r, hr, hr', hgen, σ, _, hcnt⟩ := grid.exists_of_weighted_sum_le Finset.univ
    Finset.univ_nonempty hab (cutBound k) cnt hsum
  change radialCount x c r Rs + codeIncreaseCount x c r σ R₄ ≤ cutBound k at hcnt
  have hcode : codeIncreaseCount x c r σ R₄ ≤ cutBound k := by omega
  exact ⟨F₄, r, σ, hr, hr', hgen, by omega, hcode⟩

omit [Fintype V] [NeZero k] in
theorem total_crossing_prefix (f : V → ℤ) (p : ℤ) (Rs : Fin k → List V) {B : ℕ}
    (hB : ∑ i, countArcs (fun u v => f u < f v) (Rs i) ≤ B) :
    (∑ i, countArcs (fun u v => crosses (fun w => f w ≤ p) u v) (Rs i)) ≤ 2 * B + k := by
  calc
    _ ≤ ∑ i : Fin k, (2 * countArcs (fun u v => f u < f v) (Rs i) + 1) :=
      Finset.sum_le_sum fun i _ => crossing_prefix f p (Rs i)
    _ = 2 * (∑ i, countArcs (fun u v => f u < f v) (Rs i)) + k := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    _ ≤ _ := by omega

omit [Fintype V] [NeZero k] in
/-- The interval bound also applies to original solution arcs whose two ends are inside the
radius used for filling, including arcs from different labeled paths. -/
theorem total_crossing_interval_inside (Q : V → Prop) (f : V → ℤ) (p q : ℤ)
    (Rs : Fin k → List V) (F : ∀ i, FilledInterval Q (Rs i)) {B : ℕ}
    (hB : ∑ i, countArcs (fun u v => f u < f v) (F i).core ≤ B) :
    (∑ i, countArcs (fun u v => Q u ∧ Q v ∧ crosses (fun w => p ≤ f w ∧ f w ≤ q) u v) (Rs i))
      ≤ 4 * B + 2 * k := by
  let X := fun u v => crosses (fun w => p ≤ f w ∧ f w ≤ q) u v
  have hi (i : Fin k) : countArcs (fun u v => Q u ∧ Q v ∧ X u v) (Rs i) ≤ countArcs X (F i).core := by
    have h : (countArcs (fun u v => Q u ∧ Q v ∧ X u v) (Rs i) : ℝ) ≤
        (countArcs X (F i).core : ℝ) := by
      rw [countArcs_real, countArcs_real]
      rw [(F i).arcSum_preserved _ (fun u v hn => by
        by_contra hc
        apply hn
        have hnot : ¬(Q u ∧ Q v ∧ X u v) := fun h => hc ⟨h.1, h.2.1⟩
        simp [indicator, hnot])]
      exact arcSum_mono fun _ _ _ => indicator_mono fun e => e.2.2
    exact_mod_cast h
  calc
    _ ≤ ∑ i : Fin k, countArcs X (F i).core := Finset.sum_le_sum fun i _ => hi i
    _ ≤ ∑ i : Fin k, (4 * countArcs (fun u v => f u < f v) (F i).core + 2) :=
      Finset.sum_le_sum fun i _ => crossing_code_interval f p q (F i).core
    _ = 4 * (∑ i, countArcs (fun u v => f u < f v) (F i).core) + 2 * k := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [mul_comm]
    _ ≤ _ := by omega

end

end DSPP.Logarithmic
