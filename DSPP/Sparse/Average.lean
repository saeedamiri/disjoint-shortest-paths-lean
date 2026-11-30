import DSPP.Sparse.SignedCode

open Classical

namespace DSPP.Sparse

open Logarithmic

noncomputable section

variable {k : ℕ} {a b : ℝ} {excluded : Finset ℝ}

def insertCost (z w : Fin k → ℝ) (r : ℝ) : ℝ :=
  harmonicReal (deviationSet z r ∪ deviationSet w r).card -
    harmonicReal (deviationSet z r).card

/-- Weight of an upward threshold crossing, including the case of an empty crossing interval. -/
theorem weighted_upward (grid : RadiusGrid a b excluded) (hab : a < b)
    {z w l : ℝ} (hz : z ∈ excluded) (hw : w ∈ excluded) (hl : 0 ≤ l) (hd : w - z ≤ l) :
    grid.weighted (fun r => indicator (r < w ∧ ¬r < z)) ≤ l := by
  by_cases he : z ≤ w
  · have hs : grid.weighted (fun r => indicator (r < w ∧ ¬r < z)) ≤
        grid.weighted (fun r => indicator (z < r ∧ r < w)) := by
      apply grid.weighted_mono _ _ hab
      intro r _ _ hr
      exact indicator_mono fun h => ⟨lt_of_le_of_ne (le_of_not_gt h.2)
        (fun h => hr (h ▸ hz)), h.1⟩
    exact hs.trans ((grid.weighted_interval hz hw he).trans hd)
  · have hs : grid.weighted (fun r => indicator (r < w ∧ ¬r < z)) ≤
        grid.weighted (fun _ => 0) := by
      apply grid.weighted_mono _ _ hab
      intro r _ _ _
      have hn : ¬(r < w ∧ ¬r < z) := fun h => h.2 (h.1.trans (lt_of_not_ge he))
      rw [indicator, ite_eq_right hn]
    rw [grid.weighted_const hab, mul_zero] at hs
    exact hs.trans hl

theorem weighted_insertCost (grid : RadiusGrid a b excluded) (hab : a < b)
    (z w : Fin k → ℝ) (hz : ∀ j, z j ∈ excluded) (hw : ∀ j, w j ∈ excluded)
    {l : ℝ} (hl : 0 ≤ l) (hd : ∀ j, w j - z j ≤ l) :
    grid.weighted (insertCost z w) ≤ l * harmonicReal k := by
  obtain ⟨τ, hτ⟩ := exists_decreasing_rank w
  let q := fun j : Fin k => (((j : ℕ) : ℝ) + 1)⁻¹
  let I := fun j r => indicator (r < w j ∧ ¬r < z j)
  calc
    _ ≤ grid.weighted (fun r => ∑ j : Fin k, q (τ j) * I j r) := by
      apply grid.weighted_mono _ _ hab
      intro r _ _ _
      have hh := harmonic_insert_bound w r (deviationSet z r) τ hτ
      change insertCost z w r ≤ _
      refine hh.trans_eq ?_
      have hset : Finset.univ.filter (fun j => r < w j) \ deviationSet z r =
          Finset.univ.filter (fun j => r < w j ∧ ¬r < z j) := by
        ext j
        simp [deviationSet]
      rw [hset, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : r < w j ∧ ¬r < z j <;> simp [q, I, indicator, hj]
    _ = ∑ j : Fin k, q (τ j) * grid.weighted (I j) := by
      rw [grid.weighted_sum]
      exact Finset.sum_congr rfl fun j _ => grid.weighted_mul _ _
    _ ≤ ∑ j : Fin k, q (τ j) * l :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (weighted_upward grid hab (hz j) (hw j) hl (hd j)) (by dsimp [q]; positivity)
    _ = _ := by
      rw [← Finset.sum_mul, Equiv.sum_comp τ q, mul_comm]
      rfl

def signPotential (z : Fin k → ℝ) (r : ℝ) : ℝ :=
  harmonicReal (deviationSet (fun j => -z j) r).card -
    harmonicReal (deviationSet z r).card

theorem signPotential_abs_le (z : Fin k → ℝ) (r : ℝ) :
    |signPotential z r| ≤ harmonicReal k := by
  have hr (w : Fin k → ℝ) : harmonicReal (deviationSet w r).card ≤ harmonicReal k :=
    harmonicReal_mono (by simpa using (deviationSet w r).card_le_univ)
  have hl (w : Fin k → ℝ) : 0 ≤ harmonicReal (deviationSet w r).card := by
    simpa only [harmonicReal_zero] using harmonicReal_mono (Nat.zero_le (deviationSet w r).card)
  rw [abs_le]
  unfold signPotential
  exact ⟨by linarith [hr z, hl (fun j => -z j)], by linarith [hr (fun j => -z j), hl z]⟩

def orders : ℝ := Fintype.card (Equiv.Perm (Fin k))

theorem orders_pos : 0 < orders (k := k) := by
  unfold orders
  positivity

theorem sum_code_change (z w : Fin k → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∑ σ : Equiv.Perm (Fin k),
        indicator (signedCode (fun j => signedStatus r (z j)) σ ≠
          signedCode (fun j => signedStatus r (w j)) σ)) ≤
      orders (k := k) * (2 * insertCost z w r + 2 * insertCost (fun j => -w j) (fun j => -z j) r +
        (signPotential w r - signPotential z r)) := by
  let A := deviationSet z r
  let B := deviationSet w r
  let C := deviationSet (fun j => -z j) r
  let D := deviationSet (fun j => -w j) r
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin k),
        (indicator (priorityFirst σ A ≠ priorityFirst σ B) +
          indicator (priorityFirst σ D ≠ priorityFirst σ C)) := by
      apply Finset.sum_le_sum
      intro σ _
      have h := indicator_signedCode_change (fun j => signedStatus r (z j))
        (fun j => signedStatus r (w j)) σ
      rw [signSet_true, signSet_true, signSet_false _ hr, signSet_false _ hr] at h
      change _ ≤ indicator (priorityFirst σ A ≠ priorityFirst σ B) +
        indicator (priorityFirst σ C ≠ priorityFirst σ D) at h
      rwa [ne_comm (a := priorityFirst σ C) (b := priorityFirst σ D)] at h
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      have hA := sum_first_change_le A B
      have hB := sum_first_change_le D C
      change _ ≤ orders * (2 * (harmonicReal (A ∪ B).card - harmonicReal A.card) +
        2 * (harmonicReal (D ∪ C).card - harmonicReal D.card) +
        ((harmonicReal D.card - harmonicReal B.card) -
        (harmonicReal C.card - harmonicReal A.card)))
      unfold orders
      linarith only [hA, hB]

variable {V : Type*} [Fintype V] [NeZero k]

omit [Fintype V] in
theorem filled_length_le (x : V → Fin k → ℝ) (c : Fin k → ℝ) (i : Fin k)
    {R : List V} {b : ℝ} (hb : 0 ≤ b) (F : FilledInterval (fun v => radius x c v ≤ b) R) :
    arcSum (fun u v => x v i - x u i) F.core ≤ 2 * b := by
  cases he : F.core with
  | nil => simp; positivity
  | cons u T =>
    obtain ⟨hu, hv⟩ := F.core_ends he
    have h₁ := abs_le.mp ((radius_le_iff x c u b).1 hu i)
    have h₂ := abs_le.mp ((radius_le_iff x c (T.getLastD u) b).1 hv i)
    unfold arcSum
    rw [sum_arc_differences (fun v => x v i) u T]
    linarith only [h₁.1, h₂.2]

omit [Fintype V] in
theorem scalar_filled_variation (x : V → Fin k → ℝ) (c : Fin k → ℝ) (i j : Fin k)
    {R : List V} (hR : R.IsChain fun u v =>
      (∀ j, x v j - x u j ≤ x v i - x u i) ∧ 0 ≤ x v i - x u i)
    {b : ℝ} (hb : 0 ≤ b) (F : FilledInterval (fun v => radius x c v ≤ b) R) :
    arcSum (fun u v => |x v j - x u j|) F.core ≤ 6 * b := by
  have hlength := filled_length_le x c i hb F
  have hc := F.core_chain hR
  cases he : F.core with
  | nil => simp; positivity
  | cons u T =>
    obtain ⟨hu, hv⟩ := F.core_ends he
    have h₁ := abs_le.mp ((radius_le_iff x c u b).1 hu j)
    have h₂ := abs_le.mp ((radius_le_iff x c (T.getLastD u) b).1 hv j)
    rw [he] at hc hlength
    have hpos := arcSum_le_of_chain hc (w := fun u v => max (x v j - x u j) 0)
      (z := fun u v => x v i - x u i) (fun _ _ h => max_le (h.1 j) h.2)
    have hvar := total_variation (fun v => x v j) u T
    linarith only [h₁.2, h₂.1, hlength, hpos, hvar]

omit [Fintype V] in
theorem potential_sum_le (z : V → Fin k → ℝ) (r : ℝ) (R : List V) :
    arcSum (fun u v => signPotential (z v) r - signPotential (z u) r) R ≤
      2 * harmonicReal k := by
  cases R with
  | nil => simp; linarith [one_le_harmonicReal k]
  | cons u T =>
    unfold arcSum
    rw [sum_arc_differences (fun v => signPotential (z v) r) u T]
    have h₁ := abs_le.mp (signPotential_abs_le (z u) r)
    have h₂ := abs_le.mp (signPotential_abs_le (z (T.getLastD u)) r)
    linarith only [h₁.1, h₂.2]

theorem signed_avg_path (x : V → Fin k → ℝ) (c : Fin k → ℝ) (i : Fin k)
    (R : List V) (hR : R.IsChain fun u v =>
      (∀ j, x v j - x u j ≤ x v i - x u i) ∧ 0 ≤ x v i - x u i)
    {a : ℝ} (ha : 0 < a) (grid : RadiusGrid a (2 * a) (levels x c))
    (F : FilledInterval (fun u => radius x c u ≤ 8 * a) R) :
    grid.weighted (fun r => ∑ σ : Equiv.Perm (Fin k),
        (countArcs (fun u v => cutoffCode x c (fun _ => r) σ u ≠
          cutoffCode x c (fun _ => r) σ v) F.core : ℝ)) ≤
      orders (k := k) * (66 * a * harmonicReal k) := by
  let z := fun v j => x v j - c j
  let d := fun r u v => insertCost (z u) (z v) r +
    insertCost (fun j => -z v j) (fun j => -z u j) r
  let t := fun r u v => signPotential (z v) r - signPotential (z u) r
  have hab : a < 2 * a := by linarith
  have hc := F.core_chain hR
  have ht := filled_length_le x c i (show 0 ≤ 8 * a by positivity) F
  have havg : grid.weighted (fun r => arcSum (d r) F.core) ≤
      32 * a * harmonicReal k := by
    rw [grid.weighted_arcSum hab]
    calc
      _ ≤ arcSum (fun u v => (2 * harmonicReal k) * (x v i - x u i)) F.core := by
        apply arcSum_mono
        intro u v he
        obtain ⟨hle, hnn⟩ := chain_rel_of_mem_arcs hc he
        rw [show (fun r => d r u v) = fun r => insertCost (z u) (z v) r +
          insertCost (fun j => -z v j) (fun j => -z u j) r by rfl, grid.weighted_add]
        have h₁ := weighted_insertCost grid hab (z u) (z v)
          (fun j => (signed_mem_levels x c u j).1) (fun j => (signed_mem_levels x c v j).1)
          hnn (fun j => by dsimp [z]; linarith only [hle j])
        have h₂ := weighted_insertCost grid hab (fun j => -z v j) (fun j => -z u j)
          (fun j => (signed_mem_levels x c v j).2) (fun j => (signed_mem_levels x c u j).2)
          hnn (fun j => by dsimp [z]; linarith only [hle j])
        linarith only [h₁, h₂]
      _ ≤ _ := by
        rw [arcSum_mul]
        calc
          _ ≤ (2 * harmonicReal k) * (2 * (8 * a)) :=
            mul_le_mul_of_nonneg_left ht (by linarith [one_le_harmonicReal k])
          _ = _ := by ring
  have hpot : grid.weighted (fun r => arcSum (t r) F.core) ≤ 2 * a * harmonicReal k := by
    calc
      _ ≤ grid.weighted (fun _ => 2 * harmonicReal k) :=
        grid.weighted_mono _ _ hab fun r _ _ _ => potential_sum_le z r F.core
      _ = _ := by rw [grid.weighted_const hab]; ring
  calc
    _ ≤ grid.weighted (fun r => arcSum (fun u v => orders (k := k) * (2 * d r u v + t r u v)) F.core) := by
      apply grid.weighted_mono _ _ hab
      intro r hr _ _
      simp only [countArcs_real, ← arcSum_finset_sum]
      apply arcSum_mono
      intro u v _
      have h := sum_code_change (z u) (z v) (ha.trans hr).le
      unfold cutoffCode
      change _ ≤ orders * (2 * d r u v + t r u v)
      dsimp [d, t]
      linarith only [h]
    _ ≤ _ := by
      simp only [arcSum_mul, arcSum_add, grid.weighted_mul, grid.weighted_add]
      have h := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left havg (by norm_num : (0 : ℝ) ≤ 2)) hpot)
        (orders_pos (k := k)).le
      linarith only [h]

end

end DSPP.Sparse
