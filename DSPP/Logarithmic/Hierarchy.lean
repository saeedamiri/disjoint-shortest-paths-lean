import DSPP.Logarithmic.PartitionStep
import DSPP.Logarithmic.Centered

open Classical

namespace DSPP.Logarithmic

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]

/-- One step of the hierarchy, stopping on proper regular children. -/
theorem regular_partition (x : V → Fin k → ℝ) (R : Fin k → List V)
    (hR : OnOwnerArcs x R) (hcontig : ContiguousPositions x R) (U : Finset V)
    (hU : Regular x U) (h16 : (cellMarks R U).length ≤ 16 * cutBound k)
    (hmultiple : ¬ AtMostOnePosition x R U) :
    Nonempty (MaskTree (HierarchyNode x R) (RegularChild x R U) U) := by
  let L := cellMarks R U
  have hmarks : L ≠ [] := by
    by_contra h
    apply hmultiple
    intro u hu i hi
    exact (cellMarks_ne_nil hu hi h).elim
  have hn : U.Nonempty := by
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil L hmarks
    exact ⟨v, mem_cellMarks hv⟩
  choose m hm _ hmL hmR _ using
    fun j : Fin k => exists_weighted_median L hmarks (fun v => x v j)
  let c := fun j => x (m j) j
  have hc : CenterFromInput x c := fun j => ⟨m j, rfl⟩
  let ρ := radius x c
  obtain ⟨u, hu, hM, hLt, _, _⟩ := exists_weighted_median L hmarks ρ
  let mR := ρ u
  have hM' : L.length < 2 * occurrences L (fun v => ρ v ≤ mR) := hM
  have hLt' : 2 * occurrences L (fun v => ρ v < mR) ≤ L.length := hLt
  have hRnonneg : 0 ≤ mR := radius_nonneg x c u
  have hbase : ∃ a : ℝ, 0 < a ∧ mR ≤ a ∧
      (mR = 0 → ∀ v ∈ U, 0 < ρ v → 2 * a < ρ v) ∧ (0 < mR → a = mR) := by
    rcases hRnonneg.eq_or_lt with hzero | hpos
    · obtain ⟨a, ha, hgap⟩ := exists_isolating_scale U ρ
      exact ⟨a, ha, hzero ▸ ha.le, fun _ => hgap, fun h => (h.ne' hzero.symm).elim⟩
    · exact ⟨mR, hpos, le_rfl, fun h => (hpos.ne' h).elim, fun _ => rfl⟩
  obtain ⟨a, ha, hma, hgap, hea⟩ := hbase
  let scale := fun j : ℕ => (2 : ℝ) ^ j * a
  have hscale (j : ℕ) : 0 < scale j := by dsimp [scale]; positivity
  have hscale_succ (j : ℕ) : scale (j + 1) = 2 * scale j := by
    simp [scale, pow_succ]
    ring
  let C := fun j => Classical.choice (exists_cutAt x c R hR (hscale j))
  have rpos (j : ℕ) : 0 < (C j).r := (hscale j).trans (C j).lower
  have rstep (j : ℕ) : (C j).r < (C (j + 1)).r := by
    calc
      _ < 2 * scale j := (C j).upper
      _ = scale (j + 1) := (hscale_succ j).symm
      _ < _ := (C (j + 1)).lower
  have rmono : Monotone (fun j => (C j).r) :=
    monotone_nat_of_le_succ fun j => (rstep j).le
  let core := band U ρ none (some (C 0).r)
  let part := fun j : ℕ => band U ρ (some (C j).r) (some (C (j + 1)).r)
  let suffix := fun j : ℕ => band U ρ (some (C j).r) none
  have hcoreR : mR < (C 0).r := hma.trans_lt (by simpa [scale] using (C 0).lower)
  have hcore : ∀ v, v ∈ core ↔ v ∈ U ∧ ρ v ≤ (C 0).r := by
    intro v
    simp [core, InBand]
  have hNode : HierarchyNode x R U := ⟨Or.inl hU, by omega⟩
  refine MaskTree.combine (A := core) (B := suffix 0) hNode (band_disjoint U ρ none _)
    (by simpa [core, suffix, band, InBand] using band_split U ρ none (C 0).r (by simp))
    ?_ ?_ hn
  · intro hncore
    rcases hRnonneg.eq_or_lt with hzero | hpos
    · have hzero' : mR = 0 := hzero.symm
      have huc : x u = c := (radius_le_zero_iff x c u).mp hzero'.le
      have hcu : ∀ v, v ∈ core ↔ x v = c := by
        intro v
        rw [hcore]
        constructor
        · rintro ⟨hv, hvr⟩
          apply (radius_le_zero_iff x c v).mp
          by_contra! hp
          have hr := (C 0).upper
          simp only [scale, pow_zero, one_mul] at hr
          exact (not_lt_of_ge hvr) (hr.trans (hgap hzero' v hv hp))
        · intro hv
          exact ⟨(reg_same hU (hv.trans huc.symm)).mpr (mem_cellMarks hu),
            ((radius_le_zero_iff x c v).mpr hv).trans (rpos 0).le⟩
      have hproper : core ⊂ U := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨band_subset _ _ _ _, ?_⟩
        intro he
        apply hmultiple
        intro v hv _ _ w hw _ _
        exact ((hcu v).mp (he ▸ hv)).trans ((hcu w).mp (he ▸ hw)).symm
      have hpts := point_marks_le hcontig core c hcu
      have hB := le_cutBound k
      have hreg := hU.core c (C 0).r
      exact ⟨.leaf hncore ⟨Or.inl hreg, by omega⟩ ⟨hproper, hreg, by omega⟩⟩
    · let D := Classical.choice (exists_cutAt x c R hR (show 0 < mR / 2 by linarith))
      have hDpos : 0 ≤ D.r := by linarith [D.lower]
      have hDlt : D.r < mR := by linarith [D.upper]
      have hrootR : (C 0).r < 4 * (mR / 2) := by
        have hr := (C 0).upper
        simp only [scale, pow_zero, one_mul, hea hpos] at hr
        linarith
      refine peel_band_codes (by linarith) D hU h16 hmarks hc trivial (rpos 0).le
        trivial (C 0).radial (fun v hv => ((hcore v).mp hv).2.trans hrootR.le) ?_ hncore
      intro p hne
      refine ⟨(hU.core c _).single_code c hDpos D.σ p hne, ?_⟩
      change 2 * occurrences L (fun v => v ∈ _) ≤ L.length
      by_cases hp : p = 0
      · subst p
        have hmono : occurrences L
            (fun v => v ∈ composite x U c none (some (C 0).r) D.r D.σ 0 0) ≤
              occurrences L (fun v => ρ v < mR) := by
          apply occurrences_mono
          intro v _ hv
          obtain ⟨_, h₁, h₂⟩ := mem_codeInterval.mp hv
          exact ((cutCode_eq_zero_iff x c hDpos D.σ v).mp (le_antisymm h₂ h₁)).trans_lt hDlt
        omega
      · obtain ⟨v, hv⟩ := hne
        have he := le_antisymm (mem_codeInterval.mp hv).2.2 (mem_codeInterval.mp hv).2.1
        have hpv : cutCode x c D.r D.σ v ≠ 0 := fun h => hp (he.symm.trans h)
        obtain ⟨_, _, _, i, hside | hside⟩ := nonzero_fiber_box x c hDpos D.σ hpv
        · have hmono : occurrences L
              (fun w => w ∈ composite x U c none (some (C 0).r) D.r D.σ p p) ≤
                occurrences L (fun w => x w i < c i) := by
            apply occurrences_mono
            intro w _ hw
            exact hside w ((le_antisymm (mem_codeInterval.mp hw).2.2
              (mem_codeInterval.mp hw).2.1).trans he.symm)
          have h := hmL i
          change 2 * occurrences L (fun w => x w i < c i) ≤ L.length at h
          omega
        · have hmono : occurrences L
              (fun w => w ∈ composite x U c none (some (C 0).r) D.r D.σ p p) ≤
                occurrences L (fun w => c i < x w i) := by
            apply occurrences_mono
            intro w _ hw
            exact hside w ((le_antisymm (mem_codeInterval.mp hw).2.2
              (mem_codeInterval.mp hw).2.1).trans he.symm)
          have h := hmR i
          change 2 * occurrences L (fun w => c i < x w i) ≤ L.length at h
          omega
  · obtain ⟨J, hJ⟩ := dyadic_cover U ρ ha
    refine MaskTree.peel J part suffix (fun j _ => ⟨band_disjoint U ρ _ _,
      band_split U ρ _ _ (by rintro b hb; injection hb with hb; rw [← hb]; exact (rstep j).le)⟩)
      (fun j _ => ?_) (fun j _ hj => ?_) ?_
    · exact node_of_newEnds (band_subset _ _ _ _) (describable_band hU hc (rpos j).le trivial)
        h16 ((band_newEnds U (lo := some (C j).r) (hi := none)
          (C j).radial trivial).trans (by omega))
    · refine peel_band_codes (hscale j) (C j) hU h16 hmarks hc (rpos j).le (rpos (j + 1)).le
        (C j).radial (C (j + 1)).radial ?_ ?_ hj
      · intro v hv
        have hr := (C (j + 1)).upper
        have hvr := (mem_band.mp hv).2.2
        change ρ v ≤ (C (j + 1)).r at hvr
        linarith [hscale_succ j]
      · intro p hne
        refine ⟨hU.shell_single_code c (rpos j).le (C j).σ _ hne, ?_⟩
        change 2 * occurrences L (fun v => v ∈ _) ≤ L.length
        have hmono : occurrences L
            (fun v => v ∈ composite x U c (some (C j).r) (some (C (j + 1)).r) (C j).r (C j).σ p p) ≤
            occurrences L (fun v => ¬ ρ v ≤ mR) := by
          apply occurrences_mono
          intro v _ hv
          have hvr := (mem_band.mp (mem_codeInterval.mp hv).1).2.1
          have hle := rmono (Nat.zero_le j)
          exact not_le_of_gt ((hcoreR.trans_le hle).trans hvr)
        have hplus := occurrences_compl L (fun v => ρ v ≤ mR)
        omega
    · rintro ⟨v, hv⟩
      exact (not_lt_of_ge ((hJ v (mem_band.mp hv).1).trans (C J).lower.le))
        ((mem_band.mp hv).2.1) |>.elim

/-- Termination uses vertex-set cardinality only at the regular children. -/
theorem hierarchy_of_regular (x : V → Fin k → ℝ) (R : Fin k → List V)
    (hR : OnOwnerArcs x R) (hcontig : ContiguousPositions x R) (U : Finset V)
    (hU : Regular x U) (hne : U.Nonempty) (h16 : (cellMarks R U).length ≤ 16 * cutBound k) :
    Nonempty (MaskTree (HierarchyNode x R) (AtMostOnePosition x R) U) := by
  induction U using Finset.strongInduction with
  | _ U ih =>
    by_cases hleaf : AtMostOnePosition x R U
    · exact ⟨.leaf hne ⟨Or.inl hU, by omega⟩ hleaf⟩
    · obtain ⟨T⟩ := regular_partition x R hR hcontig U hU h16 hleaf
      exact T.exists_graft fun S hn _ ⟨hS, hbox, hb⟩ => ih S hS hbox hn hb

theorem node_piece_bound {x : V → Fin k → ℝ} {R : Fin k → List V} {U : Finset V}
    (h : HierarchyNode x R U) : numPieces R U ≤ 12 * cutBound k := by
  have hM := h.2
  rw [cellMarks_length] at hM
  omega

theorem centered_hierarchy (G : Instance V k) (R : Fin k → List V) (hR : G.IsSolution R) :
    Nonempty (MaskTree (HierarchyNode (centered G) R) (AtMostOnePosition (centered G) R)
      Finset.univ) := by
  have ho : OnOwnerArcs (centered G) R := centered_solution_chain G hR
  have hc : ContiguousPositions (centered G) R := by
    intro i a b c hab hbc hc he
    have hp := hR.1 i
    have hpath : G.IsDPath i (R i) := by
      refine ⟨?_, (G.lem_Di_b hp.1).1 hp, hp.1.2⟩
      intro hn
      have hh := hp.1.1.1
      simp [hn] at hh
    exact centered_on_interval G hpath hab hbc hc he
  refine hierarchy_of_regular _ R ho hc _ (Regular.univ _) ⟨G.s 0, Finset.mem_univ _⟩ ?_
  have hroot := cellMarks_univ_le R
  have hB := le_cutBound k
  omega

end

end DSPP.Logarithmic
