import DSPP.Sparse.Capped
import DSPP.Sparse.Refinement

open Classical

namespace DSPP.Sparse

open Logarithmic

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]

def StrictOwners (x : V → Fin k → ℝ) (R : Fin k → List V) : Prop :=
  ∀ i, (R i).IsChain fun u v => x u i < x v i

omit [Fintype V] [DecidableEq V] [NeZero k] in
theorem contiguous_of_strict {x : V → Fin k → ℝ} {R : Fin k → List V}
    (hR : StrictOwners x R) : ContiguousPositions x R := by
  intro i a b d hab hbd hd he
  by_cases hh : a = b
  · subst b
    rfl
  · have had : a < d := lt_of_lt_of_le (lt_of_le_of_ne hab hh) hbd
    let : IsTrans V (fun u v => x u i < x v i) := ⟨fun _ _ _ h₁ h₂ => h₁.trans h₂⟩
    have h := List.isChain_iff_pairwise.mp (hR i)
    have hlt := List.pairwise_iff_getElem.mp h a d (had.trans hd) hd had
    exact (hlt.ne (congrFun he i)).elim

def SingletonRuns (R : Fin k → List V) (U : Finset V) : Prop :=
  ∀ i, ∀ P ∈ pieces U (R i), ∃ v, P = [v]

omit [Fintype V] [NeZero k] in
theorem singleton_of_one_position {x : V → Fin k → ℝ} {R : Fin k → List V}
    (hR : StrictOwners x R) {U : Finset V} (hU : AtMostOnePosition x R U) :
    SingletonRuns R U := by
  intro i P hP
  obtain ⟨hn, hmem, hinf⟩ := mem_pieces hP
  have hc := (hR i).infix hinf
  cases P with
  | nil => exact (hn rfl).elim
  | cons u T =>
    cases T with
    | nil => exact ⟨u, rfl⟩
    | cons v T =>
      have hu : u ∈ u :: v :: T := by simp
      have hv : v ∈ u :: v :: T := by simp
      have he := hU u (hmem u hu) i (hinf.sublist.subset hu)
        v (hmem v hv) i (hinf.sublist.subset hv)
      exact ((List.isChain_cons_cons.mp hc).1.ne (congrFun he i)).elim

theorem sparse_partition_step (x : V → Fin k → ℝ) (R : Fin k → List V)
    (hR : OnOwnerArcs x R) (hstrict : StrictOwners x R) (U : Finset V)
    (hU : Regular x U) (hne : U.Nonempty) (hM : (cellMarks R U).length ≤ widthBound k)
    (hmultiple : ¬AtMostOnePosition x R U) :
    Nonempty (PartitionTree (SparseNode x R) (RegularChild x R U) (SparseJoin x R) U) := by
  let L := cellMarks R U
  have hmarks : L ≠ [] := by
    by_contra hb
    apply hmultiple
    intro u hu i hi
    exact (cellMarks_ne_nil hu hi hb).elim
  choose m hm _ hmL hmR _ using fun j : Fin k => exists_weighted_median L hmarks (fun v => x v j)
  let c := fun j => x (m j) j
  let ρ := radius x c
  obtain ⟨u, hu, hmajor, hhalf, _, _⟩ := exists_weighted_median L hmarks ρ
  let r := ρ u
  have hr : 0 ≤ r := radius_nonneg x c u
  have hbase : ∃ a : ℝ, 0 < a ∧ r ≤ a / 2 ∧
      (r = 0 → ∀ v ∈ U, 0 < ρ v → 2 * a < ρ v) ∧ (0 < r → a = 2 * r) := by
    rcases hr.eq_or_lt with he | hp
    · obtain ⟨a, ha, hgap⟩ := exists_isolating_scale U ρ
      exact ⟨a, ha, by linarith, fun _ => hgap, fun h => (h.ne' he.symm).elim⟩
    · exact ⟨2 * r, by positivity, by ring_nf; exact le_rfl, fun h => (hp.ne' h).elim, fun _ => rfl⟩
  obtain ⟨a, ha, hra, hgap, hscale₀⟩ := hbase
  let scale := fun j : ℕ => (4 : ℝ) ^ j * a
  have hscale (j : ℕ) : 0 < scale j := by dsimp [scale]; positivity
  have hsucc (j : ℕ) : scale (j + 1) = 4 * scale j := by simp [scale, pow_succ]; ring
  let C := fun j => Classical.choice (exists_cut x c R hR (hscale j))
  have hcut (j : ℕ) (i : Fin k) : (C j).cutoff i ≤ (C (j + 1)).cutoff i := by
    linarith only [(C j).upper i, (C (j + 1)).lower i, hsucc j]
  have hmono (i : Fin k) : Monotone fun j => (C j).cutoff i := monotone_nat_of_le_succ (fun j => hcut j i)
  let B := fun j => boxCell x c (C j).cutoff U
  let core := B 0
  let part := fun j => B (j + 1) \ B j
  let suffix := fun j => U \ B j
  have hB (j : ℕ) : B j ⊆ U := Finset.filter_subset _ _
  have hnext (j : ℕ) : B j ⊆ B (j + 1) := by
    intro v hv
    obtain ⟨hU, hc⟩ := mem_boxCell.mp hv
    exact mem_boxCell.mpr ⟨hU, fun i => (hc i).trans (hcut j i)⟩
  have hcontains (v : V) (hv : ρ v ≤ r) (j : ℕ) : inBox x c (C j).cutoff v := by
    have hv' : ρ v ≤ scale 0 / 2 := hv.trans (by simpa [scale] using hra)
    exact fun i => (((C 0).radius_inner hv') i).trans (hmono i (Nat.zero_le j))
  have houter (j : ℕ) (v : V) (hv : inBox x c (C (j + 1)).cutoff v) :
      ρ v ≤ 8 * scale j := by
    linarith only [(C (j + 1)).radius_outer hv, hsucc j]
  have hnode : SparseNode x R U := by
    apply node_marks (.inl hU)
    unfold widthBound at hM
    omega
  have hsplit (j : ℕ) : Disjoint (part j) (suffix (j + 1)) ∧ part j ∪ suffix (j + 1) = suffix j := by
    constructor
    · rw [Finset.disjoint_left]
      intro v hp hs
      exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_sdiff.mp hp).1
    · ext v
      have hn := @hnext j v
      have hU₀ := @hB (j + 1) v
      simp only [part, suffix, Finset.mem_union, Finset.mem_sdiff]
      tauto
  have hcore_union : core ∪ suffix 0 = U := by
    ext v
    simp only [core, suffix, Finset.mem_union, Finset.mem_sdiff]
    have h := @hB 0 v
    tauto
  have hcore_disjoint : Disjoint core (suffix 0) := by
    rw [Finset.disjoint_left]
    intro v hv h
    exact (Finset.mem_sdiff.mp h).2 hv
  refine PartitionTree.combine hnode hcore_disjoint hcore_union
    (.inl ((Finset.card_insert_le _ _).trans (by simp))) ?_ ?_ hne
  · intro hncore
    rcases hr.eq_or_lt with he | hp
    · have huc : x u = c := (radius_le_zero_iff x c u).mp he.symm.le
      have hpoint (v : V) : v ∈ core ↔ x v = c := by
        change v ∈ boxCell x c (C 0).cutoff U ↔ _
        rw [mem_boxCell]
        constructor
        · rintro ⟨hv, hbox⟩
          apply (radius_le_zero_iff x c v).mp
          by_contra! h
          have hsmall := (C 0).radius_outer hbox
          change ρ v < 2 * scale 0 at hsmall
          rw [show scale 0 = a by simp [scale]] at hsmall
          exact (lt_asymm hsmall (hgap he.symm v hv h)).elim
        · intro hv
          exact ⟨(reg_same hU (hv.trans huc.symm)).mpr (mem_cellMarks hu),
            hcontains _ (he.symm ▸ (radius_le_zero_iff x c v).mpr hv) _⟩
      have hproper : core ⊂ U := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hB 0, fun h => hmultiple ?_⟩
        intro v hv _ _ w hw _ _
        exact ((hpoint v).mp (h ▸ hv)).trans ((hpoint w).mp (h ▸ hw)).symm
      have hreg := regular_boxCell hU c (C 0).cutoff
      have hpts := point_marks_le (contiguous_of_strict hstrict) core c hpoint
      have hbudget := le_geometryBudget k
      have hcap : (cellMarks R core).length ≤ widthBound k := by unfold widthBound; omega
      exact ⟨.leaf hncore (node_marks (.inl hreg) (by omega)) ⟨hproper, hreg, hcap⟩⟩
    · have hp' : 0 < r / 2 := by positivity
      let D := Classical.choice (exists_cut x c R hR hp')
      have hQ (v : V) (hv : inBox x c (C 0).cutoff v) : ρ v ≤ 8 * (r / 2) := by
        have h := (C 0).radius_outer hv
        change ρ v < 2 * scale 0 at h
        rw [show scale 0 = 2 * r by simp [scale, hscale₀ hp]] at h
        linarith only [h]
      refine core_refine (C 0) D hp' U hU hM hmarks hQ ?_ hncore
      intro z
      cases z with
      | none =>
        change 2 * occurrences L (fun v => v ∈ fiber core D.code none) ≤ L.length
        have hm : 2 * occurrences L (fun v => ρ v < r) ≤ L.length := hhalf
        have hle := occurrences_mono (L := L) (p := fun v => v ∈ fiber core D.code none)
          (q := fun v => ρ v < r) (fun v _ hv => by
            have he := (D.code_zero v).mp (mem_fiber.mp hv).2
            have h := D.radius_outer he
            linarith only [h])
        omega
      | some z =>
        obtain ⟨j, b⟩ := z
        have hcut := cut_nonneg D hp' j
        cases b
        · change 2 * occurrences L (fun v => v ∈ fiber core D.code (some (j, false))) ≤ L.length
          have hs : 2 * occurrences L (fun v => x v j < c j) ≤ L.length := hmL j
          have hle := occurrences_mono (L := L) (p := fun v => v ∈ fiber core D.code (some (j, false)))
            (q := fun v => x v j < c j) (fun v _ hv => by
              have he := (signedCode_some.mp (mem_fiber.mp hv).2).1
              linarith only [(signedStatus_false hcut).mp he, hcut])
          omega
        · change 2 * occurrences L (fun v => v ∈ fiber core D.code (some (j, true))) ≤ L.length
          have hs : 2 * occurrences L (fun v => c j < x v j) ≤ L.length := hmR j
          have hle := occurrences_mono (L := L) (p := fun v => v ∈ fiber core D.code (some (j, true)))
            (q := fun v => c j < x v j) (fun v _ hv => by
              have he := (signedCode_some.mp (mem_fiber.mp hv).2).1
              linarith only [signedStatus_true.mp he, hcut])
          omega
  · have ha' : 0 < a / 2 := by positivity
    obtain ⟨J, hJ⟩ := dyadic_cover U ρ ha'
    have hlast : ¬(suffix J).Nonempty := by
      rintro ⟨v, hv⟩
      obtain ⟨hvu, hvB⟩ := Finset.mem_sdiff.mp hv
      apply hvB
      have hle : (2 : ℝ) ^ J ≤ (4 : ℝ) ^ J := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      exact mem_boxCell.mpr ⟨hvu, (C J).radius_inner
        ((hJ v hvu).trans (by dsimp [scale]; nlinarith only [mul_le_mul_of_nonneg_right hle ha.le]))⟩
    refine PartitionTree.peel J part suffix (fun j _ => hsplit j) (fun j _ => ?_)
      (fun j _ => .inl ((Finset.card_insert_le _ _).trans (by simp)))
      (fun j _ => ?_) (fun he => (hlast he).elim)
    · have hreg := regular_boxCell hU c (C j).cutoff
      exact intermediate_node hM Finset.sdiff_subset (.inr ⟨_, _, hU, hreg, rfl⟩)
        (one_radial_newEnds U (suffix j) (C j).cutoff false
          (fun v hv => by simp [suffix, B, hv]) (C j).radial)
    · apply shell_refine (C (j + 1)) (C j) (hscale j) U hU hM hmarks (houter j)
      change 2 * occurrences L (fun v => ¬inBox x c (C j).cutoff v) ≤ L.length
      have hmaj : L.length < 2 * occurrences L (fun v => ρ v ≤ r) := hmajor
      have hc := occurrences_compl L (fun v => ρ v ≤ r)
      have hle := occurrences_mono (L := L) (p := fun v => ¬inBox x c (C j).cutoff v)
        (q := fun v => ¬ρ v ≤ r) (fun v _ hv h => hv (hcontains v h j))
      omega

theorem hierarchy_of_regular (x : V → Fin k → ℝ) (R : Fin k → List V)
    (hR : OnOwnerArcs x R) (hstrict : StrictOwners x R) (U : Finset V)
    (hU : Regular x U) (hne : U.Nonempty) (hM : (cellMarks R U).length ≤ widthBound k) :
    Nonempty (PartitionTree (SparseNode x R) (SingletonRuns R) (SparseJoin x R) U) := by
  induction U using Finset.strongInduction with
  | _ U ih =>
    by_cases h : AtMostOnePosition x R U
    · have hn := node_marks (x := x) (R := R) (.inl hU) (by unfold widthBound at hM; omega)
      exact ⟨.leaf hne hn (singleton_of_one_position hstrict h)⟩
    · obtain ⟨T⟩ := sparse_partition_step x R hR hstrict U hU hne hM h
      exact T.exists_graft fun A hn _ ⟨hsub, hreg, hb⟩ => ih A hsub hreg hn hb

theorem capped_hierarchy (G : Instance V k) (R : Fin k → List V) (hR : G.IsSolution R) :
    Nonempty (PartitionTree (SparseNode (capped G) R) (SingletonRuns R) (SparseJoin (capped G) R)
      Finset.univ) := by
  have hchain := capped_solution G hR
  apply hierarchy_of_regular (capped G) R (capped_onOwnerArcs G hchain)
    (fun i => capped_strict_chain G (hchain i)) Finset.univ (Regular.univ _) ⟨G.s 0, Finset.mem_univ _⟩
  have hm := cellMarks_univ_le R
  have hk := le_geometryBudget k
  unfold widthBound
  omega

end

end DSPP.Sparse
