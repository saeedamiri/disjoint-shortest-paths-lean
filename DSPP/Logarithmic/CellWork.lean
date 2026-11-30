import DSPP.Logarithmic.CellEnumeration

namespace DSPP.Logarithmic

variable {V : Type*} {k : ℕ}

/-- An exact input comparison used by a cell membership test. -/
inductive CellQuery (V : Type*) (k : ℕ)
  | coordinate (j : Fin k) (u v : V)
  | deviation (center : Fin k → V) (v : V) (j : Fin k) (r : CutIndex V k)

def CellQuery.answer (T : CellTests V k) : CellQuery V k → Bool
  | .coordinate j u v => T.coordinateLE j u v
  | .deviation c v j r => T.deviationLE c v j r

/-- A query schedule for a single vertex test. Absent bounds use dummy queries, which preserve
the uniform bound and may be skipped. -/
def queryPlan (D : CellIndex V k) (v : V) : List (CellQuery V k) :=
  (List.finRange k).flatMap fun j =>
    [.coordinate j ((D.1.1 j).getD v) v, .coordinate j v ((D.1.2 j).getD v)] ++
      D.2.elim [] fun (c, (lo, hi), r, _, _, _) =>
        [.deviation c v j (lo.getD none), .deviation c v j (hi.getD none),
          .deviation c v j r, .coordinate j (c j) v]

theorem queryPlan_length (D : CellIndex V k) (v : V) :
    (queryPlan D v).length ≤ 6 * k := by
  unfold queryPlan
  rcases D with ⟨B, _ | ⟨c, ⟨lo, hi⟩, r, σ, p, q⟩⟩
  · simp [List.length_flatMap, List.map_const', List.sum_replicate]
    omega
  · simp [List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]

/-- Agreeing on the finite schedule suffices to evaluate the membership test. -/
theorem test_of_agreeing_on_queryPlan {T T' : CellTests V k} (D : CellIndex V k) (v : V)
    (h : ∀ q ∈ queryPlan D v, q.answer T = q.answer T') : T.test D v = T'.test D v := by
  have in_plan (j : Fin k) (q : CellQuery V k)
      (hq : q ∈ [.coordinate j ((D.1.1 j).getD v) v, .coordinate j v ((D.1.2 j).getD v)] ++
        D.2.elim [] (fun (c, (lo, hi), r, _, _, _) =>
          [.deviation c v j (lo.getD none), .deviation c v j (hi.getD none),
            .deviation c v j r, .coordinate j (c j) v])) :
      q.answer T = q.answer T' :=
    h q (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hq⟩)
  have hb : T.inBox D.1 v = T'.inBox D.1 v := by
    unfold CellTests.inBox CellTests.inBoxOn
    congr 1
    funext j
    have hl := in_plan j (.coordinate j ((D.1.1 j).getD v) v) (by simp)
    have hu := in_plan j (.coordinate j v ((D.1.2 j).getD v)) (by simp)
    have hl' : (D.1.1 j).elim true (fun a => T.coordinateLE j a v) =
        (D.1.1 j).elim true (fun a => T'.coordinateLE j a v) := by
      cases he : D.1.1 j with
      | none => rfl
      | some a => simpa [CellQuery.answer, he] using hl
    have hu' : (D.1.2 j).elim true (fun b => T.coordinateLE j v b) =
        (D.1.2 j).elim true (fun b => T'.coordinateLE j v b) := by
      cases he : D.1.2 j with
      | none => rfl
      | some b => simpa [CellQuery.answer, he] using hu
    rw [hl', hu']
  rw [CellTests.test_eq T, CellTests.test_eq T', hb]
  rcases D with ⟨B, _ | ⟨c, ⟨lo, hi⟩, r, σ, p, q⟩⟩
  · rfl
  · simp only [Option.elim_some]
    have h₁ (j : Fin k) := in_plan j (.deviation c v j (lo.getD none)) (by simp)
    have h₂ (j : Fin k) := in_plan j (.deviation c v j (hi.getD none)) (by simp)
    have h₃ (j : Fin k) := in_plan j (.deviation c v j r) (by simp)
    have h₄ (j : Fin k) := in_plan j (.coordinate j (c j) v) (by simp)
    have hL : lo.elim false (fun a => T.withinRadius c a v) =
        lo.elim false (fun a => T'.withinRadius c a v) := by
      cases lo with
      | none => rfl
      | some a =>
        change T.withinRadius c a v = T'.withinRadius c a v
        unfold CellTests.withinRadius CellTests.withinRadiusOn
        congr 1
        funext j
        exact h₁ j
    have hU : hi.elim true (fun a => T.withinRadius c a v) =
        hi.elim true (fun a => T'.withinRadius c a v) := by
      cases hi with
      | none => rfl
      | some b =>
        change T.withinRadius c b v = T'.withinRadius c b v
        unfold CellTests.withinRadius CellTests.withinRadiusOn
        congr 1
        funext j
        exact h₂ j
    have hF : T.firstOutside c r σ v = T'.firstOutside c r σ v := by
      unfold CellTests.firstOutside CellTests.firstOutsideOn
      congr 1
      funext i
      exact congrArg Bool.not (h₃ (σ.symm i))
    have hC : T.signedCode c r σ v = T'.signedCode c r σ v := by
      simp only [CellTests.signedCode_eq]
      rw [hF]
      split
      · rfl
      · rename_i i _
        have he : T.coordinateLE (σ.symm i) (c (σ.symm i)) v =
            T'.coordinateLE (σ.symm i) (c (σ.symm i)) v := h₄ _
        dsimp only
        rw [he]
    rw [hL, hU, hC]

theorem generation_query_bound (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    (∑ d ∈ membershipTests V k, (queryPlan d.1 d.2).length) ≤
      descriptionBound k (Fintype.card V) * Fintype.card V * (6 * k) := by
  calc
    _ ≤ ∑ _ ∈ membershipTests V k, 6 * k := Finset.sum_le_sum fun _ _ => queryPlan_length _ _
    _ = (membershipTests V k).card * (6 * k) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (membershipTests_card_le V k)

/-- Discard the empty mask and suppress duplicates with a list scan. The second component
charges for the empty test and caps the scan at one comparison per retained mask. -/
def dedupMasks [DecidableEq V] : List (Finset V) → List (Finset V) × ℕ
  | [] => ([], 0)
  | U :: us =>
    let (kept, work) := dedupMasks us
    if U = ∅ then (kept, work + 1)
    else if U ∈ kept then (kept, work + kept.length + 1)
    else (U :: kept, work + kept.length + 1)

theorem dedupMasks_correct [DecidableEq V] (us : List (Finset V)) :
    (dedupMasks us).1.toFinset = us.toFinset.erase ∅ := by
  induction us with
  | nil => simp [dedupMasks]
  | cons U us ih =>
    by_cases hz : U = ∅
    · subst U
      ext S
      simp [dedupMasks, ih]
    · by_cases hm : U ∈ (dedupMasks us).1
      · have hu : U ∈ us := by
          have hh := List.mem_toFinset.mpr hm
          rw [ih] at hh
          exact List.mem_toFinset.mp (Finset.mem_erase.mp hh).2
        ext S
        simp only [dedupMasks, hz, ite_false, hm, ite_true, ih, Finset.mem_erase,
          List.mem_toFinset, List.mem_cons]
        grind
      · ext S
        simp only [dedupMasks, hz, ite_false, hm, List.mem_toFinset, List.mem_cons,
          Finset.mem_erase]
        have he : S ∈ (dedupMasks us).1 ↔ S ≠ ∅ ∧ S ∈ us := by
          simpa using Finset.ext_iff.mp ih S
        rw [he]
        grind

theorem dedupMasks_work [DecidableEq V] (us : List (Finset V)) :
    (dedupMasks us).1.length ≤ us.length ∧ (dedupMasks us).2 ≤ us.length ^ 2 := by
  induction us with
  | nil => simp [dedupMasks]
  | cons U us ih =>
    by_cases hz : U = ∅ <;> by_cases hmem : U ∈ (dedupMasks us).1 <;>
      simp only [dedupMasks, hz, hmem, ite_true, ite_false, List.length_cons] <;>
      constructor <;> nlinarith [ih.1, ih.2]

open Classical in
/-- A list order for the bounded description set gives the same family and makes the
deduplication comparison count explicit. -/
theorem CellTests.dedupMasks_family [Fintype V] [DecidableEq V] (T : CellTests V k)
    (ds : List (CellIndex V k)) (h : ds.toFinset = Finset.univ) :
    (dedupMasks (ds.map T.mask)).1.toFinset = T.family := by
  rw [dedupMasks_correct, CellTests.family]
  congr 1
  ext U
  have hm (d : CellIndex V k) : d ∈ ds := List.mem_toFinset.mp (h.symm ▸ Finset.mem_univ d)
  simp [List.mem_map, hm]

open Classical in
theorem generation_dedup_bound [Fintype V] [DecidableEq V] (T : CellTests V k)
    (ds : List (CellIndex V k)) (hn : ds.Nodup) :
    (dedupMasks (ds.map T.mask)).2 ≤ (descriptionBound k (Fintype.card V)) ^ 2 := by
  have hs : ds.length ≤ descriptionBound k (Fintype.card V) := by
    rw [← List.toFinset_card_of_nodup hn]
    exact (Finset.card_le_univ _).trans (cellIndex_card_le V k)
  have hw := (dedupMasks_work (ds.map T.mask)).2
  simp only [List.length_map] at hw
  exact hw.trans (Nat.pow_le_pow_left hs _)

open Classical in
/-- Generation visits one bounded Cartesian domain. Its preprocessing comparisons are
counted by the vertex membership tests and the mask comparisons used for deduplication. -/
theorem generation_comparisons_bound [Fintype V] [DecidableEq V] (T : CellTests V k)
    (ds : List (CellIndex V k)) (hn : ds.Nodup) (h : ds.toFinset = Finset.univ) :
    (dedupMasks (ds.map T.mask)).1.toFinset = T.family ∧
      ((∑ d ∈ membershipTests V k, (queryPlan d.1 d.2).length) +
        (dedupMasks (ds.map T.mask)).2) ≤
        descriptionBound k (Fintype.card V) * Fintype.card V * (6 * k) +
          (descriptionBound k (Fintype.card V)) ^ 2 :=
  ⟨T.dedupMasks_family ds h, Nat.add_le_add (generation_query_bound V k)
    (generation_dedup_bound T ds hn)⟩

/-- A membership signature on any complete vertex enumeration determines the mask. -/
theorem mask_signature_eq [DecidableEq V] (vs : List V) (hvs : ∀ v, v ∈ vs)
    (U S : Finset V) :
    vs.map (fun v => decide (v ∈ U)) = vs.map (fun v => decide (v ∈ S)) ↔ U = S := by
  constructor
  · intro h
    ext v
    have he := (List.map_inj_left.mp h) v (hvs v)
    exact ⟨fun hv => of_decide_eq_true (he ▸ decide_eq_true hv),
      fun hv => of_decide_eq_true (he.symm ▸ decide_eq_true hv)⟩
  · rintro rfl
    rfl

/-- With one bit per vertex, each mask comparison scans at most one vertex enumeration. -/
theorem generation_bit_cost_bound [Fintype V] [DecidableEq V] (T : CellTests V k)
    (ds : List (CellIndex V k)) (hn : ds.Nodup) :
    (∑ d ∈ membershipTests V k, (queryPlan d.1 d.2).length) +
      Fintype.card V * (dedupMasks (ds.map T.mask)).2 ≤
      descriptionBound k (Fintype.card V) * Fintype.card V * (6 * k) +
        Fintype.card V * (descriptionBound k (Fintype.card V)) ^ 2 :=
  Nat.add_le_add (generation_query_bound V k)
    (Nat.mul_le_mul_left _ (generation_dedup_bound T ds hn))

end DSPP.Logarithmic
