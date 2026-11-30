import DSPP.Sparse.EncodedGroupQueries
import DSPP.Sparse.EncodedEndpointQuery

namespace DSPP.Sparse.EncodedGroupPlan

open EncodedArcWord

variable {n k c x a g width : ℕ}

def encodeAssignment (P : EncodedGroupPlan c x g) (width : ℕ)
    (z : EndpointQuery.Assignment x a) (i : Fin g) : List Bool :=
  pack width ((P.scope.get i).map z)

@[simp] theorem decode_assignment (P : EncodedGroupPlan c x g) (hFit : a ≤ 2 ^ width)
    (z : EndpointQuery.Assignment x a) (i : Fin g) :
    P.decode width i (P.encodeAssignment width z i) = some ((P.scope.get i).map z) := by
  unfold decode encodeAssignment
  simpa only [List.length_map] using unpack_pack width hFit ((P.scope.get i).map z)

private theorem restrict_assignment (E : EncodedFactors n k c x a) (f : Vector (Fin g) c)
    (z : EndpointQuery.Assignment x a) (t : Fin c) :
    (E.plan f).localSetting E (f.get t) (((E.plan f).scope.get (f.get t)).map z) t =
      E.endpointQuery.localSetting t z := by
  funext j
  by_cases hj : j ∈ (E.children.get t).ports
  · have hs := (E.mem_plan_scope f (f.get t) j).mpr ⟨t, rfl, hj⟩
    simp only [localSetting, EndpointQuery.localSetting, EncodedFactors.endpointQuery,
      EncodedSlots.get_map, hj, hs, ite_true]
  · simp only [localSetting, EndpointQuery.localSetting, EncodedFactors.endpointQuery, hj, ite_false]

private theorem pack_eq_iff (hFit : a ≤ 2 ^ width) {s t : List (Fin a)}
    (hl : s.length = t.length) : pack width s = pack width t ↔ s = t := by
  constructor
  · intro h
    have hs := unpack_pack width hFit s
    rw [h, hl, unpack_pack width hFit t] at hs
    exact (Option.some.inj hs).symm
  · exact congrArg (pack width)

theorem label_agreement (E : EncodedFactors n k c x a) (f : Vector (Fin g) c)
    (hFit : a ≤ 2 ^ width) {i j : Fin g} {u v : List Bool} {s t : List (Fin a)}
    (hu : (E.plan f).decode width i u = some s) (hv : (E.plan f).decode width j v = some t) :
    (E.plan f).label (a := a) width i j u = (E.plan f).label (a := a) width j i v ↔
      ∀ p ∈ ((E.plan f).shared.get i).get j,
        EncodedSlots.get ((E.plan f).scope.get i) s p = EncodedSlots.get ((E.plan f).scope.get j) t p := by
  let shared := ((E.plan f).shared.get i).get j
  let getLeft := EncodedSlots.get ((E.plan f).scope.get i) s
  let getRight := EncodedSlots.get ((E.plan f).scope.get j) t
  have hl : ∀ p ∈ shared, ∃ v, getLeft p = some v := fun p hp =>
    EncodedSlots.get_exists (pack_unpack hu).1 ((E.mem_plan_shared f i j p).mp hp).1
  have hr : ∀ p ∈ shared, ∃ v, getRight p = some v := fun p hp =>
    EncodedSlots.get_exists (pack_unpack hv).1 ((E.mem_plan_shared f i j p).mp hp).2
  simp only [label, hu, hv, ← E.plan_shared_symm f i j]
  change pack width (shared.filterMap getLeft) = pack width (shared.filterMap getRight) ↔ _
  rw [pack_eq_iff hFit ((EncodedSlots.length_filterMap _ _ hl).trans
    (EncodedSlots.length_filterMap _ _ hr).symm)]
  exact EncodedSlots.filterMap_eq_iff _ _ _ hl hr

theorem encode_accepted (E : EncodedFactors n k c x a) (f : Vector (Fin g) c)
    (hFit : a ≤ 2 ^ width) (z : EndpointQuery.Assignment x a) :
    ((E.plan f).countingJoin width E).Accepted ((E.plan f).encodeAssignment width z) ↔
      E.endpointQuery.accepts z = true := by
  constructor
  · intro h
    apply (E.endpointQuery.accepts_spec z).mpr
    intro t
    have ht := h.1 (f.get t)
    change (E.plan f).accept width E (f.get t) _ = true at ht
    rw [accept, decode_assignment _ hFit] at ht
    have hChild := List.all_eq_true.mp ht t ((E.mem_plan_members f _ t).mpr rfl)
    rw [restrict_assignment] at hChild
    exact hChild
  · intro h
    constructor
    · intro i
      change (E.plan f).accept width E i _ = true
      rw [accept, decode_assignment _ hFit]
      apply List.all_eq_true.mpr
      intro t ht
      rw [← (E.mem_plan_members f i t).mp ht, restrict_assignment]
      exact (E.endpointQuery.accepts_spec z).mp h t
    · intro p _
      change (E.plan f).label (a := a) width p.1 p.2 _ = (E.plan f).label (a := a) width p.2 p.1 _
      apply (label_agreement E f hFit (decode_assignment _ hFit z p.1) (decode_assignment _ hFit z p.2)).mpr
      intro j hj
      obtain ⟨hl, hr⟩ := (E.mem_plan_shared f p.1 p.2 j).mp hj
      simp [EncodedSlots.get_map, hl, hr]

private theorem encode_injective (E : EncodedFactors n k c x a) (f : Vector (Fin g) c)
    (hFit : a ≤ 2 ^ width) (hScope : ∀ j, ∃ i, j ∈ (E.plan f).scope.get i) :
    Function.Injective ((E.plan f).encodeAssignment (a := a) width) := by
  intro z y h
  funext j
  obtain ⟨i, hi⟩ := hScope j
  have he := congrFun h i
  have hm := (pack_eq_iff hFit (by simp [List.length_map])).mp he
  have hGet := congrArg (fun values => EncodedSlots.get ((E.plan f).scope.get i) values j) hm
  simpa only [EncodedSlots.get_map, hi, ite_true, Option.some.injEq] using hGet

private theorem exists_assignment (E : EncodedFactors n k c x a) (f : Vector (Fin g) c)
    (hFit : a ≤ 2 ^ width) (hScope : ∀ j, ∃ i, j ∈ (E.plan f).scope.get i)
    {words : Fin g → List Bool} (hLegal : ∀ i, words i ∈ ((E.plan f).countingJoin width E).network.settings i)
    (hAccept : ((E.plan f).countingJoin width E).Accepted words) :
    ∃ z, E.endpointQuery.accepts z = true ∧ (E.plan f).encodeAssignment width z = words := by
  classical
  choose values hValues using fun i => ((E.plan f).mem_settings width E i (words i)).mp (hLegal i)
  choose home hHome using hScope
  let get (i : Fin g) := EncodedSlots.get ((E.plan f).scope.get i) (values i)
  have hOccurrence (j : Fin x) : ∃ v, get (home j) j = some v :=
    EncodedSlots.get_exists (pack_unpack (hValues (home j))).1 (hHome j)
  choose z hz using hOccurrence
  have agreement (i j : Fin g) (hij : i < j) (p : Fin x)
      (hi : p ∈ (E.plan f).scope.get i) (hj : p ∈ (E.plan f).scope.get j) : get i p = get j p := by
    have he := hAccept.2 (i, j) (CountingNetwork.mem_pairs.mpr hij)
    exact (label_agreement E f hFit (hValues i) (hValues j)).mp he p
      ((E.mem_plan_shared f i j p).mpr ⟨hi, hj⟩)
  have hGet (i : Fin g) (j : Fin x) (hi : j ∈ (E.plan f).scope.get i) : get i j = some (z j) := by
    rw [← hz j]
    rcases lt_trichotomy i (home j) with h | h | h
    · exact agreement i (home j) h j hi (hHome j)
    · rw [h]
    · exact (agreement (home j) i h j (hHome j) hi).symm
  have hWords : (E.plan f).encodeAssignment width z = words := by
    funext i
    obtain ⟨hlen, hpack⟩ := pack_unpack (hValues i)
    have hm := EncodedSlots.eq_map (E.plan_scope_nodup f i) hlen z (hGet i)
    unfold encodeAssignment
    rw [← hm, hpack]
  refine ⟨z, (encode_accepted E f hFit z).mp ?_, hWords⟩
  rw [hWords]
  exact hAccept

/-- Legal, accepting network settings are in bijection with accepted crossing assignments. -/
theorem value_eq_exactValue (E : EncodedFactors n k c x a) (f : Vector (Fin g) c)
    (hFit : a ≤ 2 ^ width) (hPorts : ∀ j : Fin x, ∃ t : Fin c, j ∈ E.endpointQuery.ports t) :
    ((E.plan f).countingJoin width E).network.value = E.endpointQuery.exactValue := by
  have hScope (j : Fin x) : ∃ i, j ∈ (E.plan f).scope.get i := by
    obtain ⟨t, ht⟩ := hPorts j
    exact ⟨f.get t, (E.mem_plan_scope f _ j).mpr ⟨t, rfl, ht⟩⟩
  rw [CountingJoin.value_eq_count]
  congr 1
  symm
  unfold EndpointQuery.exactValue
  apply Finset.card_bij (fun z _ => (E.plan f).encodeAssignment width z)
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, (encode_accepted E f hFit z).mpr hz⟩
    exact ((E.plan f).mem_settings width E i _).mpr ⟨_, decode_assignment _ hFit z i⟩
  · intro z _ y _ he
    exact encode_injective E f hFit hScope he
  · intro words hw
    obtain ⟨hl, ha⟩ := Finset.mem_filter.mp hw
    obtain ⟨z, hz, he⟩ := exists_assignment E f hFit hScope (Fintype.mem_piFinset.mp hl) ha
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, he⟩

end DSPP.Sparse.EncodedGroupPlan
