import DSPP.Sparse.EncodedGroupQueries

namespace DSPP.Sparse.EncodedGroupPlan

open scoped BigOperators

variable {n k c x a g : ℕ}

/-- Grouping two endpoint children may identify their groups. In either case,
their crossing slot is shared with at most one other group. -/
theorem sum_capacity_le_length (E : EncodedFactors n k c x a) (f : Vector (Fin g) c)
    (width : ℕ)
    (hPorts : ∀ v : Fin x, ∃ l r : Fin c,
      ∀ t : Fin c, v ∈ (E.children.get t).ports ↔ t = l ∨ t = r)
    (i : Fin g) :
    ∑ j ∈ Finset.univ.erase i, ((E.plan f).countingJoin width E).capacity i j ≤
      ((E.plan f).countingJoin width E).length i := by
  let neighbors := (Finset.univ : Finset (Fin g)).erase i
  let shared := fun j => (((E.plan f).shared.get i).get j).toFinset
  let scope := ((E.plan f).scope.get i).toFinset
  have hScope (v : Fin x) : ∃ l r : Fin g,
      ∀ j : Fin g, v ∈ (E.plan f).scope.get j ↔ j = l ∨ j = r := by
    obtain ⟨l, r, h⟩ := hPorts v
    refine ⟨f.get l, f.get r, fun j => ?_⟩
    rw [E.mem_plan_scope]
    constructor
    · rintro ⟨t, rfl, ht⟩
      rcases (h t).mp ht with htl | htr
      · exact Or.inl (congrArg f.get htl)
      · exact Or.inr (congrArg f.get htr)
    · rintro (rfl | rfl)
      · exact ⟨l, rfl, (h l).mpr (Or.inl rfl)⟩
      · exact ⟨r, rfl, (h r).mpr (Or.inr rfl)⟩
  have hShared (j : Fin g) (v : Fin x) : v ∈ shared j ↔
      v ∈ (E.plan f).scope.get i ∧ v ∈ (E.plan f).scope.get j :=
    List.mem_toFinset.trans (E.mem_plan_shared f i j v)
  have hDisjoint : (neighbors : Set (Fin g)).PairwiseDisjoint shared := by
    intro j hj l hl hjl
    apply Finset.disjoint_left.mpr
    intro v hvj hvl
    obtain ⟨u, w, h⟩ := hScope v
    have hi := (h i).mp ((hShared j v).mp hvj).1
    have hj' := (h j).mp ((hShared j v).mp hvj).2
    have hl' := (h l).mp ((hShared l v).mp hvl).2
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hli : l ≠ i := (Finset.mem_erase.mp hl).1
    rcases hi with hi | hi
    · exact hjl ((hj'.resolve_left (hi ▸ hji)).trans (hl'.resolve_left (hi ▸ hli)).symm)
    · exact hjl ((hj'.resolve_right (hi ▸ hji)).trans (hl'.resolve_right (hi ▸ hli)).symm)
  have hSubset : neighbors.biUnion shared ⊆ scope := by
    intro v hv
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
    exact List.mem_toFinset.mpr ((hShared j v).mp hj).1
  have hCard (j : Fin g) : (shared j).card = (((E.plan f).shared.get i).get j).length := by
    apply List.toFinset_card_of_nodup
    simp only [EncodedFactors.plan, Vector.get_ofFn]
    exact (List.nodup_finRange _).filter _
  have hSlots : ∑ j ∈ neighbors, (((E.plan f).shared.get i).get j).length ≤
      ((E.plan f).scope.get i).length := by
    calc
      _ = ∑ j ∈ neighbors, (shared j).card := Finset.sum_congr rfl fun j _ => (hCard j).symm
      _ = (neighbors.biUnion shared).card := (Finset.card_biUnion hDisjoint).symm
      _ ≤ scope.card := Finset.card_le_card hSubset
      _ = _ := List.toFinset_card_of_nodup (E.plan_scope_nodup f i)
  change ∑ j ∈ neighbors, (((E.plan f).shared.get i).get j).length * width ≤ _
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right width hSlots

theorem valid_of_endpoint_ports (E : EncodedFactors n k c x a) (f : Vector (Fin g) c)
    (width budget : ℕ) (hBudget : 1 ≤ budget)
    (hLength : ∀ i, ((E.plan f).countingJoin width E).length i ≤ budget)
    (hPorts : ∀ v : Fin x, ∃ l r : Fin c,
      ∀ t : Fin c, v ∈ (E.children.get t).ports ↔ t = l ∨ t = r) :
    ((E.plan f).countingJoin width E).network.Valid budget 1 :=
  valid width E f budget hBudget hLength fun i => (sum_capacity_le_length E f width hPorts i).trans (hLength i)

end DSPP.Sparse.EncodedGroupPlan
