import DSPP.Logarithmic.Regions

open Classical

namespace DSPP.Sparse

variable {V : Type*} [DecidableEq V]

/-- Every child is nonempty and proper, and the children are a disjoint cover. -/
structure Partition (U : Finset V) (children : Finset (Finset V)) : Prop where
  parent_nonempty : U.Nonempty
  child_nonempty : ∀ A ∈ children, A.Nonempty
  child_proper : ∀ A ∈ children, A ⊂ U
  disjoint : (children : Set (Finset V)).PairwiseDisjoint id
  cover : children.biUnion id = U

theorem Partition.binary {U A B : Finset V} (ha : A.Nonempty) (hb : B.Nonempty)
    (hd : Disjoint A B) (hU : A ∪ B = U) : Partition U {A, B} := by
  subst U
  refine ⟨ha.mono Finset.subset_union_left, ?_, ?_, ?_, by simp⟩
  · intro S h
    rcases (by simpa using h : S = A ∨ S = B) with rfl | rfl <;> assumption
  · intro S h
    have hcard := Finset.card_union_of_disjoint hd
    have hca := Finset.card_pos.mpr ha
    have hcb := Finset.card_pos.mpr hb
    rcases (by simpa using h : S = A ∨ S = B) with rfl | rfl
    · exact Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_union_left, fun he => by rw [← he] at hcard; omega⟩
    · exact Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_union_right, fun he => by rw [← he] at hcard; omega⟩
  · intro S hS T hT hn
    change Disjoint S T
    change S ∈ ({A, B} : Finset (Finset V)) at hS
    change T ∈ ({A, B} : Finset (Finset V)) at hT
    rcases (by simpa using hS : S = A ∨ S = B) with hs | hs <;>
      rcases (by simpa using hT : T = A ∨ T = B) with ht | ht
    · exact (hn (hs.trans ht.symm)).elim
    · simpa only [hs, ht] using hd
    · simpa only [hs, ht] using hd.symm
    · exact (hn (hs.trans ht.symm)).elim

section Fibers

variable {α : Type*} [Fintype α] [DecidableEq α]

def fiber (U : Finset V) (f : V → α) (z : α) : Finset V := U.filter fun v => f v = z

omit [DecidableEq V] [Fintype α] in
@[simp] theorem mem_fiber {U : Finset V} {f : V → α} {z : α} {v : V} :
    v ∈ fiber U f z ↔ v ∈ U ∧ f v = z := Finset.mem_filter

def fibers (U : Finset V) (f : V → α) : Finset (Finset V) :=
  (Finset.univ.image (fiber U f)).erase ∅

theorem mem_fibers {U A : Finset V} {f : V → α} :
    A ∈ fibers U f ↔ A.Nonempty ∧ ∃ z, fiber U f z = A := by
  simp [fibers, Finset.nonempty_iff_ne_empty]

theorem fibers_card (U : Finset V) (f : V → α) : (fibers U f).card ≤ Fintype.card α := by
  have h : (Finset.univ.image (fiber U f)).card ≤ Finset.card (Finset.univ : Finset α) :=
    Finset.card_image_le
  rw [Finset.card_univ] at h
  exact (Finset.card_le_card (Finset.erase_subset _ _)).trans h

theorem fibers_partition (U : Finset V) (hn : U.Nonempty) (f : V → α) (hproper : U ∉ fibers U f) :
    Partition U (fibers U f) := by
  refine ⟨hn, fun _ h => (mem_fibers.mp h).1, ?_, ?_, ?_⟩
  · intro A h
    obtain ⟨_, z, rfl⟩ := mem_fibers.mp h
    exact Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun he => hproper ((congrArg (· ∈ fibers U f) he).mp h)⟩
  · intro A hA B hB hn
    obtain ⟨_, z, rfl⟩ := mem_fibers.mp hA
    obtain ⟨_, y, rfl⟩ := mem_fibers.mp hB
    change Disjoint (fiber U f z) (fiber U f y)
    rw [Finset.disjoint_left]
    intro v hv hw
    exact hn (congrArg (fiber U f) ((mem_fiber.mp hv).2.symm.trans (mem_fiber.mp hw).2))
  · ext v
    constructor
    · intro hv
      obtain ⟨A, hA, hv⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨_, z, rfl⟩ := mem_fibers.mp hA
      exact (mem_fiber.mp hv).1
    · intro hv
      have h : v ∈ fiber U f (f v) := mem_fiber.mpr ⟨hv, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨_, mem_fibers.mpr ⟨⟨v, h⟩, _, rfl⟩, h⟩

end Fibers

/-- Join witnesses apply to the exact family of children at each split. -/
inductive PartitionTree (Node Leaf : Finset V → Prop)
    (Join : Finset V → Finset (Finset V) → Prop) : Finset V → Type _
  | leaf {U} (nonempty : U.Nonempty) (node : Node U) (leaf : Leaf U) :
      PartitionTree Node Leaf Join U
  | split {U children} (node : Node U) (partition : Partition U children)
      (join : Join U children)
      (subtree : ∀ A ∈ children, PartitionTree Node Leaf Join A) :
      PartitionTree Node Leaf Join U

namespace PartitionTree

variable {Node Leaf Leaf' : Finset V → Prop} {Join : Finset V → Finset (Finset V) → Prop}
  {U A B : Finset V}

def graft : {U : Finset V} → PartitionTree Node Leaf Join U →
    (∀ S, S.Nonempty → Node S → Leaf S → PartitionTree Node Leaf' Join S) →
    PartitionTree Node Leaf' Join U
  | _, .leaf hn hN hL, replace => replace _ hn hN hL
  | _, .split hN hp hJ sub, replace => .split hN hp hJ (fun S hs => graft (sub S hs) replace)

theorem exists_graft (T : PartitionTree Node Leaf Join U)
    (replace : ∀ S, S.Nonempty → Node S → Leaf S → Nonempty (PartitionTree Node Leaf' Join S)) :
    Nonempty (PartitionTree Node Leaf' Join U) :=
  ⟨T.graft fun S hn hN hL => Classical.choice (replace S hn hN hL)⟩

theorem combine (hN : Node U) (hd : Disjoint A B) (hU : A ∪ B = U)
    (hJ : Join U {A, B}) (left : A.Nonempty → Nonempty (PartitionTree Node Leaf Join A))
    (right : B.Nonempty → Nonempty (PartitionTree Node Leaf Join B))
    (hn : U.Nonempty) : Nonempty (PartitionTree Node Leaf Join U) := by
  by_cases ha : A.Nonempty
  · by_cases hb : B.Nonempty
    · obtain ⟨L⟩ := left ha
      obtain ⟨R⟩ := right hb
      refine ⟨.split hN (Partition.binary ha hb hd hU) hJ (fun S h => ?_)⟩
      by_cases he : S = A
      · rw [he]; exact L
      · have hb' : S = B := (show S = A ∨ S = B by simpa using h).resolve_left he
        rw [hb']; exact R
    · rw [Finset.not_nonempty_iff_eq_empty.mp hb, Finset.union_empty] at hU
      exact hU ▸ left ha
  · rw [Finset.not_nonempty_iff_eq_empty.mp ha, Finset.empty_union] at hU
    exact hU ▸ right (hU ▸ hn)

theorem refine_fibers {α : Type*} [Fintype α] [DecidableEq α]
    (f : V → α) (hn : U.Nonempty) (hN : Node U) (hJ : Join U (fibers U f))
    (sub : ∀ z, (fiber U f z).Nonempty → Nonempty (PartitionTree Node Leaf Join (fiber U f z))) :
    Nonempty (PartitionTree Node Leaf Join U) := by
  by_cases h : U ∈ fibers U f
  · obtain ⟨hn, z, hz⟩ := mem_fibers.mp h
    have hzn : (fiber U f z).Nonempty := by rwa [hz]
    simpa only [hz] using sub z hzn
  · refine ⟨.split hN (fibers_partition U hn f h) hJ (fun A hA => ?_)⟩
    have hz : ∃ z, fiber U f z = A := (mem_fibers.mp hA).2
    let z := Classical.choose hz
    have he := Classical.choose_spec hz
    have hzn : (fiber U f z).Nonempty := by rw [he]; exact (mem_fibers.mp hA).1
    rw [← he]
    exact Classical.choice (sub z hzn)

theorem peel (m : ℕ) (part suffix : ℕ → Finset V)
    (step : ∀ j < m, Disjoint (part j) (suffix (j + 1)) ∧ part j ∪ suffix (j + 1) = suffix j)
    (nodes : ∀ j < m, Node (suffix j))
    (joins : ∀ j < m, Join (suffix j) {part j, suffix (j + 1)})
    (finish_part : ∀ j < m, (part j).Nonempty → Nonempty (PartitionTree Node Leaf Join (part j)))
    (finish_last : (suffix m).Nonempty → Nonempty (PartitionTree Node Leaf Join (suffix m))) :
    (suffix 0).Nonempty → Nonempty (PartitionTree Node Leaf Join (suffix 0)) := by
  induction m generalizing part suffix with
  | zero => exact finish_last
  | succ m ih =>
    have h₀ : 0 < m + 1 := Nat.zero_lt_succ _
    obtain ⟨hd, he⟩ := step 0 h₀
    apply combine (nodes 0 h₀) hd he (joins 0 h₀) (finish_part 0 h₀)
    apply ih (fun j => part (j + 1)) (fun j => suffix (j + 1))
    · exact fun j hj => step (j + 1) (by omega)
    · exact fun j hj => nodes (j + 1) (by omega)
    · exact fun j hj => joins (j + 1) (by omega)
    · exact fun j hj => finish_part (j + 1) (by omega)
    · exact finish_last

end PartitionTree

end DSPP.Sparse
