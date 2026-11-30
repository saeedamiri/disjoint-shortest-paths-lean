import DSPP.Sparse.CountingJoin
import DSPP.Sparse.EncodedFactors
import DSPP.Sparse.EncodedSlots
import Batteries.Data.Vector.Lemmas

namespace DSPP.Sparse

open scoped BigOperators

/-- The local slots and separator slots are ordered by crossing position. -/
structure EncodedGroupPlan (children crossings groups : ℕ) where
  members : Vector (List (Fin children)) groups
  scope : Vector (List (Fin crossings)) groups
  shared : Vector (Vector (List (Fin crossings)) groups) groups

namespace EncodedFactors

variable {n k c x a g : ℕ}

def plan (E : EncodedFactors n k c x a) (assignment : Vector (Fin g) c) : EncodedGroupPlan c x g :=
  let members := Vector.ofFn fun i : Fin g => (List.finRange c).filter fun j => assignment.get j == i
  let scope := Vector.ofFn fun i : Fin g => (List.finRange x).filter fun j =>
    (members.get i).any fun t => decide (j ∈ (E.children.get t).ports)
  let shared := Vector.ofFn fun i : Fin g => Vector.ofFn fun j : Fin g =>
    (List.finRange x).filter fun v => decide (v ∈ scope.get i) && decide (v ∈ scope.get j)
  ⟨members, scope, shared⟩

@[simp] theorem mem_plan_members (E : EncodedFactors n k c x a) (assignment : Vector (Fin g) c)
    (i : Fin g) (j : Fin c) : j ∈ (E.plan assignment).members.get i ↔ assignment.get j = i := by
  simp [plan]

@[simp] theorem mem_plan_scope (E : EncodedFactors n k c x a) (assignment : Vector (Fin g) c)
    (i : Fin g) (j : Fin x) :
    j ∈ (E.plan assignment).scope.get i ↔ ∃ t : Fin c, assignment.get t = i ∧ j ∈ (E.children.get t).ports := by
  simp [plan, List.any_eq_true]

@[simp] theorem mem_plan_shared (E : EncodedFactors n k c x a) (assignment : Vector (Fin g) c)
    (i j : Fin g) (v : Fin x) :
    v ∈ ((E.plan assignment).shared.get i).get j ↔
      v ∈ (E.plan assignment).scope.get i ∧ v ∈ (E.plan assignment).scope.get j := by
  simp only [plan, Vector.get_ofFn, List.mem_filter, List.mem_finRange, Bool.and_eq_true,
    decide_eq_true_eq, true_and]

theorem plan_scope_nodup (E : EncodedFactors n k c x a) (assignment : Vector (Fin g) c) (i : Fin g) :
    ((E.plan assignment).scope.get i).Nodup := by
  simp only [plan, Vector.get_ofFn]
  exact (List.nodup_finRange _).filter _

theorem plan_shared_symm (E : EncodedFactors n k c x a) (assignment : Vector (Fin g) c) (i j : Fin g) :
    ((E.plan assignment).shared.get i).get j = ((E.plan assignment).shared.get j).get i := by
  simp only [plan, Vector.get_ofFn]
  congr 1
  funext v
  exact Bool.and_comm _ _

end EncodedFactors

namespace EncodedGroupPlan

variable {n k c x a g : ℕ} (plan : EncodedGroupPlan c x g) (width : ℕ)

def decode (i : Fin g) (word : List Bool) : Option (List (Fin a)) :=
  EncodedArcWord.unpack width a (plan.scope.get i).length word

def localSetting (E : EncodedFactors n k c x a) (i : Fin g) (values : List (Fin a))
    (j : Fin c) (v : Fin x) : Option (Fin a) :=
  if v ∈ (E.children.get j).ports then EncodedSlots.get (plan.scope.get i) values v else none

def accept (E : EncodedFactors n k c x a) (i : Fin g) (word : List Bool) : Bool :=
  match plan.decode width i word with
  | none => false
  | some values => (plan.members.get i).all fun j => E.childAccept j (plan.localSetting E i values j)

def label (i j : Fin g) (word : List Bool) : List Bool :=
  match plan.decode (a := a) width i word with
  | none => []
  | some values => EncodedArcWord.pack width
      (((plan.shared.get i).get j).filterMap (EncodedSlots.get (plan.scope.get i) values))

def countingJoin (E : EncodedFactors n k c x a) : CountingJoin g where
  length i := (plan.scope.get i).length * width
  legal i word := (plan.decode (a := a) width i word).isSome
  accept := plan.accept width E
  capacity i j := ((plan.shared.get i).get j).length * width
  label := plan.label (a := a) width

theorem mem_settings (E : EncodedFactors n k c x a) (i : Fin g) (word : List Bool) :
    word ∈ (plan.countingJoin width E).network.settings i ↔ ∃ values, plan.decode (a := a) width i word = some values := by
  rw [CountingNetwork.mem_settings]
  cases h : plan.decode (a := a) width i word with
  | none => simp [CountingJoin.network, countingJoin, h]
  | some values =>
    obtain ⟨hcount, hpack⟩ := EncodedArcWord.pack_unpack h
    have hlen : word.length = (plan.scope.get i).length * width := by
      rw [← hpack, EncodedArcWord.length_pack, hcount]
    simp [CountingJoin.network, countingJoin, h, hlen]

theorem valid (E : EncodedFactors n k c x a) (assignment : Vector (Fin g) c) (P : ℕ)
    (hP : 1 ≤ P) (hLength : ∀ i, ((E.plan assignment).countingJoin width E).length i ≤ P)
    (hCapacity : ∀ i, ∑ j ∈ Finset.univ.erase i, ((E.plan assignment).countingJoin width E).capacity i j ≤ P) :
    ((E.plan assignment).countingJoin width E).network.Valid P 1 := by
  apply CountingJoin.network_valid
  refine ⟨hP, hLength, hCapacity, ?_, ?_⟩
  · intro i j
    simp only [countingJoin, E.plan_shared_symm assignment i j]
  · intro i j _ word hw
    obtain ⟨values, hv⟩ := ((E.plan assignment).mem_settings width E i word).mp hw
    have hcount := (EncodedArcWord.pack_unpack hv).1
    simp only [countingJoin, label, hv, EncodedArcWord.length_pack]
    congr 1
    exact EncodedSlots.length_filterMap _ _ fun v hv =>
      EncodedSlots.get_exists hcount ((E.mem_plan_shared assignment i j v).mp hv).1

end EncodedGroupPlan
end DSPP.Sparse
