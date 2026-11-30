import DSPP.Sparse.EncodedGroupQueries
import DSPP.Sparse.EncodedLocalWork

namespace DSPP.Sparse.EncodedGroupPlan

variable {n k c x a g : ℕ}

/-- Read a node word once. The outer option reports a length error. The inner
option reports an out-of-alphabet identifier in a word of the right length. -/
def nodeAnswer (P : EncodedGroupPlan c x g) (width alphabet : ℕ) (i : Fin g)
    (word : List Bool) : Option (Option (List (Fin alphabet))) :=
  if word.length = (P.scope.get i).length * width then some (P.decode width i word) else none

def nodeWork (slots bits : ℕ) : ℕ :=
  2 + 2 * slots + bits + 4 * (slots + 1) * (bits + 1) ^ 3

def childrenAnswer (E : EncodedFactors n k c x a) (P : EncodedGroupPlan c x g)
    (i : Fin g) (values : List (Fin a)) : List (Fin c) → Bool × ℕ
  | [] => (true, 1)
  | child :: rest =>
    let result := E.childAnswer child (P.localSetting E i values child) (P.scope.get i).length
    let tail := childrenAnswer E P i values rest
    (result.1 && tail.1, 1 + result.2 + tail.2)

@[simp] theorem childrenAnswer_value (E : EncodedFactors n k c x a) (P : EncodedGroupPlan c x g)
    (i : Fin g) (values : List (Fin a)) (cs : List (Fin c)) :
    (childrenAnswer E P i values cs).1 = cs.all (fun child => E.childAccept child (P.localSetting E i values child)) := by
  induction cs with
  | nil => rfl
  | cons child rest ih => simp only [childrenAnswer, List.all_cons, EncodedFactors.childAnswer_value, ih]

def extractLabel (P : EncodedGroupPlan c x g) (width : ℕ) (i j : Fin g) (values : List (Fin a)) : List Bool :=
  EncodedArcWord.pack width
    (((P.shared.get i).get j).filterMap (EncodedSlots.get (P.scope.get i) values))

def separatorWork (slots shared width : ℕ) : ℕ :=
  2 + slots + shared + shared * (slots + 4 + 3 * (width + 1))

private def yesNo (test : Prop) [Decidable test] : ℤ := if test then 1 else 0

def queryAnswer (E : EncodedFactors n k c x a) (P : EncodedGroupPlan c x g) (width : ℕ) :
    CountingQuery g → Option ℤ × ℕ
  | .member i w =>
    ((P.nodeAnswer width a i w).map (fun r => yesNo r.isSome), nodeWork (P.scope.get i).length w.length)
  | .weight i w =>
    let answer := match (P.nodeAnswer width a i w).join with
      | none => (none, 0)
      | some vs =>
        let out := childrenAnswer E P i vs (P.members.get i)
        (some (yesNo out.1), out.2)
    (answer.1, nodeWork (P.scope.get i).length w.length + answer.2)
  | .interaction i j w v =>
    let answer := if i = j then (none, 0) else
      match (P.nodeAnswer width a i w).join, (P.nodeAnswer width a j v).join with
      | some vs, some us =>
        let l := P.extractLabel width i j vs
        let r := P.extractLabel width j i us
        (some (yesNo (l = r)),
          separatorWork (P.scope.get i).length ((P.shared.get i).get j).length width +
          separatorWork (P.scope.get j).length ((P.shared.get j).get i).length width +
          l.length + r.length + 1)
      | _, _ => (none, 0)
    (answer.1, 2 + nodeWork (P.scope.get i).length w.length + nodeWork (P.scope.get j).length v.length + answer.2)
  | .factor i j w θ =>
    let answer := if i = j ∨ θ.length ≠ ((P.shared.get i).get j).length * width then (none, 0) else
      match (P.nodeAnswer width a i w).join with
      | none => (none, 0)
      | some vs =>
        let l := P.extractLabel width i j vs
        (some (yesNo (l = θ)),
          separatorWork (P.scope.get i).length ((P.shared.get i).get j).length width + l.length + θ.length + 1)
    (answer.1, 2 + θ.length + nodeWork (P.scope.get i).length w.length + answer.2)

private def legal (P : EncodedGroupPlan c x g) (width alphabet : ℕ) (i : Fin g) (w : List Bool) : Bool :=
  decide (w.length = (P.scope.get i).length * width) && (P.decode (a := alphabet) width i w).isSome

theorem queryAnswer_value (E : EncodedFactors n k c x a) (P : EncodedGroupPlan c x g) (width : ℕ)
    (q : CountingQuery g) : (P.queryAnswer E width q).1 = (P.countingJoin width E).network.answer q := by
  cases q with
  | member i w =>
    change (P.queryAnswer E width (.member i w)).1 =
      (if w.length = (P.scope.get i).length * width then some (yesNo (P.decode (a := a) width i w).isSome) else none)
    by_cases hw : w.length = (P.scope.get i).length * width <;> simp [queryAnswer, nodeAnswer, hw]
  | weight i w =>
    change (P.queryAnswer E width (.weight i w)).1 =
      (if P.legal width a i w then some (yesNo (P.accept width E i w)) else none)
    by_cases hw : w.length = (P.scope.get i).length * width <;>
      cases hd : P.decode (a := a) width i w <;> simp [queryAnswer, nodeAnswer, legal, accept, hw, hd]
  | interaction i j w v =>
    change (P.queryAnswer E width (.interaction i j w v)).1 =
      (if i ≠ j ∧ P.legal width a i w ∧ P.legal width a j v then
        some (yesNo (P.label (a := a) width i j w = P.label (a := a) width j i v)) else none)
    by_cases hij : i = j
    · simp [queryAnswer, hij]
    · by_cases hw : w.length = (P.scope.get i).length * width <;>
      by_cases hv : v.length = (P.scope.get j).length * width <;>
      cases hd : P.decode (a := a) width i w <;> cases he : P.decode (a := a) width j v <;>
      simp [queryAnswer, nodeAnswer, legal, extractLabel, label, hij, hw, hv, hd, he]
      rfl
  | factor i j w θ =>
    change (P.queryAnswer E width (.factor i j w θ)).1 =
      (if i ≠ j ∧ P.legal width a i w ∧ θ.length = ((P.shared.get i).get j).length * width then
        some (yesNo (P.label (a := a) width i j w = θ)) else none)
    by_cases hij : i = j
    · simp [queryAnswer, hij]
    · by_cases hθ : θ.length = ((P.shared.get i).get j).length * width <;>
      by_cases hw : w.length = (P.scope.get i).length * width <;>
      cases hd : P.decode (a := a) width i w <;>
      simp [queryAnswer, nodeAnswer, legal, extractLabel, label, hij, hθ, hw, hd]
      rfl

end DSPP.Sparse.EncodedGroupPlan
