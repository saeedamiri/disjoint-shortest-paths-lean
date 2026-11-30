import DSPP.Sparse.EncodedWireQueries

namespace DSPP.Sparse.EncodedGroupPlan

variable {n k c x a g : ℕ}

attribute [local gcongr] Nat.add_le_add Nat.mul_le_mul Nat.pow_le_pow_left

/-- Dimensions of the prepared arrays and ordinary lists touched by a query.
The number of stored positive rows is independent of these bounds. -/
structure Fits (E : EncodedFactors n k c x a) (P : EncodedGroupPlan c x g) (b : ℕ) : Prop where
  vertices : n ≤ b
  roles : k ≤ b
  children : c ≤ b
  crossings : x ≤ b
  alphabet : a ≤ b
  groups : g ≤ b
  conditions : E.conditions.length ≤ b
  ports : ∀ i, (E.children.get i).ports.length ≤ b
  templates : ∀ i, (E.children.get i).templates.length ≤ b
  members : ∀ i, (P.members.get i).length ≤ b
  scope : ∀ i, (P.scope.get i).length ≤ b
  shared : ∀ i j, ((P.shared.get i).get j).length ≤ b

theorem childrenAnswer_work {E : EncodedFactors n k c x a} {P : EncodedGroupPlan c x g} {b : ℕ}
    (h : P.Fits E b) (i : Fin g) (vs : List (Fin a)) (cs : List (Fin c)) :
    (childrenAnswer E P i vs cs).2 ≤ 1 + cs.length * (1 + EncodedFactors.childWorkBound b b b b b b) := by
  induction cs with
  | nil => simp [childrenAnswer]
  | cons j cs ih =>
    have hChild := (E.childAnswer_work j (P.localSetting E i vs j) (P.scope.get i).length).trans
      (EncodedFactors.childWorkBound_mono h.vertices h.roles (h.scope i) (h.ports j) (h.templates j) h.conditions)
    simp only [childrenAnswer, List.length_cons, Nat.succ_mul]
    omega

theorem nodeWork_mono {slots bits b p : ℕ} (hs : slots ≤ b) (hw : bits ≤ p) :
    nodeWork slots bits ≤ nodeWork b p := by
  unfold nodeWork
  gcongr

theorem separatorWork_mono {slots shared width b : ℕ} (hs : slots ≤ b) (hh : shared ≤ b) :
    separatorWork slots shared width ≤ separatorWork b b width := by
  unfold separatorWork
  gcongr

theorem extractLabel_length (P : EncodedGroupPlan c x g) (width : ℕ) (i j : Fin g) (vs : List (Fin a)) :
    (P.extractLabel width i j vs).length ≤ ((P.shared.get i).get j).length * width := by
  rw [extractLabel, EncodedArcWord.length_pack]
  exact Nat.mul_le_mul_right _ (List.length_filterMap_le _ _)

def queryPayload : CountingQuery g → ℕ
  | .member _ w | .weight _ w => w.length
  | .interaction _ _ w v | .factor _ _ w v => w.length + v.length

def queryUnitBound (b width payload : ℕ) : ℕ :=
  6 + 2 * nodeWork b payload + 2 * (payload + 1) +
    (1 + b * (1 + EncodedFactors.childWorkBound b b b b b b)) +
    2 * separatorWork b b width + 2 * (b * width)

theorem queryAnswer_work {E : EncodedFactors n k c x a} {P : EncodedGroupPlan c x g} {b : ℕ}
    (h : P.Fits E b) (width : ℕ) (q : CountingQuery g) :
    (P.queryAnswer E width q).2 ≤ queryUnitBound b width (queryPayload q) := by
  cases q with
  | member i w =>
    have hw := nodeWork_mono (h.scope i) (Nat.le_refl w.length)
    simp only [queryAnswer, queryPayload, queryUnitBound]
    omega
  | weight i w =>
    have hw := nodeWork_mono (h.scope i) (Nat.le_refl w.length)
    simp only [queryAnswer, queryPayload, queryUnitBound]
    cases (P.nodeAnswer width a i w).join with
    | none => dsimp only; omega
    | some vs =>
      have hChildren := (childrenAnswer_work h i vs (P.members.get i)).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (h.members i)) 1)
      dsimp only
      omega
  | interaction i j w v =>
    have hw := nodeWork_mono (h.scope i) (Nat.le_add_right w.length v.length)
    have hv := nodeWork_mono (h.scope j) (Nat.le_add_left v.length w.length)
    simp only [queryAnswer, queryPayload, queryUnitBound]
    by_cases hij : i = j
    · simp only [ite_eq_left hij]
      omega
    · simp only [ite_eq_right hij]
      cases (P.nodeAnswer width a i w).join <;> cases (P.nodeAnswer width a j v).join
      all_goals dsimp only
      all_goals try omega
      rename_i vs us
      have hl := (P.extractLabel_length width i j vs).trans (Nat.mul_le_mul_right width (h.shared i j))
      have hr := (P.extractLabel_length width j i us).trans (Nat.mul_le_mul_right width (h.shared j i))
      have hwl := separatorWork_mono (width := width) (h.scope i) (h.shared i j)
      have hwr := separatorWork_mono (width := width) (h.scope j) (h.shared j i)
      omega
  | factor i j w θ =>
    have hw := nodeWork_mono (h.scope i) (Nat.le_add_right w.length θ.length)
    simp only [queryAnswer, queryPayload, queryUnitBound]
    split
    · omega
    · cases (P.nodeAnswer width a i w).join with
      | none => dsimp only; omega
      | some vs =>
        have hl := (P.extractLabel_length width i j vs).trans (Nat.mul_le_mul_right width (h.shared i j))
        have hwl := separatorWork_mono (width := width) (h.scope i) (h.shared i j)
        dsimp only
        omega

def indexBits (index : ℕ) : ℕ := index.log2 + 1

def wirePayload : CountingQuery.Wire → ℕ
  | .inl (_, w) | .inr (.inl (_, w)) => w.length
  | .inr (.inr (.inl (_, (w, v)))) | .inr (.inr (.inr (_, (w, v)))) => w.length + v.length

def wireIndices : CountingQuery.Wire → ℕ
  | .inl (i, _) | .inr (.inl (i, _)) => indexBits i
  | .inr (.inr (.inl ((i, j), _))) | .inr (.inr (.inr ((i, j), _))) => indexBits i + indexBits j

theorem decode_payload {wire : CountingQuery.Wire} {q : CountingQuery g} (h : CountingQuery.decode wire = some q) :
    queryPayload q = wirePayload wire := by
  rcases wire with ⟨i, w⟩ | (⟨i, w⟩ | (⟨⟨i, j⟩, w, v⟩ | ⟨⟨i, j⟩, w, v⟩))
  · by_cases hi : i < g <;> simp [CountingQuery.decode, hi] at h
    subst q
    rfl
  · by_cases hi : i < g <;> simp [CountingQuery.decode, hi] at h
    subst q
    rfl
  · by_cases hij : i < g ∧ j < g <;> simp [CountingQuery.decode, hij] at h
    subst q
    rfl
  · by_cases hij : i < g ∧ j < g <;> simp [CountingQuery.decode, hij] at h
    subst q
    rfl

def headerWork (groups : ℕ) (wire : CountingQuery.Wire) : ℕ :=
  5 + wirePayload wire + 2 * indexBits groups + wireIndices wire

/-- Scale record operations to allow binary arithmetic and indexed array reads.
Natural indices in rejected headers contribute their binary lengths. -/
def recordBitWork (b width : ℕ) (wire : CountingQuery.Wire) : ℕ :=
  4 * (b + width + wirePayload wire + wireIndices wire + 1) ^ 2

def wireQueryAnswer (E : EncodedFactors n k c x a) (P : EncodedGroupPlan c x g)
    (width b : ℕ) (wire : CountingQuery.Wire) : Option ℤ × ℕ :=
  match CountingQuery.decode (g := g) wire with
  | none => (none, headerWork g wire)
  | some q =>
    let out := P.queryAnswer E width q
    (out.1, headerWork g wire + out.2 * recordBitWork b width wire)

theorem wireQueryAnswer_value (E : EncodedFactors n k c x a) (P : EncodedGroupPlan c x g)
    (width b : ℕ) (wire : CountingQuery.Wire) :
    (P.wireQueryAnswer E width b wire).1 = (P.countingJoin width E).network.wireAnswer wire := by
  unfold wireQueryAnswer CountingNetwork.wireAnswer
  cases CountingQuery.decode (g := g) wire with
  | none => rfl
  | some q => exact P.queryAnswer_value E width q

/-- A polynomial in the prepared dimensions, slot width and actual wire size.
The bound is uniform over the positive trie, including the empty trie. -/
theorem wireQueryAnswer_work {E : EncodedFactors n k c x a} {P : EncodedGroupPlan c x g}
    {b : ℕ} (h : P.Fits E b) (width : ℕ) (wire : CountingQuery.Wire) :
    (P.wireQueryAnswer E width b wire).2 ≤ headerWork g wire +
      queryUnitBound b width (wirePayload wire) * recordBitWork b width wire := by
  unfold wireQueryAnswer
  cases hd : CountingQuery.decode (g := g) wire with
  | none => simp
  | some q =>
    have hWork := queryAnswer_work h width q
    rw [decode_payload hd] at hWork
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hWork) _

end DSPP.Sparse.EncodedGroupPlan
