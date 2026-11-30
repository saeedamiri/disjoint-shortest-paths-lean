import DSPP.Sparse.EncodedFactors

namespace DSPP.Sparse.EncodedFactors

variable {n k c x a : ℕ}

attribute [local gcongr] Nat.add_le_add Nat.mul_le_mul Nat.pow_le_pow_left

@[simp] theorem length_demandAlphabet (n k : ℕ) :
    (demandAlphabet n k).length = k * n * n := by
  simp [demandAlphabet, List.length_flatMap, Nat.mul_assoc]

@[simp] theorem length_rowKey (mask : Vector Bool n) (ds : List (EncodedDemand n k)) :
    (rowKey mask ds).length = n + k * n * n := by
  simp [rowKey]

/-- Charge the fixed-size vertex mask, nested alphabet construction and all
demand comparisons used to create its characteristic word. -/
def keyWork (vertices roles demands : ℕ) : ℕ :=
  1 + vertices + (roles + 1) * (vertices + 1) ^ 2 * (demands + 3)

/-- A local lookup scans the child's ports and then the group's slots. Charge
both scans at every port, template endpoint and applicable condition. The
other terms cover the graph reads and the pairwise endpoint checks. -/
def childRecordWork (slots ports templates conditions : ℕ) : ℕ :=
  let lookup := ports + slots + 4
  2 + slots + ports + templates + conditions + ports * (lookup + 3) + templates * (2 * lookup + 5) +
    conditions * (ports + lookup + 3) + (2 * templates + 1) ^ 2 + 5 * templates

def childWorkBound (vertices roles slots ports templates conditions : ℕ) : ℕ :=
  childRecordWork slots ports templates conditions + keyWork vertices roles templates +
    (vertices + roles * vertices * vertices + 1)

def childAnswer (E : EncodedFactors n k c x a) (i : Fin c)
    (loc : Fin x → Option (Fin a)) (slots : ℕ) : Bool × ℕ :=
  let child := E.children.get i
  let records := childRecordWork slots child.ports.length child.templates.length E.conditions.length
  let result := match child.templates.mapM (materialize E.arcs loc) with
    | none => (false, 0)
    | some ds =>
      let out := E.rows.lookup (rowKey child.mask ds)
      (endpointCheck child.mask ds && out.1, keyWork n k ds.length + out.2)
  (E.portCheck i loc && result.1 && E.conditionCheck i loc, records + result.2)

@[simp] theorem childAnswer_value (E : EncodedFactors n k c x a) (i : Fin c)
    (loc : Fin x → Option (Fin a)) (slots : ℕ) : (E.childAnswer i loc slots).1 = E.childAccept i loc := by
  simp only [childAnswer, childAccept]
  cases (E.children.get i).templates.mapM (materialize E.arcs loc) <;> rfl

private theorem length_mapM_some {α β : Type*} (f : α → Option β) (xs : List α) (ys : List β)
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simpa [List.mapM_nil] using congrArg (Option.map List.length) h.symm
  | cons v xs ih =>
    cases hv : f v with
    | none => simp [List.mapM_cons, hv] at h
    | some w =>
      cases ht : xs.mapM f with
      | none => simp [List.mapM_cons, hv, ht] at h
      | some zs =>
        have he : w :: zs = ys := by simpa [List.mapM_cons, hv, ht] using h
        rw [← he, List.length_cons, List.length_cons, ih zs ht]

theorem childAnswer_work (E : EncodedFactors n k c x a) (i : Fin c)
    (loc : Fin x → Option (Fin a)) (slots : ℕ) :
    (E.childAnswer i loc slots).2 ≤ childWorkBound n k slots
      (E.children.get i).ports.length (E.children.get i).templates.length E.conditions.length := by
  unfold childAnswer childWorkBound
  cases h : (E.children.get i).templates.mapM (materialize E.arcs loc) with
  | none => simp [h]; omega
  | some ds =>
    have hd := length_mapM_some _ _ ds h
    simp only [h, hd, Nat.add_assoc]
    gcongr
    simpa only [length_rowKey, Nat.add_assoc] using E.rows.lookup_work (rowKey (E.children.get i).mask ds)

theorem childWorkBound_mono {vertices roles slots ports templates conditions b : ℕ}
    (hn : vertices ≤ b) (hk : roles ≤ b) (hs : slots ≤ b) (hp : ports ≤ b)
    (ht : templates ≤ b) (hf : conditions ≤ b) :
    childWorkBound vertices roles slots ports templates conditions ≤ childWorkBound b b b b b b := by
  unfold childWorkBound childRecordWork keyWork
  dsimp only
  gcongr

end DSPP.Sparse.EncodedFactors
