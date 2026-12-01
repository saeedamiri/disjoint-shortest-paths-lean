import DSPP.Sparse.SolverJoinCharge

namespace DSPP.Sparse.DirectRecords

/-- Scan one linked field at a time. The terminator is also a visit. -/
def member {α : Type*} [DecidableEq α] (v : α) : List α → Bool × ℕ
  | [] => (false, 1)
  | x :: xs =>
    if v = x then (true, 1) else
      let out := member v xs
      (out.1, out.2 + 1)

@[simp] theorem member_value {α : Type*} [DecidableEq α] (v : α) (xs : List α) :
    (member v xs).1 = decide (v ∈ xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : v = x <;> simp [member, h, ih]

theorem member_work {α : Type*} [DecidableEq α] (v : α) (xs : List α) :
    (member v xs).2 ≤ xs.length + 1 := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    by_cases h : v = x
    · simp [member, h]
    · simpa [member, h] using Nat.add_le_add_right ih 1

def all {α : Type*} (test : α → Bool × ℕ) : List α → Bool × ℕ
  | [] => (true, 0)
  | i :: is =>
    let first := test i
    if first.1 then
      let rest := all test is
      (rest.1, first.2 + rest.2)
    else (false, first.2)

@[simp] theorem all_value {α : Type*} (test : α → Bool × ℕ) (is : List α) :
    (all test is).1 = is.all (fun i => (test i).1) := by
  induction is with
  | nil => rfl
  | cons i is ih => cases h : (test i).1 <;> simp [all, h, ih]

theorem all_work {α : Type*} (test : α → Bool × ℕ) (is : List α) :
    (all test is).2 ≤ (is.map fun i => (test i).2).sum := by
  induction is with
  | nil => exact le_rfl
  | cons i is ih =>
    cases h : (test i).1 <;> simp [all, h, Nat.add_le_add_left ih]

private theorem sum_bound {α : Type*} (is : List α) (work : α → ℕ) (B : ℕ)
    (h : ∀ i, work i ≤ B) : (is.map work).sum ≤ is.length * B := by
  induction is with
  | nil => simp
  | cons i is ih =>
    simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add (h i) ih

theorem all_work_le {α : Type*} (test : α → Bool × ℕ) (is : List α) (B : ℕ)
    (h : ∀ i, (test i).2 ≤ B) : (all test is).2 ≤ is.length * B :=
  (all_work test is).trans (sum_bound is _ B h)

def mapOption {α β : Type*} (f : α → Option β × ℕ) : List α → Option (List β) × ℕ
  | [] => (some [], 0)
  | x :: xs =>
    let first := f x
    match first.1 with
    | none => (none, first.2)
    | some y =>
      let rest := mapOption f xs
      (rest.1.map (y :: ·), first.2 + rest.2)

@[simp] theorem mapOption_value {α β : Type*} (f : α → Option β × ℕ) (xs : List α) :
    (mapOption f xs).1 = xs.mapM (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : (f x).1 <;> simp [mapOption, h, ih, List.mapM_cons, Option.map_eq_bind]

theorem mapOption_work_le {α β : Type*} (f : α → Option β × ℕ) (xs : List α) (B : ℕ)
    (h : ∀ x, (f x).2 ≤ B) : (mapOption f xs).2 ≤ xs.length * B := by
  induction xs with
  | nil => simp [mapOption]
  | cons x xs ih =>
    cases h₁ : (f x).1
    · simpa [mapOption, h₁, Nat.succ_mul] using (h x).trans (Nat.le_add_left B (xs.length * B))
    · simpa [mapOption, h₁, Nat.succ_mul, Nat.add_comm] using Nat.add_le_add (h x) ih

def distinct {α : Type*} [DecidableEq α] : List α → Bool × ℕ
  | [] => (true, 1)
  | v :: vs =>
    let seen := member v vs
    if seen.1 then (false, seen.2 + 1) else
      let tail := distinct vs
      (tail.1, seen.2 + tail.2 + 1)

@[simp] theorem distinct_value {α : Type*} [DecidableEq α] (xs : List α) :
    (distinct xs).1 = decide xs.Nodup := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : x ∈ xs <;> simp [distinct, h, ih]

theorem distinct_work {α : Type*} [DecidableEq α] (xs : List α) :
    (distinct xs).2 ≤ (xs.length + 1) ^ 2 := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have h := member_work x xs
    cases he : (member x xs).1 <;>
      simp only [distinct, he, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> nlinarith

end DSPP.Sparse.DirectRecords

namespace DSPP.Sparse.EncodedFactors

open DirectRecords

variable {n k c x a : ℕ}

private def scanSetting (ports : List (Fin x)) (z : EndpointQuery.Assignment x a)
    (j : Fin x) : Option (Fin a) × ℕ :=
  let present := member j ports
  (if present.1 then some (z j) else none, present.2 + 1)

@[simp] private theorem scanSetting_value (F : EncodedFactors n k c x a) (i : Fin c)
    (z : EndpointQuery.Assignment x a) (j : Fin x) :
    (scanSetting (F.children.get i).ports z j).1 = F.endpointQuery.localSetting i z j := by
  by_cases h : j ∈ (F.children.get i).ports <;>
    simp [scanSetting, EndpointQuery.localSetting, endpointQuery, h]

private theorem scanSetting_work (ports : List (Fin x)) (z : EndpointQuery.Assignment x a)
    (j : Fin x) : (scanSetting ports z j).2 ≤ ports.length + 2 :=
  Nat.add_le_add_right (member_work j ports) 1

private def scanEnd (F : EncodedFactors n k c x a) (ports : List (Fin x))
    (z : EndpointQuery.Assignment x a) : EncodedEnd n x → Option (Fin n) × ℕ
  | .fixed v => (some v, 1)
  | .tail j =>
    let out := scanSetting ports z j
    (out.1.map fun v => (F.arcs.get v).1, out.2 + 2)
  | .head j =>
    let out := scanSetting ports z j
    (out.1.map fun v => (F.arcs.get v).2, out.2 + 2)

@[simp] private theorem scanEnd_value (F : EncodedFactors n k c x a) (i : Fin c)
    (z : EndpointQuery.Assignment x a) (e : EncodedEnd n x) :
    (scanEnd F (F.children.get i).ports z e).1 = readEnd F.arcs (F.endpointQuery.localSetting i z) e := by
  cases e <;> simp [scanEnd, readEnd]

private theorem scanEnd_work (F : EncodedFactors n k c x a) (ports : List (Fin x))
    (z : EndpointQuery.Assignment x a) (e : EncodedEnd n x) :
    (scanEnd F ports z e).2 ≤ ports.length + 4 := by
  cases e with
  | fixed v => simp [scanEnd]
  | tail j => exact Nat.add_le_add_right (scanSetting_work ports z j) 2
  | head j => exact Nat.add_le_add_right (scanSetting_work ports z j) 2

private def scanTemplate (F : EncodedFactors n k c x a) (ports : List (Fin x))
    (z : EndpointQuery.Assignment x a) (t : Fin k × EncodedEnd n x × EncodedEnd n x) :
    Option (EncodedDemand n k) × ℕ :=
  let left := scanEnd F ports z t.2.1
  let right := scanEnd F ports z t.2.2
  let value := do
    let u ← left.1
    let v ← right.1
    pure (t.1, u, v)
  (value, left.2 + right.2 + 5)

@[simp] private theorem scanTemplate_value (F : EncodedFactors n k c x a) (i : Fin c)
    (z : EndpointQuery.Assignment x a) (t : Fin k × EncodedEnd n x × EncodedEnd n x) :
    (scanTemplate F (F.children.get i).ports z t).1 =
      materialize F.arcs (F.endpointQuery.localSetting i z) t := by
  simp [scanTemplate, materialize]

private theorem scanTemplate_work (F : EncodedFactors n k c x a) (ports : List (Fin x))
    (z : EndpointQuery.Assignment x a) (t : Fin k × EncodedEnd n x × EncodedEnd n x) :
    (scanTemplate F ports z t).2 ≤ 2 * (ports.length + 4) + 5 := by
  have hl := scanEnd_work F ports z t.2.1
  have hr := scanEnd_work F ports z t.2.2
  change (scanEnd F ports z t.2.1).2 + (scanEnd F ports z t.2.2).2 + 5 ≤ _
  omega

private def scanEndpoints (mask : Vector Bool n) (ds : List (EncodedDemand n k)) : Bool × ℕ :=
  let out := distinct (ds.flatMap ends)
  (out.1 && ds.all (fun d => mask.get d.2.1 && mask.get d.2.2), out.2 + 5 * ds.length)

@[simp] private theorem scanEndpoints_value (mask : Vector Bool n) (ds : List (EncodedDemand n k)) :
    (scanEndpoints mask ds).1 = endpointCheck mask ds := by simp [scanEndpoints, endpointCheck]

private theorem scanEndpoints_work (mask : Vector Bool n) (ds : List (EncodedDemand n k)) :
    (scanEndpoints mask ds).2 ≤ (2 * ds.length + 1) ^ 2 + 5 * ds.length := by
  have h : (ds.flatMap ends).length ≤ 2 * ds.length := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      have hEnd : (ends d).length ≤ 2 := by unfold ends; split <;> simp
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  unfold scanEndpoints
  exact Nat.add_le_add_right ((distinct_work _).trans (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _)) _

private def scanKey (mask : Vector Bool n) (ds : List (EncodedDemand n k)) : List Bool × ℕ :=
  let alphabet := demandAlphabet n k
  let answers := alphabet.map fun d => member d ds
  let reads := (answers.map Prod.snd).sum
  (mask.toList ++ answers.map Prod.fst, 1 + n + 2 * ((k + 1) * (n + 1) ^ 2) + reads)

@[simp] private theorem scanKey_value (mask : Vector Bool n) (ds : List (EncodedDemand n k)) :
    (scanKey mask ds).1 = rowKey mask ds := by
  simp [scanKey, rowKey, List.map_map, Function.comp_def]

private theorem scanKey_work (mask : Vector Bool n) (ds : List (EncodedDemand n k)) :
    (scanKey mask ds).2 ≤ keyWork n k ds.length := by
  let A := (k + 1) * (n + 1) ^ 2
  have hAlphabet : (demandAlphabet n k).length ≤ A := by
    rw [length_demandAlphabet, show k * n * n = k * n ^ 2 by ring]
    exact Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left (Nat.le_succ _) _)
  have hReads := (DirectRecords.sum_bound (demandAlphabet n k) (fun d => (member d ds).2)
    (ds.length + 1) (fun d => member_work d ds)).trans (Nat.mul_le_mul_right _ hAlphabet)
  unfold scanKey keyWork
  simp only [List.map_map, Function.comp_def]
  change 1 + n + 2 * A + _ ≤ 1 + n + A * (ds.length + 3)
  rw [show A * (ds.length + 3) = 2 * A + A * (ds.length + 1) by ring]
  simpa only [Nat.add_assoc] using Nat.add_le_add_left hReads (1 + n + 2 * A)

private def scanPort (F : EncodedFactors n k c x a) (ports : List (Fin x))
    (z : EndpointQuery.Assignment x a) (j : Fin x) : Bool × ℕ :=
  let out := scanSetting ports z j
  (out.1.any fun v => (F.allowed.get j).get v, out.2 + 2)

private def scanCondition (ports : List (Fin x)) (z : EndpointQuery.Assignment x a)
    (rule : Fin x × Fin a) : Bool × ℕ :=
  let present := member rule.1 ports
  (if present.1 then decide (z rule.1 = rule.2) else true, present.2 + 3)

/-- Execute the direct child test with explicit membership scans and the
    production row trie. Fixed-width record access and arithmetic are the
    primitive visits metered here. The cost projection is used only to count
    the execution of the value projection. -/
def scanChild (F : EncodedFactors n k c x a) (i : Fin c)
    (z : EndpointQuery.Assignment x a) : Bool × ℕ :=
  let child := F.children.get i
  let ports := DirectRecords.all (scanPort F child.ports z) child.ports
  let built := mapOption (scanTemplate F child.ports z) child.templates
  let rules := DirectRecords.all (scanCondition child.ports z) F.conditions
  let out := match built.1 with
    | none => (false, 0)
    | some ds =>
      let endpoints := scanEndpoints child.mask ds
      let key := scanKey child.mask ds
      let found := F.rows.lookup key.1
      (endpoints.1 && found.1, endpoints.2 + key.2 + found.2)
  (ports.1 && out.1 && rules.1, 2 + ports.2 + built.2 + rules.2 + out.2)

@[simp] theorem scanChild_value (F : EncodedFactors n k c x a) (i : Fin c)
    (z : EndpointQuery.Assignment x a) :
    (F.scanChild i z).1 = F.childAccept i (F.endpointQuery.localSetting i z) := by
  unfold scanChild childAccept
  simp only [all_value, mapOption_value, scanTemplate_value, scanEndpoints_value, scanKey_value]
  unfold portCheck conditionCheck
  congr 2
  · simp [scanPort]
  · cases (F.children.get i).templates.mapM
      (materialize F.arcs (F.endpointQuery.localSetting i z)) <;> rfl
  · funext p
    rcases p with ⟨j, v⟩
    by_cases h : j ∈ (F.children.get i).ports <;>
      simp [scanCondition, h, EndpointQuery.localSetting, endpointQuery]

private theorem length_mapM_value {α β : Type*} (f : α → Option β) (xs : List α) (ys : List β)
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simpa [List.mapM_nil] using congrArg (Option.map List.length) h.symm
  | cons x xs ih =>
    cases hx : f x with
    | none => simp [List.mapM_cons, hx] at h
    | some y =>
      cases ht : xs.mapM f with
      | none => simp [List.mapM_cons, hx, ht] at h
      | some zs =>
        have he : y :: zs = ys := by simpa [List.mapM_cons, hx, ht] using h
        rw [← he, List.length_cons, List.length_cons, ih zs ht]

theorem scanChild_work (F : EncodedFactors n k c x a) (i : Fin c)
    (z : EndpointQuery.Assignment x a) :
    (F.scanChild i z).2 ≤
      (F.childAnswer i (F.endpointQuery.localSetting i z) (F.children.get i).ports.length).2 := by
  let child := F.children.get i
  let p := child.ports.length
  let t := child.templates.length
  let r := F.conditions.length
  let L := p + p + 4
  let ports := DirectRecords.all (scanPort F child.ports z) child.ports
  let built := mapOption (scanTemplate F child.ports z) child.templates
  let rules := DirectRecords.all (scanCondition child.ports z) F.conditions
  have hPorts : ports.2 ≤ p * (L + 3) := by
    apply all_work_le
    intro j
    have hj := scanSetting_work child.ports z j
    change (scanSetting child.ports z j).2 + 2 ≤ _
    unfold L p
    omega
  have hBuild : built.2 ≤ t * (2 * L + 5) := by
    apply mapOption_work_le
    intro u
    have hu := scanTemplate_work F child.ports z u
    unfold L p
    omega
  have hRules : rules.2 ≤ r * (p + L + 3) := by
    apply all_work_le
    intro j
    have hj := member_work j.1 child.ports
    change (member j.1 child.ports).2 + 3 ≤ _
    unfold L p
    omega
  have hBuilt : built.1 = child.templates.mapM (materialize F.arcs (F.endpointQuery.localSetting i z)) := by
    simp [built, child]
  have bound (w : ℕ) (hw : w ≤ (2 * t + 1) ^ 2 + 5 * t) :
      2 + ports.2 + built.2 + rules.2 + w ≤ childRecordWork p p t r := by
    change 2 + ports.2 + built.2 + rules.2 + w ≤
      2 + p + p + t + r + p * (L + 3) + t * (2 * L + 5) + r * (p + L + 3) +
        (2 * t + 1) ^ 2 + 5 * t
    omega
  unfold scanChild childAnswer
  change 2 + ports.2 + built.2 + rules.2 + (match built.1 with
    | none => (false, 0)
    | some ds =>
      let e := scanEndpoints child.mask ds
      let key := scanKey child.mask ds
      let found := F.rows.lookup key.1
      (e.1 && found.1, e.2 + key.2 + found.2)).2 ≤
      childRecordWork p p t r + (match child.templates.mapM (materialize F.arcs
        (F.endpointQuery.localSetting i z)) with
      | none => (false, 0)
      | some ds => let found := F.rows.lookup (rowKey child.mask ds)
                   (endpointCheck child.mask ds && found.1, keyWork n k ds.length + found.2)).2
  cases h : built.1 with
  | none => simpa [← hBuilt, h] using bound 0 (Nat.zero_le _)
  | some ds =>
    have hLen : ds.length = t := length_mapM_value _ _ _ (hBuilt.symm.trans h)
    have hEnd := scanEndpoints_work child.mask ds
    rw [hLen] at hEnd
    have hBase := bound _ hEnd
    have hKey := scanKey_work child.mask ds
    simp only [← hBuilt, h, scanKey_value]
    omega

end DSPP.Sparse.EncodedFactors
