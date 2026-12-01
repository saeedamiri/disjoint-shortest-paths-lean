import DSPP.Sparse.SolverBackend
import DSPP.Sparse.SolverDirectEnumeration

namespace DSPP.Sparse

open Instance Logarithmic CrossingPattern
open scoped BigOperators

private def leastLoaded {g : ℕ} (hg : 0 < g) (load : Fin g → ℕ) : Fin g :=
  (List.finRange g).foldl (fun best i => if load i < load best then i else best) ⟨0, hg⟩

/-- Schedule each child as a unit. The load is measured in ports before shared
    occurrences within one group are identified. -/
private def schedule {g : ℕ} (hg : 0 < g) : List ℕ → (Fin g → ℕ) × List (Fin g)
  | [] => (fun _ => 0, [])
  | w :: ws =>
    let (load, is) := schedule hg ws
    let j := leastLoaded hg load
    (fun i => if i = j then load i + w else load i, j :: is)

private theorem schedule_length {g : ℕ} (hg : 0 < g) (ws : List ℕ) :
    (schedule hg ws).2.length = ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [schedule, ih]

private theorem leastLoaded_le {g : ℕ} (hg : 0 < g) (load : Fin g → ℕ) (i : Fin g) :
    load (leastLoaded hg load) ≤ load i := by
  let step := fun (best j : Fin g) => if load j < load best then j else best
  have hStep (best j : Fin g) : load (step best j) = min (load best) (load j) := by
    unfold step
    split_ifs with h
    · exact (min_eq_right h.le).symm
    · exact (min_eq_left (le_of_not_gt h)).symm
  have h (xs : List (Fin g)) (best : Fin g) :
      load (xs.foldl step best) ≤ load best ∧ ∀ j ∈ xs, load (xs.foldl step best) ≤ load j := by
    induction xs generalizing best with
    | nil => simp
    | cons j xs ih =>
      obtain ⟨hb, ha⟩ := ih (step best j)
      refine ⟨hb.trans (by rw [hStep]; exact min_le_left _ _), ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hb.trans (by rw [hStep]; exact min_le_right _ _)
      · exact ha t ht
  exact (h (List.finRange g) ⟨0, hg⟩).2 i (List.mem_finRange i)

private theorem schedule_total {g : ℕ} (hg : 0 < g) (ws : List ℕ) :
    ∑ i, (schedule hg ws).1 i = ws.sum := by
  induction ws with
  | nil => simp [schedule]
  | cons w ws ih =>
    let load := (schedule hg ws).1
    let j := leastLoaded hg load
    change (∑ i, if i = j then load i + w else load i) = w + ws.sum
    have he (i : Fin g) : (if i = j then load i + w else load i) = load i + if i = j then w else 0 := by
      split_ifs <;> simp
    simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact (congrArg (· + w) ih).trans (Nat.add_comm _ _)

private theorem schedule_load {g : ℕ} (hg : 0 < g) (ws : List ℕ) (maxLoad : ℕ)
    (hMax : ∀ w ∈ ws, w ≤ maxLoad) (i : Fin g) :
    g * (schedule hg ws).1 i ≤ ws.sum + g * maxLoad := by
  induction ws with
  | nil => simp [schedule]
  | cons w ws ih =>
    let load := (schedule hg ws).1
    let j := leastLoaded hg load
    change g * (if i = j then load i + w else load i) ≤ w + ws.sum + g * maxLoad
    split_ifs with he
    · have hMin : g * load j ≤ ws.sum := by
        rw [← schedule_total hg ws]
        calc
          _ = ∑ _ : Fin g, load j := by simp
          _ ≤ ∑ t : Fin g, load t := Finset.sum_le_sum (fun t _ => leastLoaded_le hg load t)
      have hW := Nat.mul_le_mul_left g (hMax w (by simp))
      rw [he, Nat.mul_add]
      omega
    · have hPrev := ih (fun w hw => hMax w (List.mem_cons_of_mem _ hw))
      change g * load i ≤ ws.sum + g * maxLoad at hPrev
      omega

def groupAssignment {g c : ℕ} (hg : 0 < g) (load : Fin c → ℕ) : Vector (Fin g) c :=
  let ws := List.ofFn load
  let is := (schedule hg ws).2
  ⟨is.toArray, by simp [is, schedule_length, ws]⟩

private def loadedStep {g : ℕ} (load : Fin g → ℕ × ℕ)
    (best : Fin g × ℕ) (i : Fin g) : Fin g × ℕ :=
  let left := load i
  let right := load best.1
  (if left.1 < right.1 then i else best.1, best.2 + left.2 + right.2 + 3)

private theorem loadedFold_value {g : ℕ} (load : Fin g → ℕ × ℕ)
    (groups : List (Fin g)) (best : Fin g × ℕ) :
    (groups.foldl (loadedStep load) best).1 =
      groups.foldl (fun b i => if (load i).1 < (load b).1 then i else b) best.1 := by
  induction groups generalizing best with
  | nil => rfl
  | cons i is ih => simp only [List.foldl_cons, ih, loadedStep]

private theorem loadedFold_work {g : ℕ} (load : Fin g → ℕ × ℕ)
    (groups : List (Fin g)) (best : Fin g × ℕ) (B : ℕ) (h : ∀ i, (load i).2 ≤ B) :
    (groups.foldl (loadedStep load) best).2 ≤ best.2 + groups.length * (2 * B + 3) := by
  induction groups generalizing best with
  | nil => simp
  | cons i is ih =>
    have hStep : (loadedStep load best i).2 ≤ best.2 + (2 * B + 3) := by
      have hLeft := h i
      have hRight := h best.1
      change best.2 + (load i).2 + (load best.1).2 + 3 ≤ _
      omega
    rw [List.foldl_cons, List.length_cons, Nat.succ_mul]
    exact (ih (loadedStep load best i)).trans (by omega)

private structure Scheduled (g : ℕ) where
  load : Fin g → ℕ × ℕ
  assignment : List (Fin g)
  scans : ℕ

/-- The scheduler reads the saved load updates, compares two loads for each
    candidate, and stores the winning group and its new load. -/
private def scheduleScanned {g : ℕ} (hg : 0 < g) : List ℕ → Scheduled g
  | [] => ⟨fun _ => (0, 1), [], 1⟩
  | w :: ws =>
    let tail := scheduleScanned hg ws
    let found := (List.finRange g).foldl (loadedStep tail.load) (⟨0, hg⟩, 1)
    let next i :=
      let out := tail.load i
      if i = found.1 then (out.1 + w, out.2 + 2) else (out.1, out.2 + 1)
    ⟨next, found.1 :: tail.assignment, tail.scans + found.2 + 3⟩

private theorem scheduleScanned_value {g : ℕ} (hg : 0 < g) (ws : List ℕ) :
    (fun i => ((scheduleScanned hg ws).load i).1) = (schedule hg ws).1 ∧
      (scheduleScanned hg ws).assignment = (schedule hg ws).2 := by
  induction ws with
  | nil => exact ⟨rfl, rfl⟩
  | cons w ws ih =>
    let tail := scheduleScanned hg ws
    let best := (List.finRange g).foldl (loadedStep tail.load) (⟨0, hg⟩, 1)
    have hBest : best.1 = leastLoaded hg (schedule hg ws).1 := by
      unfold best leastLoaded
      rw [loadedFold_value]
      have hLoad (i : Fin g) : (tail.load i).1 = (schedule hg ws).1 i := congrFun ih.1 i
      simp only [hLoad]
    constructor
    · funext i
      have hLoad : (tail.load i).1 = (schedule hg ws).1 i := congrFun ih.1 i
      change (if i = best.1 then ((tail.load i).1 + w, _) else ((tail.load i).1, _)).1 =
        if i = leastLoaded hg (schedule hg ws).1 then (schedule hg ws).1 i + w else (schedule hg ws).1 i
      rw [hBest, hLoad]
      split <;> rfl
    · change best.1 :: tail.assignment = _
      rw [hBest, show tail.assignment = _ from ih.2]
      rfl

private theorem scheduleScanned_work {g : ℕ} (hg : 0 < g) (ws : List ℕ) :
    (∀ i, ((scheduleScanned hg ws).load i).2 ≤ 2 * ws.length + 1) ∧
      (scheduleScanned hg ws).scans ≤ (ws.length + 1) * (g + 1) * (4 * ws.length + 12) := by
  induction ws with
  | nil => simp [scheduleScanned]; omega
  | cons w ws ih =>
    let tail := scheduleScanned hg ws
    let best := (List.finRange g).foldl (loadedStep tail.load) (⟨0, hg⟩, 1)
    constructor
    · intro i
      have h : (tail.load i).2 ≤ 2 * ws.length + 1 := ih.1 i
      change (if i = best.1 then ((tail.load i).1 + w, (tail.load i).2 + 2)
        else ((tail.load i).1, (tail.load i).2 + 1)).2 ≤ _
      split <;> simp only [List.length_cons] <;> omega
    · have hBest : best.2 ≤ 1 + g * (2 * (2 * ws.length + 1) + 3) := by
        simpa only [best, List.length_finRange] using
          loadedFold_work tail.load (List.finRange g) (⟨0, hg⟩, 1) _ ih.1
      have hAdd : best.2 + 3 ≤ (g + 1) * (4 * ws.length + 12) := by nlinarith
      change tail.scans + best.2 + 3 ≤ _
      simp only [List.length_cons]
      calc
        _ ≤ (ws.length + 1) * (g + 1) * (4 * ws.length + 12) + (g + 1) * (4 * ws.length + 12) := by
          rw [Nat.add_assoc]
          exact Nat.add_le_add ih.2 hAdd
        _ = (ws.length + 1 + 1) * (g + 1) * (4 * ws.length + 12) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

def groupAssignmentScans {g c : ℕ} (hg : 0 < g) (load : Fin c → ℕ) : List (Fin g) × ℕ :=
  let out := scheduleScanned hg (List.ofFn load)
  (out.assignment, out.scans)

theorem groupAssignmentScans_result {g c : ℕ} (hg : 0 < g) (load : Fin c → ℕ) :
    (groupAssignmentScans hg load).1 = (groupAssignment hg load).toList := by
  simpa [groupAssignmentScans, groupAssignment, Vector.toList] using
    (scheduleScanned_value hg (List.ofFn load)).2

theorem groupAssignmentScans_work {g c : ℕ} (hg : 0 < g) (load : Fin c → ℕ) :
    (groupAssignmentScans hg load).2 ≤ (c + 1) * (g + 1) * (4 * c + 12) := by
  simpa only [groupAssignmentScans, List.length_ofFn] using (scheduleScanned_work hg (List.ofFn load)).2

private theorem schedule_load_eq {g c : ℕ} (hg : 0 < g) (load : Fin c → ℕ) (i : Fin g) :
    (schedule hg (List.ofFn load)).1 i =
      ∑ t, if (groupAssignment hg load).get t = i then load t else 0 := by
  induction c with
  | zero => simp [schedule]
  | succ c ih =>
    let tail := fun t : Fin c => load t.succ
    let prev := schedule hg (List.ofFn tail)
    let j := leastLoaded hg prev.1
    have hHead : (groupAssignment hg load).get 0 = j := by
      simp [groupAssignment, Vector.get, List.ofFn_succ, schedule, j, prev, tail]
      rfl
    have hTail (t : Fin c) : (groupAssignment hg load).get t.succ = (groupAssignment hg tail).get t := by
      simp [groupAssignment, Vector.get, List.ofFn_succ, schedule, tail]
      rfl
    rw [Fin.sum_univ_succ, hHead]
    simp only [hTail]
    rw [← ih tail]
    change (schedule hg (List.ofFn load)).1 i = (if j = i then load 0 else 0) + prev.1 i
    rw [List.ofFn_succ]
    change (if i = j then prev.1 i + load 0 else prev.1 i) = _
    by_cases h : i = j
    · simp [h, Nat.add_comm]
    · simp [h, Ne.symm h]

namespace EncodedFactors

variable {n k c x a g : ℕ}

def childLoads (F : EncodedFactors n k c x a) (i : Fin c) : ℕ := (F.children.get i).ports.length

private theorem scope_le_load (F : EncodedFactors n k c x a) (hg : 0 < g) (i : Fin g) :
    ((F.plan (groupAssignment hg F.childLoads)).scope.get i).length ≤
      (schedule hg (List.ofFn F.childLoads)).1 i := by
  let assignment := groupAssignment hg F.childLoads
  let members := Finset.univ.filter fun t => assignment.get t = i
  let ports := fun t : Fin c => (F.children.get t).ports.toFinset
  have hScope : ((F.plan assignment).scope.get i).toFinset = members.biUnion ports := by
    ext v
    simp [F.mem_plan_scope, members, ports]
  rw [← List.toFinset_card_of_nodup (F.plan_scope_nodup assignment i), hScope, schedule_load_eq,
    ← Finset.sum_filter]
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ => List.toFinset_card_le _)

theorem grouped_scope_mass (F : EncodedFactors n k c x a) (hg : 0 < g) (maxLoad : ℕ)
    (hMax : ∀ t, F.childLoads t ≤ maxLoad) (i : Fin g) :
    g * ((F.plan (groupAssignment hg F.childLoads)).scope.get i).length ≤
      (List.ofFn F.childLoads).sum + g * maxLoad := by
  apply (Nat.mul_le_mul_left g (scope_le_load F hg i)).trans
  exact schedule_load hg _ maxLoad (fun w hw => by
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hw
    exact hMax t) i

theorem grouped_scope_total (F : EncodedFactors n k c x a) (hg : 0 < g) :
    ∑ i, ((F.plan (groupAssignment hg F.childLoads)).scope.get i).length ≤ (List.ofFn F.childLoads).sum :=
  (Finset.sum_le_sum fun i _ => scope_le_load F hg i).trans (schedule_total hg _).le

end EncodedFactors

namespace PreparedQueries

variable {n k c x a g : ℕ}

def budget (Q : PreparedQueries n k c x a g) : ℕ :=
  1 + Finset.univ.sup (fun i => (Q.plan.countingJoin Q.width Q.factors).length i)

theorem network_valid (Q : PreparedQueries n k c x a g) (assignment : Vector (Fin g) c)
    (hPlan : Q.plan = Q.factors.plan assignment)
    (hPorts : ∀ v : Fin x, ∃ l r : Fin c,
      ∀ t : Fin c, v ∈ (Q.factors.children.get t).ports ↔ t = l ∨ t = r) :
    (Q.plan.countingJoin Q.width Q.factors).network.Valid Q.budget 1 := by
  unfold budget
  rw [hPlan]
  apply EncodedGroupPlan.valid_of_endpoint_ports _ _ _ _ (by omega) _ hPorts
  intro i
  exact (Finset.le_sup (f := fun i => ((Q.factors.plan assignment).countingJoin Q.width Q.factors).length i)
    (Finset.mem_univ i)).trans (by omega)

theorem grouped_budget_mass (F : EncodedFactors n k c x a) (hg : 0 < g) (b maxLoad : ℕ)
    (hMax : ∀ t, F.childLoads t ≤ maxLoad) :
    g * (ofFactors F (groupAssignment hg F.childLoads) b).budget ≤
      g + b * ((List.ofFn F.childLoads).sum + g * maxLoad) := by
  let Q := ofFactors F (groupAssignment hg F.childLoads) b
  let bound := b * ((List.ofFn F.childLoads).sum + g * maxLoad)
  have hSup : Finset.univ.sup (fun i => (Q.plan.countingJoin b F).length i) ≤ bound / g := by
    apply Finset.sup_le
    intro i _
    apply (Nat.le_div_iff_mul_le hg).mpr
    have h := Nat.mul_le_mul_left b (F.grouped_scope_mass hg maxLoad hMax i)
    change (Q.plan.scope.get i).length * b * g ≤ bound
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, bound, Q, ofFactors] using h
  change g * Q.budget ≤ g + bound
  unfold budget
  rw [Nat.mul_add, Nat.mul_one]
  apply Nat.add_le_add_left _ g
  exact (Nat.mul_le_mul_left g hSup).trans (by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _)

theorem grouped_totalCapacity (F : EncodedFactors n k c x a) (hg : 0 < g) (b : ℕ)
    (hPorts : ∀ v : Fin x, ∃ l r : Fin c,
      ∀ t : Fin c, v ∈ (F.children.get t).ports ↔ t = l ∨ t = r) :
    ((F.plan (groupAssignment hg F.childLoads)).countingJoin b F).network.totalCapacity ≤
      (List.ofFn F.childLoads).sum * b := by
  let f := groupAssignment hg F.childLoads
  have h := F.grouped_scope_total hg
  refine (Finset.sum_le_sum (fun i _ => EncodedGroupPlan.sum_capacity_le_length F f b hPorts i)).trans ?_
  change (∑ i, ((F.plan f).scope.get i).length * b) ≤ _
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right b h

variable (M : CountingMachine) (j : ℕ)

def run (Q : PreparedQueries n k c x a (M.groups j)) (b : ℕ) : CountingMachineResult :=
  let N := (Q.plan.countingJoin Q.width Q.factors).network
  M.run (.ofNetwork j Q.budget 1 N) (Q.wire b)

theorem run_exact (hM : M.Exact) (Q : PreparedQueries n k c x a (M.groups j))
    (assignment : Vector (Fin (M.groups j)) c) (hPlan : Q.plan = Q.factors.plan assignment)
    (hFit : a ≤ 2 ^ Q.width) (b : ℕ)
    (hPorts : ∀ v : Fin x, ∃ l r : Fin c,
      ∀ t : Fin c, v ∈ (Q.factors.children.get t).ports ↔ t = l ∨ t = r) :
    (Q.run M j b).value.toNat = Q.factors.endpointQuery.exactValue := by
  unfold run
  rw [hM j Q.budget 1 _ (Q.wire b) (Q.network_valid assignment hPlan hPorts) (Q.wire_value b)]
  rw [hPlan, EncodedGroupPlan.value_eq_exactValue Q.factors assignment hFit, Int.toNat_natCast]
  intro v
  obtain ⟨l, r, h⟩ := hPorts v
  exact ⟨l, (h l).mpr (.inl rfl)⟩

end PreparedQueries

namespace EncodedFactors

variable {n k c x a : ℕ}

def queryEnvelope (F : EncodedFactors n k c x a) (groups width : ℕ) : ℕ :=
  n + k + c + x + a + groups + width + F.conditions.length +
    Finset.univ.sup (fun i => (F.children.get i).ports.length) +
    Finset.univ.sup (fun i => (F.children.get i).templates.length) + 1

theorem queryEnvelope_fits (F : EncodedFactors n k c x a) {g : ℕ}
    (assignment : Vector (Fin g) c) (width : ℕ) :
    (F.plan assignment).Fits F (F.queryEnvelope g width) := by
  apply PreparedQueries.plan_fits
  · unfold queryEnvelope; omega
  · unfold queryEnvelope; omega
  · unfold queryEnvelope; omega
  · unfold queryEnvelope; omega
  · unfold queryEnvelope; omega
  · unfold queryEnvelope; omega
  · unfold queryEnvelope; omega
  · intro i
    have hp := Finset.le_sup (f := fun i => (F.children.get i).ports.length) (Finset.mem_univ i)
    unfold queryEnvelope
    omega
  · intro i
    have ht := Finset.le_sup (f := fun i => (F.children.get i).templates.length) (Finset.mem_univ i)
    unfold queryEnvelope
    omega

def groupedCount (M : CountingMachine) (j width : ℕ) (assignment : Vector (Fin (M.groups j)) c)
    (F : EncodedFactors n k c x a) : ℕ :=
  let Q := PreparedQueries.ofFactors F assignment width
  (Q.run M j (F.queryEnvelope (M.groups j) width)).value.toNat

theorem groupedCount_exact (M : CountingMachine) (hM : M.Exact) (j width : ℕ)
    (assignment : Vector (Fin (M.groups j)) c) (F : EncodedFactors n k c x a)
    (hFit : a ≤ 2 ^ width) (hPorts : ∀ v : Fin x, ∃ l r : Fin c,
      ∀ t : Fin c, v ∈ (F.children.get t).ports ↔ t = l ∨ t = r) :
    F.groupedCount M j width assignment = F.endpointQuery.exactValue :=
  PreparedQueries.run_exact M j hM _ assignment rfl hFit _ hPorts

end EncodedFactors

namespace EncodedTable

variable {V : Type*} [Fintype V] [DecidableEq V] {n k c x a : ℕ} {G : Instance V k}

def patternCounter (M : CountingMachine) (level : Option ℕ) (b : ℕ)
    (E : EncodedFactors n k c x a) : EncodedFactors n k c x a → ℕ :=
  match level with
  | none => fun F => F.endpointQuery.directCount
  | some j =>
    let assignment := groupAssignment (M.groups_pos j) fun i => (E.children.get i).ports.length
    EncodedFactors.groupedCount M j b assignment

theorem patternCounter_exact (M : CountingMachine) (hM : M.Exact) (level : Option ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (trie : EncodedRowTrie)
    (p : CrossingPattern V k) (ds : List (Demand V k)) {cs : List (Finset V)}
    {width limit : ℕ} (hn : cs.Nodup) (hm : p ∈ CrossingPattern.enumerate ds cs limit)
    (hc : p.check ds cs width = true) :
    let E := encode input index trie p ds cs
    ∀ F, F.endpointQuery.ports = E.endpointQuery.ports →
      patternCounter M level (arcIdentifierBits input) E F = F.endpointQuery.exactValue := by
  let E := encode input index trie p ds cs
  change ∀ F, F.endpointQuery.ports = E.endpointQuery.ports →
    patternCounter M level (arcIdentifierBits input) E F = F.endpointQuery.exactValue
  intro F hF
  cases level with
  | none => exact F.endpointQuery.directCount_exact
  | some j =>
    apply EncodedFactors.groupedCount_exact M hM
    · exact (Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)
    · intro v
      obtain ⟨l, r, _, h⟩ := encode_port_endpoints input index trie ∅ p ds hn hm hc v
      refine ⟨l, r, fun t => ?_⟩
      change v ∈ F.endpointQuery.ports t ↔ _
      rw [hF]
      exact h t

def joinLevel (level : Option ℕ) (arity : ℕ) : Option ℕ :=
  if arity ≤ 2 then none else level

def joinLimit (arity width sparseLimit : ℕ) : ℕ :=
  if arity ≤ 2 then 2 * width else sparseLimit

def patternTest (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (trie : EncodedRowTrie) (ds : List (Demand V k)) (cs : List (Finset V)) (width : ℕ)
    (p : CrossingPattern V k) : Bool :=
  p.check ds cs width &&
    let E := encode input index trie p ds cs
    decide (0 < patternCounter M level (arcIdentifierBits input) E E)

theorem patternTest_eq (M : CountingMachine) (hM : M.Exact) (level : Option ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (trie : EncodedRowTrie)
    (rows : EndpointRows V k) (hRows : Represents index trie rows)
    (ds : List (Demand V k)) {cs : List (Finset V)} (hn : cs.Nodup) {width limit : ℕ}
    {p : CrossingPattern V k} (hm : p ∈ CrossingPattern.enumerate ds cs limit) :
    patternTest M level input index trie ds cs width p =
      (p.check ds cs width && decide (0 < (p.query input rows ds cs).exactValue)) := by
  unfold patternTest
  cases hc : p.check ds cs width with
  | false => rfl
  | true =>
    dsimp only
    rw [patternCounter_exact M hM level input index trie p ds hn hm hc _ rfl,
      encode_endpointQuery input index trie rows hRows]

def tryJoin (M : CountingMachine) (level : Option ℕ) (input : TableInput G) (index : V ≃ Fin n)
    (trie : EncodedRowTrie) (ds : List (Demand V k)) (children : Finset (Finset V))
    (width sparseLimit : ℕ) : Bool :=
  let cs := listedChildren input children
  (CrossingPattern.enumerate ds cs (joinLimit children.card width sparseLimit)).any
    (patternTest M (joinLevel level children.card) input index trie ds cs width)

theorem tryJoin_eq (M : CountingMachine) (hM : M.Exact) (level : Option ℕ)
    (input : TableInput G) (index : V ≃ Fin n) (trie : EncodedRowTrie)
    (rows : EndpointRows V k) (hRows : Represents index trie rows)
    (ds : List (Demand V k)) (children : Finset (Finset V)) (width sparseLimit : ℕ) :
    tryJoin M level input index trie ds children width sparseLimit =
      tryEndpointJoin EndpointCounter.direct input rows ds children width sparseLimit := by
  let cs := listedChildren input children
  let limit := joinLimit children.card width sparseLimit
  rw [Bool.eq_iff_iff, tryJoin, tryEndpointJoin]
  simp only [List.any_eq_true]
  apply exists_congr fun p => and_congr_right fun hm => ?_
  rw [patternTest_eq M hM _ input index trie rows hRows ds (listedChildren_nodup input children) hm]
  unfold EndpointCounter.direct
  split <;> rfl

end EncodedTable
end DSPP.Sparse
