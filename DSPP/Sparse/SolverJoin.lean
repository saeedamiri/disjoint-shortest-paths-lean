import DSPP.Sparse.SolverBackend

namespace DSPP.Sparse

open Instance Logarithmic CrossingPattern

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

def groupAssignment {g c : ℕ} (hg : 0 < g) (load : Fin c → ℕ) : Vector (Fin g) c :=
  let ws := List.ofFn load
  let is := (schedule hg ws).2
  ⟨is.toArray, by simp [is, schedule_length, ws]⟩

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
    c * (x + 1) + ((F.children.toList.map fun child => child.templates.length).sum + 1)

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
  | none => fun F => F.endpointQuery.exactValue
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
  intro F hF
  cases level with
  | none => rfl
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
