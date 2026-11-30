import DSPP.Sparse.EncodedAssignmentCount
import DSPP.Sparse.EncodedGroupCapacity
import DSPP.Sparse.EncodedTableFactors
import DSPP.Sparse.TableWork

namespace DSPP.Sparse.EncodedFactors

variable {n k c x a g width : ℕ}

/-- Conditioning keeps each succeeding count on an encoded query provider. -/
def selectValues (counter : EncodedFactors n k c x a → ℕ) (E : EncodedFactors n k c x a) :
    List (Fin x) → Option (List (Fin a))
  | [] => if 0 < counter E then some [] else none
  | j :: js => do
    let v ← (List.finRange a).find? fun v => decide (0 < counter (E.fix j v))
    let rest ← selectValues counter (E.fix j v) js
    return v :: rest

theorem selectValues_eq (counter : EncodedFactors n k c x a → ℕ) (E : EncodedFactors n k c x a)
    (hExact : ∀ F : EncodedFactors n k c x a, F.endpointQuery.ports = E.endpointQuery.ports →
      counter F = F.endpointQuery.exactValue) (js : List (Fin x)) :
    E.selectValues counter js = E.endpointQuery.selectValues EndpointCounter.direct js := by
  induction js generalizing E with
  | nil =>
    rw [selectValues, EndpointQuery.selectValues, hExact E rfl]
    rfl
  | cons j js ih =>
    have hFix (v : Fin a) : (E.fix j v).endpointQuery.ports = E.endpointQuery.ports := rfl
    have hTest (v : Fin a) := hExact (E.fix j v) (hFix v)
    have hNext (v : Fin a) := ih (E.fix j v) (fun F hF => hExact F (hF.trans (hFix v)))
    simp only [selectValues, EndpointQuery.selectValues, hTest, hNext, endpointQuery_fix]
    rfl

def recoverAssignment (counter : EncodedFactors n k c x a → ℕ) (E : EncodedFactors n k c x a) :
    Option (EndpointQuery.Assignment x a) := do
  let ys ← E.selectValues counter (List.finRange x)
  if h : ys.length = x then
    return fun j => ys[(Fin.cast h.symm j).val]
  else none

theorem recoverAssignment_eq (counter : EncodedFactors n k c x a → ℕ) (E : EncodedFactors n k c x a)
    (hExact : ∀ F : EncodedFactors n k c x a, F.endpointQuery.ports = E.endpointQuery.ports →
      counter F = F.endpointQuery.exactValue) :
    E.recoverAssignment counter = E.endpointQuery.recoverAssignment EndpointCounter.direct := by
  simp only [recoverAssignment, EndpointQuery.recoverAssignment, selectValues_eq counter E hExact]

theorem conditioned_count_exact (E : EncodedFactors n k c x a) (assignment : Vector (Fin g) c)
    (counter : (CountingQuery.Wire → Option ℤ) → ℕ) (hFit : a ≤ 2 ^ width)
    (hPorts : ∀ j : Fin x, ∃ t : Fin c, j ∈ E.endpointQuery.ports t)
    (hCount : ∀ F : EncodedFactors n k c x a,
      let N := ((F.plan assignment).countingJoin width F).network
      counter N.wireAnswer = N.value.toNat)
    (F : EncodedFactors n k c x a) (hF : F.endpointQuery.ports = E.endpointQuery.ports) :
    counter ((F.plan assignment).countingJoin width F).network.wireAnswer = F.endpointQuery.exactValue := by
  have hPortsF : ∀ j : Fin x, ∃ t : Fin c, j ∈ F.endpointQuery.ports t := by
    rw [hF]
    exact hPorts
  rw [hCount F, EncodedGroupPlan.value_eq_exactValue F assignment hFit hPortsF, Int.toNat_natCast]

end DSPP.Sparse.EncodedFactors

namespace DSPP.Sparse.EncodedTable

open Instance Logarithmic CrossingPattern

variable {V : Type*} [Fintype V] [DecidableEq V] {n k g : ℕ} {G : Instance V k}

theorem encode_port_endpoints (input : TableInput G) (index : V ≃ Fin n) (trie : EncodedRowTrie)
    (rows : EndpointRows V k) (p : CrossingPattern V k) (ds : List (Demand V k))
    {cs : List (Finset V)} {width limit : ℕ} (hn : cs.Nodup)
    (hm : p ∈ CrossingPattern.enumerate ds cs limit) (hc : p.check ds cs width = true) (j : Fin p.length) :
    ∃ l r : Fin cs.length, l ≠ r ∧ ∀ t : Fin cs.length,
      j ∈ ((encode input index trie p ds cs).children.get t).ports ↔ t = l ∨ t = r := by
  simpa only [encode, Vector.get_ofFn, CrossingPattern.query] using
    query_port_endpoints input rows p ds hn hm hc j

/-- Decode a conditioned network choice as the crossing code consumed by the ordinary
table witness replay. The accepted child keys carry the same stored witnesses. -/
theorem recover_code_sound (input : TableInput G) (index : V ≃ Fin n) (trie : EncodedRowTrie)
    (rows : EndpointRows V k) (hRows : Represents index trie rows) (p : CrossingPattern V k)
    (ds : List (Demand V k)) {cs : List (Finset V)}
    {U : Finset V} {children : Finset (Finset V)} (hp : Partition U children) (hCs : cs.toFinset = children)
    {width limit : ℕ} (hm : p ∈ CrossingPattern.enumerate ds cs limit) (hc : p.check ds cs width = true)
    (counter : EncodedFactors n k cs.length p.length (arcAlphabet input).length → ℕ)
    (hExact : ∀ F : EncodedFactors n k cs.length p.length (arcAlphabet input).length,
      F.endpointQuery.ports = (encode input index trie p ds cs).endpointQuery.ports →
      counter F = F.endpointQuery.exactValue)
    {code : List (ArcDemand V k)}
    (hCode : ((encode input index trie p ds cs).recoverAssignment counter).map (p.codeOf input) = some code) :
    (∀ e ∈ code, G.inD e.2.1 e.1.1 e.1.2) ∧
      (∀ d ∈ allChains code ds, ∃ A ∈ children, d.2.1 ∈ A) ∧
      ∀ A ∈ children, let D := childPieces A (allChains code ds)
        validEndpoints A D = true ∧ (A, D.toFinset) ∈ rows := by
  let E := encode input index trie p ds cs
  have hFit := ((check_spec p ds cs width).mp hc).2.1
  have hTags := (mem_enumerate.mp hm).2
  have hPorts (j : Fin p.length) : p[j].2.1 ∈ cs := (hTags _ (List.getElem_mem j.isLt)).2.1
  have hOccurrence (j : Fin p.length) : ∃ t : Fin cs.length, j ∈ E.endpointQuery.ports t := by
    obtain ⟨t, ht⟩ := List.mem_iff_get.mp (hPorts j)
    refine ⟨t, ?_⟩
    simpa [E, EncodedFactors.endpointQuery, encode] using (mem_ports p _ j).mpr (.inl ht.symm)
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hCode
  rw [EncodedFactors.recoverAssignment_eq _ _ hExact] at hz
  have hAccept := EndpointQuery.recoverAssignment_sound EndpointCounter.direct EndpointCounter.direct_exact hOccurrence hz
  change E.endpointQuery.accepts z = true at hAccept
  rw [encode_endpointQuery input index trie rows hRows] at hAccept
  obtain ⟨hLegal, hKeys⟩ := (accepts_iff input rows p ds hp hCs z hPorts hFit).mp hAccept
  refine ⟨?_, ?_, hKeys⟩
  · intro e he
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
    exact ((legalArc_spec input p j (z j)).mp (hLegal j)).2.2
  · intro d hd
    rw [← templates_map] at hd
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hd
    obtain ⟨A, hA, ht', _⟩ := hFit t ht
    exact ⟨A, hCs ▸ List.mem_toFinset.mpr hA, endChild_sound input p hLegal ht'⟩

end DSPP.Sparse.EncodedTable
