import DSPP.Sparse.TableJoin
import DSPP.Sparse.TableAssignment

namespace DSPP.Sparse

open Instance Logarithmic CrossingPattern

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {G : Instance V k}

private def chosenCounter (counter : EndpointCounter) (binary : Prop) [Decidable binary] :
    EndpointCounter := fun Q => if binary then EndpointCounter.direct Q else counter Q

private theorem chosenCounter_exact (counter : EndpointCounter) (hc : counter.Exact)
    (binary : Prop) [Decidable binary] : EndpointCounter.Exact (chosenCounter counter binary) := by
  intro _ _ _ Q
  by_cases h : binary
  · simpa [chosenCounter, h] using EndpointCounter.direct_exact Q
  · simpa [chosenCounter, h] using hc Q

private def tracePattern (counter : EndpointCounter) (input : TableInput G) (rows : EndpointRows V k)
    (ds : List (Demand V k)) (children : Finset (Finset V)) (width sparseLimit : ℕ) :
    Option (CrossingPattern V k) :=
  let cs := listedChildren input children
  let binary := children.card ≤ 2
  let limit := if binary then 2 * width else sparseLimit
  (CrossingPattern.enumerate ds cs limit).find? fun p => p.check ds cs width &&
    decide (0 < chosenCounter counter binary (p.query input rows ds cs))

/-- Replay one positive pattern and recover its actual arc identifiers by conditioning
the same counting query. This does not materialize a product of the child tables. -/
def traceEndpointJoin (counter : EndpointCounter) (input : TableInput G) (rows : EndpointRows V k)
    (ds : List (Demand V k)) (children : Finset (Finset V)) (width sparseLimit : ℕ) :
    Option (List (ArcDemand V k)) :=
  match tracePattern counter input rows ds children width sparseLimit with
  | none => none
  | some p =>
    let Q := p.query input rows ds (listedChildren input children)
    (Q.recoverAssignment (chosenCounter counter (children.card ≤ 2))).map (p.codeOf input)

private theorem tracePattern_spec (counter : EndpointCounter) (input : TableInput G)
    (rows : EndpointRows V k) (ds : List (Demand V k)) (children : Finset (Finset V))
    (width sparseLimit : ℕ) {p : CrossingPattern V k}
    (h : tracePattern counter input rows ds children width sparseLimit = some p) :
    let cs := listedChildren input children
    p ∈ CrossingPattern.enumerate ds cs (if children.card ≤ 2 then 2 * width else sparseLimit) ∧
      p.check ds cs width = true ∧
      0 < chosenCounter counter (children.card ≤ 2) (p.query input rows ds cs) := by
  unfold tracePattern at h
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have hTest := List.find?_some h
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using hTest

private theorem every_port (input : TableInput G) (rows : EndpointRows V k) (ds : List (Demand V k))
    {cs : List (Finset V)} {p : CrossingPattern V k} {lim : ℕ}
    (h : p ∈ CrossingPattern.enumerate ds cs lim) :
    ∀ j, ∃ a : Fin cs.length, j ∈ (p.query input rows ds cs).ports a := by
  intro j
  obtain ⟨a, ha⟩ := List.mem_iff_get.mp ((mem_enumerate.mp h).2 _ (List.getElem_mem j.isLt)).2.1
  exact ⟨a, (mem_ports p _ j).mpr (.inl ha.symm)⟩

theorem traceEndpointJoin_complete (counter : EndpointCounter) (hc : counter.Exact)
    (input : TableInput G) (rows : EndpointRows V k) (ds : List (Demand V k))
    (children : Finset (Finset V)) (width sparseLimit : ℕ)
    (h : tryEndpointJoin counter input rows ds children width sparseLimit = true) :
    (traceEndpointJoin counter input rows ds children width sparseLimit).isSome = true := by
  let cs := listedChildren input children
  let pool := CrossingPattern.enumerate ds cs (if children.card ≤ 2 then 2 * width else sparseLimit)
  let C : EndpointCounter := chosenCounter counter (children.card ≤ 2)
  let test := fun p : CrossingPattern V k => p.check ds cs width && decide (0 < C (p.query input rows ds cs))
  have ha : pool.any test = true := by
    simpa only [pool, test, cs, C, chosenCounter, tryEndpointJoin] using h
  have hSelected : ∃ p, tracePattern counter input rows ds children width sparseLimit = some p := by
    change ∃ p, pool.find? test = some p
    cases hFind : pool.find? test with
    | none =>
      obtain ⟨p, hp, hTest⟩ := List.any_eq_true.mp ha
      exact ((List.find?_eq_none.mp hFind) p hp hTest).elim
    | some p => exact ⟨p, rfl⟩
  obtain ⟨p, hp⟩ := hSelected
  obtain ⟨hMem, _, hPos⟩ := tracePattern_spec counter input rows ds children width sparseLimit hp
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp <|
    EndpointQuery.recoverAssignment_complete C (chosenCounter_exact counter hc (children.card ≤ 2))
      (every_port input rows ds hMem) hPos
  simp only [traceEndpointJoin, hp]
  change (((p.query input rows ds cs).recoverAssignment C).map (p.codeOf input)).isSome = true
  rw [hz]
  rfl

theorem traceEndpointJoin_sound (counter : EndpointCounter) (hc : counter.Exact)
    (input : TableInput G) (rows : EndpointRows V k) (ds : List (Demand V k))
    {U : Finset V} {children : Finset (Finset V)} (hp : Partition U children) (width sparseLimit : ℕ)
    {code : List (ArcDemand V k)}
    (h : traceEndpointJoin counter input rows ds children width sparseLimit = some code) :
    (∀ e ∈ code, G.inD e.2.1 e.1.1 e.1.2) ∧
      (∀ d ∈ allChains code ds, ∃ A ∈ children, d.2.1 ∈ A) ∧
      ∀ A ∈ children, let D := childPieces A (allChains code ds)
        validEndpoints A D = true ∧ (A, D.toFinset) ∈ rows := by
  let cs := listedChildren input children
  let C : EndpointCounter := chosenCounter counter (children.card ≤ 2)
  obtain ⟨p, hPat⟩ : ∃ p, tracePattern counter input rows ds children width sparseLimit = some p := by
    cases hPat : tracePattern counter input rows ds children width sparseLimit with
    | none => simp [traceEndpointJoin, hPat] at h
    | some p => exact ⟨p, rfl⟩
  have hChoice : ((p.query input rows ds cs).recoverAssignment C).map (p.codeOf input) = some code := by
    simpa only [traceEndpointJoin, hPat] using h
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hChoice
  obtain ⟨hMem, hpCheck, _⟩ := tracePattern_spec counter input rows ds children width sparseLimit hPat
  have hFit := ((check_spec p ds cs width).mp hpCheck).2.1
  have hTags := (mem_enumerate.mp hMem).2
  have hPorts (j : Fin p.length) : p[j].2.1 ∈ cs := (hTags _ (List.getElem_mem j.isLt)).2.1
  have hCs := listedChildren_keys input hp
  have hAccept := EndpointQuery.recoverAssignment_sound C (chosenCounter_exact counter hc (children.card ≤ 2))
    (every_port input rows ds hMem) hz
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

end DSPP.Sparse
