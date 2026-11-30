import DSPP.Sparse.EncodedRecovery
import DSPP.Sparse.EncodedWireWork

namespace DSPP.Sparse

variable {n k c x a g : ℕ}

/-- Conditioning a prepared query shares the graph, row trie and slot layout. -/
structure PreparedQueries (n k c x a g : ℕ) where
  factors : EncodedFactors n k c x a
  plan : EncodedGroupPlan c x g
  width : ℕ

namespace PreparedQueries

def ofFactors (E : EncodedFactors n k c x a) (assignment : Vector (Fin g) c)
    (width : ℕ) : PreparedQueries n k c x a g :=
  ⟨E, E.plan assignment, width⟩

def fix (Q : PreparedQueries n k c x a g) (j : Fin x) (v : Fin a) : PreparedQueries n k c x a g :=
  { Q with factors := Q.factors.fix j v }

@[simp] theorem fix_ofFactors (E : EncodedFactors n k c x a) (assignment : Vector (Fin g) c)
    (width : ℕ) (j : Fin x) (v : Fin a) :
    (ofFactors E assignment width).fix j v = ofFactors (E.fix j v) assignment width := rfl

def wire (Q : PreparedQueries n k c x a g) (b : ℕ) : CountingQuery.Wire → Option ℤ × ℕ :=
  Q.plan.wireQueryAnswer Q.factors Q.width b

theorem wire_value (Q : PreparedQueries n k c x a g) (b : ℕ) (w : CountingQuery.Wire) :
    (Q.wire b w).1 = (Q.plan.countingJoin Q.width Q.factors).network.wireAnswer w :=
  Q.plan.wireQueryAnswer_value Q.factors Q.width b w

theorem wire_work (Q : PreparedQueries n k c x a g) {b : ℕ} (h : Q.plan.Fits Q.factors b)
    (q : CountingQuery.Wire) : (Q.wire b q).2 ≤ EncodedGroupPlan.headerWork g q +
      EncodedGroupPlan.queryUnitBound b Q.width (EncodedGroupPlan.wirePayload q) *
        EncodedGroupPlan.recordBitWork b Q.width q :=
  EncodedGroupPlan.wireQueryAnswer_work h Q.width q

theorem plan_fits (E : EncodedFactors n k c x a) (assignment : Vector (Fin g) c) (b : ℕ)
    (hn : n ≤ b) (hk : k ≤ b) (hc : c ≤ b) (hx : x ≤ b) (ha : a ≤ b) (hg : g ≤ b)
    (hf : E.conditions.length ≤ b) (hp : ∀ i, (E.children.get i).ports.length ≤ b)
    (ht : ∀ i, (E.children.get i).templates.length ≤ b) : (E.plan assignment).Fits E b := by
  refine ⟨hn, hk, hc, hx, ha, hg, hf, hp, ht, ?_, ?_, ?_⟩
  · intro i
    simp only [EncodedFactors.plan, Vector.get_ofFn]
    exact (List.length_filter_le _ _).trans (by simpa using hc)
  · intro i
    simp only [EncodedFactors.plan, Vector.get_ofFn]
    exact (List.length_filter_le _ _).trans (by simpa using hx)
  · intro i j
    simp only [EncodedFactors.plan, Vector.get_ofFn]
    exact (List.length_filter_le _ _).trans (by simpa using hx)

/-- The plan scans the assignment once per group, child ports once per
candidate local slot, and both local scopes once per separator slot. -/
def planWork (children crossings groups maxPorts : ℕ) : ℕ :=
  1 + (groups + 1) * (children + 1) * 4 +
    (groups + 1) * (crossings + 1) * (children + 1) * (maxPorts + 4) +
    (groups + 1) ^ 2 * (crossings + 1) * (2 * crossings + 5)

end PreparedQueries

namespace EncodedTable

open Instance Logarithmic CrossingPattern

variable {V : Type*} [Fintype V] [DecidableEq V] {n k g : ℕ} {G : Instance V k}

/-- Charge the row's vertex membership tests, demand indexing, characteristic
word construction and trie insertion path. `vertexAccess` prices a vertex
conversion or equality supplied by the input representation. -/
def rowInsertionWork (vertices roles demands vertexAccess : ℕ) : ℕ :=
  (vertices + 1) * (vertices + 1) * (vertexAccess + 1) + demands * (2 * vertexAccess + 3) +
    EncodedFactors.keyWork vertices roles demands + (vertices + roles * vertices * vertices + 1)

/-- Charge the explicit allowed-arc matrix, vertex masks, ordered-pair indexing,
port extraction and template scans. `graphRead` prices calls to `input.edge`. -/
def graphPreparationWork (vertices children crossings alphabet demands vertexAccess graphRead : ℕ) : ℕ :=
  let pairScan := (vertices + 1) ^ 2 * (vertexAccess + 1)
  (alphabet + 1) * (pairScan + 4) +
    (crossings + 1) * (alphabet + 1) * (8 * pairScan + 4 * crossings + graphRead + 8) +
    (children + 1) * (pairScan + 2 * children + 4 + (crossings + 1) * (pairScan + crossings + 4) +
      (demands + 1) * (crossings + 1) *
        ((children + 1) * (pairScan + 1) + 2 * crossings + 4 * vertexAccess + 8))

/-- Build the positive trie, arrays and grouped plan before compiling the wire
callback. The second projection reports their preparation separately. -/
def prepare (input : TableInput G) (index : V ≃ Fin n)
    (rows : List (Finset V × List (Demand V k))) (p : CrossingPattern V k)
    (ds : List (Demand V k)) (cs : List (Finset V)) (assignment : Vector (Fin g) cs.length)
    (width vertexAccess graphRead : ℕ) :
    PreparedQueries n k cs.length p.length (arcAlphabet input).length g × ℕ :=
  let E := encode input index (rowTrie index rows) p ds cs
  let rowWork := (rows.map fun row => rowInsertionWork n k row.2.length vertexAccess).sum
  (PreparedQueries.ofFactors E assignment width,
    rowWork + graphPreparationWork n cs.length p.length (arcAlphabet input).length ds.length vertexAccess graphRead +
      PreparedQueries.planWork cs.length p.length g p.length)

theorem prepare_endpointQuery (input : TableInput G) (index : V ≃ Fin n)
    (rows : List (Finset V × List (Demand V k))) (p : CrossingPattern V k)
    (ds : List (Demand V k)) (cs : List (Finset V)) (assignment : Vector (Fin g) cs.length)
    (width vertexAccess graphRead : ℕ) :
    (prepare input index rows p ds cs assignment width vertexAccess graphRead).1.factors.endpointQuery =
      p.query input (rows.map fun (A, D) => (A, D.toFinset)).toFinset ds cs :=
  encode_endpointQuery input index _ _ (rowTrie_represents index rows) p ds cs

end EncodedTable
end DSPP.Sparse
