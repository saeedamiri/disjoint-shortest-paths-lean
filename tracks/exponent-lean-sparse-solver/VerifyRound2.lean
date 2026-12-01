import DSPP.Sparse.SolverOuterCertificate

namespace DSPP.Sparse.Verification

open Groundwork Groundwork.TM Logarithmic Preprocess DirectedInput IndexedBinaryInput

#guard EndpointQuery.prefixNodes 36 7 == 80603140213

private def arcs : IndexedBinaryInput 2 2 1 where
  tails := #v[0, 0]
  heads := #v[1, 1]
  sources := #v[0]
  targets := #v[1]
  numerators := #v[3, 1]
  denominators := #v[2, 2]
  numerator_pos i := by fin_cases i <;> decide
  denominator_pos i := by fin_cases i <;> decide

private def directOnly : CountingMachine where
  seed := 0
  run _ _ := ⟨0, 0, 0, 0⟩

private def index := normalizedIndex 2 1
private def prepared := arcs.preparedForInput
private def input := (arcs.preparedTableForInput prepared rfl).cacheTests index

private abbrev VertexType := Vertex (Fin 2) 1

private def graphFront := arcs.sparseOuterFrontWithWork directOnly
private def selectedPaths (i : Fin 2) : List VertexType :=
  if i = 0 then [source i, core 0, core 1, sink i] else [source i, sink i]
private def projected := recoverWithWork arcs.preparedAccess index graphFront.1.data.labels selectedPaths
private def resultWire := witnessWireWithWork arcs.preparedAccess projected.1

#guard graphFront.1.ready.isSome && decide (arcs.preparedBitData.2 < graphFront.2)
#guard resultWire.1 == [[(1, 1)]]
#guard decide (0 < projected.2 ∧ 0 < resultWire.2)

private def firstSource : VertexType := source (originalPair (0 : Fin 1))
private def firstChild : Finset VertexType := {firstSource}
private def secondChild : Finset VertexType := Finset.univ \ firstChild
private def split : Finset (Finset VertexType) := {firstChild, secondChild}
private def rowDemand : Demand VertexType 2 := (0, firstSource, core 0)
private def rows : EncodedRowTrie := .ofKeys
  [EncodedTable.key (k := 2) index firstChild [(0, firstSource, firstSource)],
    EncodedTable.key (k := 2) index secondChild [(0, core 0, core 0)]]

private def accepted :=
  EncodedTable.measuredTryJoin 32 directOnly 2 none input index 1 0 rows Finset.univ [rowDemand] split

private def traced :=
  EncodedTable.measuredTraceJoin 32 directOnly 2 none input index 1 0 rows Finset.univ [rowDemand] split

private def rejected :=
  EncodedTable.measuredTryJoin 32 directOnly 2 none input index 1 0 .empty Finset.univ [rowDemand] split

#guard accepted.1 && !rejected.1
#guard traced.1 == some [((firstSource, core 0), rowDemand)]
#guard decide (0 < accepted.2 ∧ accepted.2 < traced.2)
#eval (accepted.2, rejected.2, traced.2)

-- A one-vertex clique has one empty label. Ask the real grouping
-- interpreter for that table entry, then return it as the clique count.
private def grouped : CountingMachine :=
  CountingAdapter.machine 0 3 3
    (QueryMachines.QueryMachine.query (fun (_ : ExplicitCost.CliqueInput) => (0, [])))
    (fun _ _ _ => 0)

private def factors : EncodedFactors 1 1 2 1 2 where
  arcs := #v[(0, 0), (0, 0)]
  allowed := #v[#v[true, false]]
  children := #v[⟨#v[true], [0], []⟩, ⟨#v[true], [0], []⟩]
  rows := .ofKeys [[true, false]]

private def checkGrouped (conditions : List (Fin 1 × Fin 2)) : ℕ × ℕ × Bool :=
  let F := factors.setConditions conditions
  let assignment := groupAssignment (grouped.groups_pos 0) factors.childLoads
  let Q := PreparedQueries.ofFactors F assignment 1
  let dim := F.queryEnvelope (grouped.groups 0) 1
  let counted := factors.observeBitCount grouped 2 (some 0) 1 F
  let encoded := Q.writeRequest grouped 0
  let output := wd (some (Q.run grouped 0 dim).value)
  (counted.1, counted.2, decide (encoded = wd (Q.preparedInput grouped 0)) &&
    (PreparedQueries.readCount output == some (F.directScan 1).1) &&
    decide (0 < (Q.run grouped 0 dim).operations) &&
    decide (counted.2 ≤ preparedBitCharge grouped 0 dim 4 Q))

private def groupedStart := checkGrouped []
private def groupedKept := checkGrouped [(0, 0)]
private def groupedRejected := checkGrouped [(0, 1)]

#guard groupedStart.1 == 1 && groupedKept.1 == 1 && groupedRejected.1 == 0
#guard groupedStart.2.2 && groupedKept.2.2 && groupedRejected.2.2
#eval (groupedStart.2.1, groupedKept.2.1, groupedRejected.2.1)

end DSPP.Sparse.Verification
