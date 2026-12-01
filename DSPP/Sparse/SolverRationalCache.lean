import DSPP.Sparse.SolverDecision

namespace DSPP.Logarithmic

open Instance Sparse

variable {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} {G : Instance V k}

/-- Eagerly materialize all comparisons that read the rational preprocessing
    table. The sparse stages subsequently read indexed Boolean records. -/
def cacheComparisons (T : Comparisons V k) (index : V ≃ Fin n) : Comparisons V k :=
  let entries := Vector.ofFn fun j : Fin k => Vector.ofFn fun u : Fin n =>
    Vector.ofFn fun v : Fin n => T j (index.symm u) (index.symm v)
  fun j u v => ((entries.get j).get (index u)).get (index v)

omit [Fintype V] [DecidableEq V] in
theorem cacheComparisons_eq (T : Comparisons V k) (index : V ≃ Fin n) :
    cacheComparisons T index = T := by
  funext j u v
  simp [cacheComparisons]

/-- The DAG incidence and class tests are likewise cached before enumeration.
    Sorted vertices and their proof of order are shared with preparation. -/
def TableInput.cacheTests (input : TableInput G) (index : V ≃ Fin n) : TableInput G :=
  let classes := Vector.ofFn fun u : Fin n => Vector.ofFn fun v : Fin n =>
    input.same (index.symm u) (index.symm v)
  let same := fun u v => (classes.get (index u)).get (index v)
  let edge := cacheComparisons input.edge index
  have hs : same = input.same := by funext u v; simp [same, classes]
  have he : edge = input.edge := cacheComparisons_eq input.edge index
  { input with
    edge := edge
    edge_spec := by rw [he]; exact input.edge_spec
    same := same
    same_spec := by rw [hs]; exact input.same_spec
    edge_order := by rw [hs, he]; exact input.edge_order }

theorem TableInput.cacheTests_eq (input : TableInput G) (index : V ≃ Fin n) :
    input.cacheTests index = input := by
  have hs : (fun u v =>
      ((Vector.ofFn fun a : Fin n => Vector.ofFn fun b : Fin n =>
        input.same (index.symm a) (index.symm b)).get (index u)).get (index v)) = input.same := by
    funext u v
    simp
  unfold TableInput.cacheTests
  dsimp only
  rcases input with ⟨vertices, hNodup, hComplete, edge, hEdge, same, hSame, rank, hOrder, hEdgeOrder⟩
  dsimp only at hs ⊢
  simp only [cacheComparisons_eq, hs]

namespace Preprocess.IndexedBinaryInput

open DirectedInput Sparse

variable {m : ℕ} (B : IndexedBinaryInput n m k) (M : CountingMachine)

/-- Rational decision and recovery with word-size DAG and comparison reads
    after the exact integer preprocessing phase. -/
def runSparse : Bool × Option (Vector (List (Fin m × Fin n)) k) :=
  let index := normalizedIndex n k
  let arcs := List.finRange m
  let b := prepareBinary B.weights B.tails.get B.heads.get B.sources.get B.targets.get index arcs
  if b.data.reachable then
    let input := (binaryTableInput B.weights B.tails.get B.heads.get B.sources.get B.targets.get
      index arcs List.mem_finRange b rfl).cacheTests index
    let T := cacheComparisons (cappedComparisons b.data.table index source sink) index
    let level := selectedLevel M (pairCount k)
    let w := Sparse.solverWidth (pairCount k)
    let l := solverCrossings (pairCount k)
    let yes := EncodedTable.decideRoot M level input index T w l source sink
    let recovered :=
      if yes then
        let out := EncodedTable.recoverEntry M level input index T w l (input.vertices.length + 1)
          Finset.univ (EncodedTable.rootDemands source sink).toFinset
        out.map fun P i => P (i, source i, sink i)
      else none
    (yes, (recovered.map (ArcScan.recoverWithTable index b.labels)).map Vector.ofFn)
  else (false, none)

theorem runSparse_result : B.runSparse M = (B.decideSparse M, B.solveSparse M) := by
  unfold runSparse decideSparse solveSparse decideSparseRational solveSparseRational EncodedTable.recoverRoot
  simp only [TableInput.cacheTests_eq, cacheComparisons_eq]
  split <;> rfl

end Preprocess.IndexedBinaryInput

end DSPP.Logarithmic
