import DSPP.Logarithmic.IndexedSolver
import DSPP.Logarithmic.TableTrace

namespace DSPP.Logarithmic.Preprocess

open DirectedInput

variable {V E : Type*} {n k : ℕ} [Fintype V] [DecidableEq V] [Fintype E]
variable (B : BinaryWeights E) (src tgt : E → V) (s t : Fin k → V)
variable (index : Vertex V k ≃ Fin n) (arcs : List E) (complete : ∀ e, e ∈ arcs)

def rationalTrace : Option (StepFamily V E k) × ℕ :=
  if hz : k = 0 then (some (fun i => Fin.elim0 (Fin.cast hz i)), 1)
  else
    let check := 1 + 5 * k ^ 2
    if conflictingTerminals s t then (none, check)
    else
      let b := prepareBinary B src tgt s t index arcs
      let before := check + binaryPrepareVisits n k arcs.length
      if b.data.reachable then
        let input := binaryTableInput B src tgt s t index arcs complete b rfl
        let tests := preparedCellTests b.data index
        let cells := cellsFor tests input.vertices
        let table := tableTraceAt input (solverWidth (pairCount k)) cells source sink
        (table.1.map (ArcScan.recoverWithTable index b.labels),
          before + (n + 1) ^ 2 + pairCount k * (n + solverWidth (pairCount k) + 1) +
            (cellGenerationSlots tests input.vertices + table.2))
      else (none, before)

theorem rationalTrace_result : (rationalTrace B src tgt s t index arcs complete).1 =
    solveRational B src tgt s t index arcs complete := by
  unfold rationalTrace solveRational
  split
  · rfl
  · dsimp only
    split
    · rfl
    · split
      · simp only [tableTraceAt_result, solveNormalizedAt]
      · rfl

theorem rationalTrace_visits : (rationalTrace B src tgt s t index arcs complete).2 ≤
    rationalSlots B src tgt s t index arcs complete := by
  unfold rationalTrace rationalSlots
  split
  · exact le_rfl
  · dsimp only
    split
    · exact le_rfl
    · split
      · let _ : NeZero (pairCount k) := ⟨by have := two_le_pairCount k; omega⟩
        unfold normalizedSlots
        dsimp only
        gcongr
        apply tableTraceAt_visits
      · exact le_rfl

namespace IndexedBinaryInput

variable {N m p : ℕ} (I : IndexedBinaryInput N m p)

/-- Replay the solver on the same labels, including entry setup and output
materialization. The count includes all major loop visits of the table replay. -/
def trace : Option (Vector (List (Fin m × Fin N)) p) × ℕ :=
  let run := rationalTrace I.weights I.tails.get I.heads.get I.sources.get I.targets.get
    (normalizedIndex N p) (List.finRange m) List.mem_finRange
  (run.1.map Vector.ofFn, m + run.2 + p)

theorem trace_result : I.trace.1 = I.solve := by
  simp only [trace, solve, rationalTrace_result]

theorem trace_visits : I.trace.2 ≤ I.slots := by
  unfold trace slots
  dsimp only
  gcongr
  apply rationalTrace_visits

end IndexedBinaryInput

end DSPP.Logarithmic.Preprocess
