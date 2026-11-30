import DSPP.Logarithmic.ArcScan

namespace DSPP.Logarithmic

private def noArcs {V : Type} {k : ℕ} (s t : Fin k → V) : DirectedInput V Empty k where
  src := Empty.elim
  tgt := Empty.elim
  weight := Empty.elim
  weight_pos e := e.elim
  s := s
  t := t

private def singleton : DirectedInput (Fin 1) Empty 1 := noArcs (fun _ => 0) (fun _ => 0)

example : singleton.normalize.HasSolution := by
  apply singleton.normalize_hasSolution_iff.mpr
  refine ⟨fun _ => [], fun i => ?_, fun i j hij => ?_⟩
  · change singleton.graph.IsShortestPath (0 : Fin 1) [] 0
    refine ⟨⟨rfl, by simp [MGraph.verts]⟩, fun R hR => ?_⟩
    rw [singleton.graph.eq_nil_of_isPath_self hR]
  · exact (hij (Subsingleton.elim i j)).elim

private def overlap : DirectedInput (Fin 1) Empty 2 := noArcs (fun _ => 0) (fun _ => 0)

private theorem overlap_test : overlap.terminalConflict = true := rfl

example : ¬ overlap.normalize.HasSolution := by
  intro h
  exact overlap.no_sharedTerminal (overlap.normalize_hasSolution_iff.mp h)
    (overlap.terminalConflict_correct.mp overlap_test)

private def unreachable : DirectedInput (Fin 2) Empty 1 := noArcs (fun _ => 0) (fun _ => 1)

example : ¬ unreachable.AllReachable := by
  rintro h
  obtain ⟨R, hR⟩ := h 0
  cases R with
  | nil =>
    change (0 : Fin 2) = 1 at hR
    exact (by decide : (0 : Fin 2) ≠ 1) hR
  | cons x _ => exact x.1.elim

example :
    ArcScan.get (n := 2)
      (ArcScan.scan (ArcScan.key (fun _ : Fin 3 => 0) (fun _ => 1))
        (fun i => if i = 0 then 6 else (2 : ℕ)) [0, 2, 1])
      (ArcScan.key (fun _ : Fin 3 => 0) (fun _ => 1) 0) = some 2 := by decide

end DSPP.Logarithmic
