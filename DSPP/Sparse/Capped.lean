import DSPP.Logarithmic.SimultaneousCut

open Classical

namespace DSPP.Sparse

open Logarithmic

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- Source distance truncated at the distance to the role's target. -/
def capped (G : Instance V k) (v : V) (i : Fin k) : ℝ :=
  if G.Reach (G.s i) v then min (G.dist (G.s i) v) (G.d i) else G.d i

theorem capped_le (G : Instance V k) (v : V) (i : Fin k) : capped G v i ≤ G.d i := by
  unfold capped
  split_ifs
  · exact min_le_right _ _
  · rfl

theorem capped_increment (G : Instance V k) {u v : V} (huv : G.arc u v) (j : Fin k) :
    capped G v j - capped G u j ≤ G.len u v := by
  have hl := G.len_pos _ _ huv
  by_cases hu : G.Reach (G.s j) u
  · obtain ⟨hv, hdist⟩ := G.dist_le_dist_add_len hu huv
    rw [capped, capped, ite_eq_left hv, ite_eq_left hu]
    rcases le_total (G.dist (G.s j) u) (G.d j) with h | h
    · rw [min_eq_left h]
      linarith [min_le_left (G.dist (G.s j) v) (G.d j)]
    · rw [min_eq_right h]
      linarith [min_le_right (G.dist (G.s j) v) (G.d j)]
  · rw [show capped G u j = G.d j by simp [capped, hu]]
    linarith [capped_le G v j]

theorem capped_owner_increment (G : Instance V k) {u v : V} {i : Fin k}
    (h : G.inD i u v) : capped G v i - capped G u i = G.len u v := by
  obtain ⟨hv, hd, hc, _⟩ := G.lem_Di_a h
  have hu := h.2.1
  have hp := G.len_pos _ _ h.1
  rw [capped, capped, ite_eq_left hv, ite_eq_left hu, min_eq_left hc,
    min_eq_left (show G.dist (G.s i) u ≤ G.d i by linarith)]
  linarith

theorem capped_strict_chain (G : Instance V k) {i : Fin k} {R : List V}
    (hR : R.IsChain (G.inD i)) : R.IsChain (fun u v => capped G u i < capped G v i) :=
  hR.imp fun u v h => by
    linarith [capped_owner_increment G h, G.len_pos u v h.1]

theorem capped_onOwnerArcs (G : Instance V k) {R : Fin k → List V}
    (hR : ∀ i, (R i).IsChain (G.inD i)) : OnOwnerArcs (capped G) R := by
  intro i
  exact (hR i).imp fun u v h => by
    rw [capped_owner_increment G h]
    exact ⟨fun j => capped_increment G h.1 j, (G.len_pos u v h.1).le⟩

theorem capped_solution (G : Instance V k) {R : Fin k → List V}
    (hR : G.IsSolution R) : ∀ i, (R i).IsChain (G.inD i) :=
  fun i => (G.lem_Di_b (hR.1 i).1).1 (hR.1 i)

end

end DSPP.Sparse
