import DSPP.Logarithmic.Solver
import DSPP.Logarithmic.PreprocessData

namespace DSPP.Logarithmic.Preprocess

variable {V : Type*} {n k : ℕ}
variable [Fintype V] [DecidableEq V]

/-- Enumerate vertices in their supplied index order. -/
def verticesAt (index : V ≃ Fin n) : List V :=
  (List.finRange n).map index.symm

omit [Fintype V] [DecidableEq V] in
@[simp] theorem mem_verticesAt (index : V ≃ Fin n) (v : V) : v ∈ verticesAt index := by
  exact List.mem_map.mpr ⟨index v, List.mem_finRange _, index.symm_apply_apply v⟩

omit [Fintype V] [DecidableEq V] in
theorem verticesAt_nodup (index : V ≃ Fin n) : (verticesAt index).Nodup :=
  (List.nodup_finRange n).map index.symm.injective

private def classTest (p : Prepared n k) (index : V ≃ Fin n) (u v : V) : Bool :=
  (List.finRange k).all fun j => decide (p.coordinate (index u) j = p.coordinate (index v) j)

/-- Break ties in the common potential order by vertex index. -/
private def rank (p : Prepared n k) (index : V ≃ Fin n) (s t : Fin n) (v : V) : ℕ :=
  potential p.table s t (index v) * n + (index v).val

omit [Fintype V] [DecidableEq V] in
private theorem rank_lt_of_potential_lt (p : Prepared n k) (index : V ≃ Fin n) (s t : Fin n)
    {u v : V} (h : potential p.table s t (index u) < potential p.table s t (index v)) :
    rank p index s t u < rank p index s t v := by
  have hu := (index u).isLt
  have hm := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
  unfold rank
  rw [Nat.succ_mul] at hm
  omega

private theorem rank_injective (p : Prepared n k) (index : V ≃ Fin n) (s t : Fin n) :
    Function.Injective (rank p index s t) := by
  intro u v h
  have he : potential p.table s t (index u) = potential p.table s t (index v) := by
    rcases lt_trichotomy (potential p.table s t (index u)) (potential p.table s t (index v)) with
      hlt | heq | hgt
    · exact (ne_of_lt (rank_lt_of_potential_lt p index s t hlt) h).elim
    · exact heq
    · exact (ne_of_lt (rank_lt_of_potential_lt p index s t hgt) h.symm).elim
  apply index.injective
  apply Fin.ext
  unfold rank at h
  rw [he] at h
  omega

variable {G : Instance V k} {index : V ≃ Fin n} {weight : Weights n}

theorem classTest_spec (h : Represents G index weight) (u v : V) :
    classTest (prepare weight (index ∘ G.s) (index ∘ G.t)) index u v = true ↔ G.SameClass u v := by
  rw [← centered_eq_iff]
  simp only [classTest, List.all_eq_true, List.mem_finRange, forall_const, decide_eq_true_eq]
  rw [funext_iff]
  apply forall_congr'
  intro j
  rw [← Int.cast_inj (α := ℝ), prepared_coordinate h, prepared_coordinate h]
  exact mul_right_inj' (by exact_mod_cast (Nat.ne_of_gt j.pos) : (k : ℝ) ≠ 0)

private def verticesInOrder (p : Prepared n k) (index : V ≃ Fin n) (s t : Fin n) : List V :=
  (verticesAt index).mergeSort fun u v => decide (rank p index s t u ≤ rank p index s t v)

private theorem verticesInOrder_nodup (p : Prepared n k) (index : V ≃ Fin n) (s t : Fin n) :
    (verticesInOrder p index s t).Nodup :=
  (verticesAt_nodup index).mergeSort

private theorem verticesInOrder_sorted (p : Prepared n k) (index : V ≃ Fin n) (s t : Fin n) :
    (verticesInOrder p index s t).Pairwise fun u v => rank p index s t u < rank p index s t v := by
  let r := rank p index s t
  have h : (verticesInOrder p index s t).Pairwise fun u v => r u ≤ r v := by
    simpa only [verticesInOrder, decide_eq_true_eq] using
      List.pairwise_mergeSort (le := fun u v => decide (r u ≤ r v))
        (fun a b c hab hbc => decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
        (fun a b => by simp [le_total (r a) (r b)]) (verticesAt index)
  exact (h.and (verticesInOrder_nodup p index s t)).imp
    (fun hab => lt_of_le_of_ne hab.1 (fun he => hab.2 (rank_injective p index s t he)))

/-- The table consumes Boolean DAG entries and compares integer coordinates. -/
def tableInputAt (p : Prepared n k) (index : V ≃ Fin n) (s t : Fin n)
    (hEdge : ∀ i u v, p.inD i (index u) (index v) = true ↔ G.inD i u v)
    (hClass : ∀ u v, classTest p index u v = true ↔ G.SameClass u v)
    (hOrder : ∀ i u v, G.inD i u v → G.SameClass u v →
      potential p.table s t (index u) < potential p.table s t (index v)) : TableInput G where
  vertices := verticesInOrder p index s t
  vertices_nodup := verticesInOrder_nodup p index s t
  vertices_complete v := List.mem_mergeSort.mpr (mem_verticesAt index v)
  edge i u v := p.inD i (index u) (index v)
  edge_spec := hEdge
  same := classTest p index
  same_spec := hClass
  rank := rank p index s t
  order := verticesInOrder_sorted p index s t
  edge_order i u v hsame hedge :=
    rank_lt_of_potential_lt p index s t (hOrder i u v ((hEdge _ _ _).mp hedge) ((hClass _ _).mp hsame))

def preparedTableInput (h : Represents G index weight) (s t : Fin k → V)
    (hs : s = G.s) (ht : t = G.t) : TableInput G :=
  letI : NeZero k := ⟨by have := G.two_le_k; omega⟩
  tableInputAt (prepare weight (index ∘ s) (index ∘ t)) index (index (s 0)) (index (t 0))
    (by subst s; subst t; exact prepared_inD h)
    (by subst s; subst t; exact classTest_spec h)
    (by
      subst s
      subst t
      intro i u v hedge hsame
      simp only [prepare]
      exact_mod_cast
        ((potential_correct h 0 u).trans_lt ((common_order G hedge
          ((centered_eq_iff G u v).mpr hsame)).trans_eq (potential_correct h 0 v).symm)))

/-- Comparison implementation using only signed integer coordinates and deviations. -/
def preparedCellTests (p : Prepared n k) (index : V ≃ Fin n) : CellTests V k where
  coordinateLE j u v := decide (p.coordinate (index u) j ≤ p.coordinate (index v) j)
  deviationLE c v j r :=
    decide (p.deviation (index ∘ c) (index v) j ≤ r.elim 0
      fun (a, l) => p.deviation (index ∘ c) (index a) l)

theorem preparedCellTests_of_coordinate {p : Prepared n k}
    (hcoordinate : ∀ v j, (p.coordinate (index v) j : ℝ) = (k : ℝ) * centered G v j) :
    (preparedCellTests p index).Correct (centered G) := by
  have hp : (0 : ℝ) < k := by exact_mod_cast (by have := G.two_le_k; omega : 0 < k)
  have hdev (c : Fin k → V) (v : V) (j : Fin k) :
      (p.deviation (index ∘ c) (index v) j : ℝ) =
        (k : ℝ) * |centered G v j - centered G (c j) j| := by
    rw [Prepared.deviation, Int.cast_abs, Int.cast_sub, Function.comp_apply, hcoordinate,
      hcoordinate, ← mul_sub, abs_mul, abs_of_pos hp]
  constructor
  · intro j u v
    simp only [preparedCellTests, decide_eq_true_eq]
    rw [← Int.cast_le (R := ℝ), hcoordinate, hcoordinate]
    exact mul_le_mul_iff_of_pos_left hp
  · intro c v j r
    simp only [preparedCellTests, decide_eq_true_eq]
    rw [← Int.cast_le (R := ℝ), hdev]
    have he :
        ((r.elim 0 fun (a, l) => p.deviation (index ∘ c) (index a) l : ℤ) : ℝ) =
        (k : ℝ) * r.value (centered G) (fun i => centered G (c i) i) := by
      rcases r with _ | ⟨a, l⟩
      · simp [CutIndex.value]
      · exact hdev c a l
    rw [he]
    exact mul_le_mul_iff_of_pos_left hp

theorem preparedCellTests_correct (h : Represents G index weight) :
    (preparedCellTests (prepare weight (index ∘ G.s) (index ∘ G.t)) index).Correct (centered G) :=
  preparedCellTests_of_coordinate (prepared_coordinate h)

end DSPP.Logarithmic.Preprocess
