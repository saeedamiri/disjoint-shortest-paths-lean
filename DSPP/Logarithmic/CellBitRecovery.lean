import DSPP.Logarithmic.IndexedRecordTrace
import DSPP.Logarithmic.ArithmeticTrace

namespace DSPP.Logarithmic.Preprocess

open DirectedInput

variable {N m p n : Nat}

/-- Read an address, inspect the label tag and project a base-arc step in
one pass. Synthetic arcs are discarded as soon as their tags are read. -/
def projectStepsWithWork (field : Nat) (index : Vertex (Fin N) p ≃ Fin n)
    (labels : ArcScan.Table (Arc (Fin m) p) n) :
    Vertex (Fin N) p → List (Vertex (Fin N) p) → List (Fin m × Fin N) × Nat
  | _, [] => ([], field)
  | u, v :: vs =>
    let addr := arcIndexArithmetic (index u) (index v)
    let work := (addr.2.map ArithmeticStep.bitWork).sum + 5 * field
    match ArcScan.get labels ⟨addr.1, (finProdFinEquiv (index u, index v)).isLt⟩ with
    | none => ([], work)
    | some e =>
      let tail := projectStepsWithWork field index labels v vs
      match e, v with
      | .inl a, .inl w => ((a, w) :: tail.1, tail.2 + work + field)
      | _, _ => (tail.1, tail.2 + work)

theorem projectStepsWithWork_result (field : Nat) (index : Vertex (Fin N) p ≃ Fin n)
    (labels : ArcScan.Table (Arc (Fin m) p) n) (u : Vertex (Fin N) p)
    (vs : List (Vertex (Fin N) p)) :
    (projectStepsWithWork field index labels u vs).1 =
      projectSteps (ArcScan.readSteps (ArcScan.lookup index labels) u vs) := by
  induction vs generalizing u with
  | nil => rfl
  | cons v vs ih =>
    have he : (⟨(arcIndexArithmetic (index u) (index v)).1,
      (finProdFinEquiv (index u, index v)).isLt⟩ : Fin (n * n)) =
        finProdFinEquiv (index u, index v) :=
      Fin.ext (arcIndexArithmetic_result ..)
    cases h : ArcScan.get labels (finProdFinEquiv (index u, index v)) with
    | none => simp only [projectStepsWithWork, ArcScan.lookup, ArcScan.readSteps, he, h]; rfl
    | some e =>
      simp only [projectStepsWithWork, ArcScan.lookup, ArcScan.readSteps, he, h]
      cases e <;> cases v <;> simp [projectSteps, ih]

theorem projectStepsWithWork_work (field : Nat) (index : Vertex (Fin N) p ≃ Fin n)
    (labels : ArcScan.Table (Arc (Fin m) p) n) (u : Vertex (Fin N) p)
    (vs : List (Vertex (Fin N) p)) :
    (projectStepsWithWork field index labels u vs).2 ≤
      field + vs.length * (2 * ((n * n).size + 1) ^ 2 + 6 * field) := by
  induction vs generalizing u with
  | nil => simp [projectStepsWithWork]
  | cons v vs ih =>
    have haddr := arcIndexArithmetic_bitWork (index u) (index v)
    unfold projectStepsWithWork
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    dsimp only
    split
    · omega
    · rename_i e _
      have ht := ih v
      cases e <;> cases v <;> dsimp only <;> omega

/-- Each output pair stores its list header, its projected arc/vertex
records, and the dense label lookups that were reached. -/
def recoverWithWork (field : Nat) (index : Vertex (Fin N) p ≃ Fin n)
    (labels : ArcScan.Table (Arc (Fin m) p) n)
    (Q : Fin (pairCount p) → List (Vertex (Fin N) p)) :
    Vector (List (Fin m × Fin N)) p × Nat :=
  let runs := Vector.ofFn fun i : Fin p =>
    let j := originalPair i
    projectStepsWithWork field index labels (source j) (Q j).tail
  (runs.map Prod.fst, ((List.finRange p).map (fun i => (runs.get i).2 + 3 * field)).sum)

theorem recoverWithWork_result (field : Nat) (index : Vertex (Fin N) p ≃ Fin n)
    (labels : ArcScan.Table (Arc (Fin m) p) n)
    (Q : Fin (pairCount p) → List (Vertex (Fin N) p)) :
    (recoverWithWork field index labels Q).1 = Vector.ofFn (ArcScan.recoverWithTable index labels Q) := by
  ext i
  simp [recoverWithWork, projectStepsWithWork_result, ArcScan.recoverWithTable, projectSolution]

private theorem sum_map_le_of_pointwise {α : Type*} (l : List α) (f g : α → Nat)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem recoverWithWork_work (field : Nat) (index : Vertex (Fin N) p ≃ Fin n)
    (labels : ArcScan.Table (Arc (Fin m) p) n)
    (Q : Fin (pairCount p) → List (Vertex (Fin N) p))
    (hQ : ((List.finRange (pairCount p)).flatMap Q).length ≤ n) :
    (recoverWithWork field index labels Q).2 ≤
      p * (4 * field) + n * (2 * ((n * n).size + 1) ^ 2 + 6 * field) := by
  let c := 2 * ((n * n).size + 1) ^ 2 + 6 * field
  have hsum : ∀ xs : List (Fin p),
      (xs.map (fun i => 4 * field + (Q (originalPair i)).length * c)).sum =
        xs.length * (4 * field) + ((xs.map originalPair).flatMap Q).length * c := by
    intro xs
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatMap_cons, List.length_append,
        ih, Nat.add_mul]
      ring
  have hn : (((List.finRange p).map originalPair).flatMap Q).length ≤ n := by
    have hp := (((List.nodup_finRange p).map originalPair_injective).subperm
      (show (List.finRange p).map originalPair ⊆ List.finRange (pairCount p) from
        fun _ _ => List.mem_finRange _))
    obtain ⟨xs, he, hs⟩ := List.subperm_iff.mp hp
    rw [← (he.flatMap_right Q).length_eq] at hQ
    exact (hs.flatMap Q).length_le.trans hQ
  simp only [recoverWithWork, Vector.get_ofFn]
  refine (sum_map_le_of_pointwise _ _ (fun i => 4 * field + (Q (originalPair i)).length * c)
    (fun i _ => ?_)).trans ?_
  · have h := projectStepsWithWork_work field index labels (source (originalPair i)) (Q (originalPair i)).tail
    have hlen : (Q (originalPair i)).tail.length ≤ (Q (originalPair i)).length := by simp
    have ht := Nat.mul_le_mul_right c hlen
    change _ ≤ field + (Q (originalPair i)).tail.length * c at h
    omega
  · rw [hsum, List.length_finRange]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right c hn) _

end DSPP.Logarithmic.Preprocess

namespace DSPP.Logarithmic

variable {V : Type*} [Fintype V] [DecidableEq V] {k : Nat} [NeZero k] {G : Instance V k}

/-- The root row's full witness volume is bounded by the normalized vertex
count. The individually returned lists share those stored paths. -/
theorem tableRecordTraceAt_path_volume (input : TableInput G) (W : Nat) (cells : List (Finset V))
    {Q : Fin k → List V} (h : (tableRecordTraceAt input W cells G.s G.t).1 = some Q) :
    ((List.finRange k).flatMap Q).length ≤ Fintype.card V := by
  rw [tableRecordTraceAt_result] at h
  let roots := (List.finRange k).map fun i => (i, G.s i, G.t i)
  unfold solveTableAt at h
  change (readRows (earlier input W cells (input.vertices.length + 1)) Finset.univ roots.toFinset).map
    (fun R i => R (i, G.s i, G.t i)) = some Q at h
  obtain ⟨R, hR, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨e, he, heU, heD, heP⟩ := readRows_some hR
  have hs := earlier_sound input W cells _ e he
  rw [heU, heD, heP] at hs
  have hd : roots.Nodup := (List.nodup_finRange k).map (fun _ _ h => congrArg Prod.fst h)
  simpa only [roots, List.flatMap_map, Function.comp_apply, Finset.card_univ] using stored_path_volume hd hs

end DSPP.Logarithmic
