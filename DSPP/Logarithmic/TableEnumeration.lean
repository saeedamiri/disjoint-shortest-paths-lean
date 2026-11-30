import DSPP.Correctness.Complete

open scoped List

namespace DSPP.Logarithmic

/-! Enumeration with bounds on the lists generated, including before filtering. -/

section Enumeration

variable {α β : Type*}

/-- Ordered tuples of length at most the budget, generated without visiting longer tuples. -/
def boundedTuples (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | width + 1 =>
    let tails := boundedTuples alphabet width
    [] :: alphabet.flatMap fun a => tails.map (a :: ·)

theorem mem_boundedTuples {alphabet : List α} {width : Nat} {xs : List α} :
    xs ∈ boundedTuples alphabet width ↔ xs.length ≤ width ∧ ∀ a ∈ xs, a ∈ alphabet := by
  induction width generalizing xs with
  | zero => cases xs <;> simp [boundedTuples]
  | succ w ih =>
    cases xs with
    | nil => simp [boundedTuples]
    | cons a xs =>
      simp only [boundedTuples, List.mem_cons, List.cons_ne_nil, false_or, List.mem_flatMap,
        List.mem_map, List.cons.injEq, List.length_cons, Nat.succ_le_succ_iff, forall_eq_or_imp]
      constructor
      · rintro ⟨_, ha, _, ht, rfl, rfl⟩
        exact ⟨(ih.mp ht).1, ha, (ih.mp ht).2⟩
      · rintro ⟨hsize, ha, ht⟩
        exact ⟨a, ha, xs, ih.mpr ⟨hsize, ht⟩, rfl, rfl⟩

theorem length_boundedTuples (alphabet : List α) (width : Nat) :
    (boundedTuples alphabet width).length ≤ (alphabet.length + 1) ^ width := by
  induction width with
  | zero => simp [boundedTuples]
  | succ w ih =>
    have aux (xs : List α) : (xs.flatMap
        fun a => (boundedTuples alphabet w).map (a :: ·)).length =
        xs.length * (boundedTuples alphabet w).length := by
      induction xs with
      | nil => simp
      | cons a xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]
    simp only [boundedTuples, List.length_cons, aux, pow_succ]
    have hpos : 0 < (alphabet.length + 1) ^ w := by positivity
    calc
      alphabet.length * (boundedTuples alphabet w).length + 1
          ≤ alphabet.length * (alphabet.length + 1) ^ w + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _
      _ ≤ (alphabet.length + 1) ^ w * (alphabet.length + 1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm _ alphabet.length]
        omega

/-- Keep one record per key, and keep the record itself as the witness. -/
def dedupOn [DecidableEq β] (key : α → β) : List α → List α
  | [] => []
  | a :: as =>
    let rest := dedupOn key as
    if rest.any (fun b => decide (key b = key a)) then rest else a :: rest

theorem dedupOn_sublist [DecidableEq β] (key : α → β) (xs : List α) :
    dedupOn key xs <+ xs := by
  induction xs with
  | nil => exact .slnil
  | cons a as ih =>
    simp only [dedupOn]
    split
    · exact ih.cons _
    · exact ih.cons_cons _

theorem mem_map_dedupOn [DecidableEq β] (key : α → β) (xs : List α) (b : β) :
    b ∈ (dedupOn key xs).map key ↔ b ∈ xs.map key := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [dedupOn]
    split
    · rename_i h
      obtain ⟨y, hy, he⟩ := List.any_eq_true.mp h
      have ha : key a ∈ (dedupOn key as).map key :=
        List.mem_map.mpr ⟨y, hy, of_decide_eq_true he⟩
      simp only [List.map_cons, List.mem_cons, ← ih]
      exact ⟨Or.inr, fun h => h.elim (· ▸ ha) id⟩
    · simp [ih]

theorem nodup_map_dedupOn [DecidableEq β] (key : α → β) (xs : List α) :
    ((dedupOn key xs).map key).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    simp only [dedupOn]
    split
    · exact ih
    · rename_i h
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih⟩
      rintro hm
      obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
      exact h (List.any_eq_true.mpr ⟨y, hy, decide_eq_true he⟩)

theorem length_dedupOn_le [DecidableEq β] [Fintype β] (key : α → β) (xs : List α) :
    (dedupOn key xs).length ≤ Fintype.card β := by
  classical
  rw [← List.length_map key, ← List.toFinset_card_of_nodup (nodup_map_dedupOn key xs)]
  exact Finset.card_le_univ _

end Enumeration

/-- A deterministic presentation of the computed DAGs and point classes. Vertices are listed
in a common topological order on each point class. The integer rank is used only in proofs. -/
structure TableInput {k : Nat} {V : Type*} [Fintype V] [DecidableEq V]
    (G : Instance V k) where
  vertices : List V
  vertices_nodup : vertices.Nodup
  vertices_complete : ∀ v, v ∈ vertices
  edge : Fin k → V → V → Bool
  edge_spec : ∀ i u v, edge i u v = true ↔ G.inD i u v
  same : V → V → Bool
  same_spec : ∀ u v, same u v = true ↔ G.SameClass u v
  rank : V → Nat
  order : vertices.Pairwise fun u v => rank u < rank v
  edge_order : ∀ i u v, same u v = true → edge i u v = true → rank u < rank v

namespace TableInput
variable {k : Nat} {V : Type*} [Fintype V] [DecidableEq V] {G : Instance V k}

theorem length_vertices (input : TableInput G) :
    input.vertices.length = Fintype.card V := by
  rw [← List.toFinset_card_of_nodup input.vertices_nodup]
  congr 1
  ext v
  simp [input.vertices_complete]

/-- All labelled ordered pairs of input vertices, used as the alphabet for demands and arcs. -/
def alphabet (input : TableInput G) : List (Demand V k) :=
  (List.finRange k).flatMap fun i =>
    input.vertices.flatMap fun u => input.vertices.map fun v => (i, u, v)

theorem mem_alphabet (input : TableInput G) (δ : Demand V k) :
    δ ∈ input.alphabet := by
  rcases δ with ⟨i, u, v⟩
  simp [alphabet, input.vertices_complete]

theorem length_alphabet (input : TableInput G) :
    input.alphabet.length = k * Fintype.card V ^ 2 := by
  have aux (xs : List V) (i : Fin k) :
      (xs.flatMap fun u => input.vertices.map fun v => (i, u, v)).length =
        xs.length * input.vertices.length := by
    induction xs with
    | nil => simp
    | cons u xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  have aux' (xs : List (Fin k)) :
      (xs.flatMap fun i =>
        input.vertices.flatMap fun u => input.vertices.map fun v => (i, u, v)).length =
        xs.length * (input.vertices.length * input.vertices.length) := by
    induction xs with
    | nil => simp
    | cons i xs ih => simp [ih, aux, Nat.succ_mul, Nat.add_comm]
  simp [alphabet, aux', input.length_vertices, pow_two]

end TableInput

variable {k : Nat} {V : Type*} [Fintype V] [DecidableEq V] {G : Instance V k}

/-- Both children are strictly smaller disjoint masks covering the parent. -/
def ProperPartition (U A B : Finset V) : Prop :=
  A.card < U.card ∧ B.card < U.card ∧ A ∪ B = U ∧ Disjoint A B

instance (U A B : Finset V) : Decidable (ProperPartition U A B) := by
  unfold ProperPartition
  infer_instance

/-- Every vertex used by the solution inside the mask has the same position. -/
def OneSolutionClass (G : Instance V k) (P : Fin k → List V) (U : Finset V) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, (∃ i, u ∈ P i) → (∃ i, v ∈ P i) → G.SameClass u v

/-- The structural promise needed for completeness. The cell list is an input to
the evaluator and the tree is used only in the proof. -/
inductive BoundedWitnessTree (G : Instance V k) (P : Fin k → List V)
    (cells : List (Finset V)) (W : Nat) : Finset V → Prop
  | leaf {U} : U ∈ cells → numPieces P U ≤ W → OneSolutionClass G P U →
      BoundedWitnessTree G P cells W U
  | split {U A B} : U ∈ cells → numPieces P U ≤ W → ProperPartition U A B →
      BoundedWitnessTree G P cells W A → BoundedWitnessTree G P cells W B →
      BoundedWitnessTree G P cells W U

theorem BoundedWitnessTree.width {P : Fin k → List V} {F : List (Finset V)}
    {W : Nat} {U : Finset V} (tree : BoundedWitnessTree G P F W U) : numPieces P U ≤ W := by
  cases tree <;> assumption



end DSPP.Logarithmic

