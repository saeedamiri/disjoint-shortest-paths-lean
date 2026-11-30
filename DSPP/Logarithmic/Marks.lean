import DSPP.Pieces

open Classical

namespace DSPP.Logarithmic

variable {V : Type*} [DecidableEq V] {k : ℕ}

/-- One mark at the inside end of a crossing arc, with multiplicity retained across arcs. -/
def insideEnd (U : Finset V) (e : V × V) : List V :=
  if e.1 ∈ U then
    if e.2 ∈ U then [] else [e.1]
  else
    if e.2 ∈ U then [e.2] else []

def terminalMark (U : Finset V) (v : Option V) : List V :=
  v.toList.filter fun u => decide (u ∈ U)

def marks (U : Finset V) (R : List V) : List V :=
  terminalMark U R.head? ++ terminalMark U R.getLast? ++ (arcs R).flatMap (insideEnd U)

def inheritedMarks (U S : Finset V) (R : List V) : ℕ :=
  (marks U R).countP fun v => decide (v ∈ S)

def newEnds (U S : Finset V) (R : List V) : ℕ :=
  (arcs R).countP fun e => decide (e.1 ∈ U ∧ e.2 ∈ U ∧ ((e.1 ∈ S) ≠ (e.2 ∈ S)))

theorem insideEnd_length (U : Finset V) (e : V × V) :
    (insideEnd U e).length = if (e.1 ∈ U) ≠ (e.2 ∈ U) then 1 else 0 := by
  by_cases h₁ : e.1 ∈ U <;> by_cases h₂ : e.2 ∈ U <;> simp [insideEnd, h₁, h₂]

theorem insideEnd_split {U S : Finset V} (h : S ⊆ U) (e : V × V) :
    (insideEnd S e).length = (insideEnd U e).countP (fun v => decide (v ∈ S)) +
      (if e.1 ∈ U ∧ e.2 ∈ U ∧ ((e.1 ∈ S) ≠ (e.2 ∈ S)) then 1 else 0) := by
  by_cases h₁ : e.1 ∈ S
  · by_cases h₂ : e.2 ∈ S
    · simp [insideEnd, h₁, h₂, h h₁, h h₂]
    · by_cases h₃ : e.2 ∈ U <;> simp [insideEnd, h₁, h₂, h h₁, h₃]
  · by_cases h₂ : e.2 ∈ S
    · by_cases h₃ : e.1 ∈ U <;> simp [insideEnd, h₁, h₂, h h₂, h₃]
    · by_cases h₃ : e.1 ∈ U <;> by_cases h₄ : e.2 ∈ U <;>
        simp [insideEnd, h₁, h₂, h₃, h₄]

theorem terminalMark_split {U S : Finset V} (h : S ⊆ U) (v : Option V) :
    (terminalMark S v).length = (terminalMark U v).countP (fun v => decide (v ∈ S)) := by
  cases v with
  | none => rfl
  | some v =>
    by_cases hv : v ∈ S
    · simp [terminalMark, hv, h hv]
    · by_cases hu : v ∈ U <;> simp [terminalMark, hv, hu]

/-- Every mark of the restriction is inherited or comes from an arc within the parent. -/
theorem marks_split {U S : Finset V} (h : S ⊆ U) (R : List V) :
    (marks S R).length = inheritedMarks U S R + newEnds U S R := by
  have harcs (L : List (V × V)) :
      (L.flatMap (insideEnd S)).length =
        (L.flatMap (insideEnd U)).countP (fun v => decide (v ∈ S)) +
        L.countP (fun e => decide (e.1 ∈ U ∧ e.2 ∈ U ∧ ((e.1 ∈ S) ≠ (e.2 ∈ S)))) := by
    induction L with
    | nil => rfl
    | cons e L ih =>
      simp only [List.flatMap_cons, List.length_append, List.countP_append, List.countP_cons,
        decide_eq_true_eq, insideEnd_split h e, ih]
      omega
  simp only [marks, inheritedMarks, newEnds, List.length_append, List.countP_append,
    terminalMark_split h, harcs]
  omega

theorem marks_mem {U : Finset V} {R : List V} {v : V} (hv : v ∈ marks U R) : v ∈ U := by
  unfold marks at hv
  simp only [List.mem_append] at hv
  rcases hv with (hh | hl) | ha
  · exact of_decide_eq_true (List.mem_filter.mp hh).2
  · exact of_decide_eq_true (List.mem_filter.mp hl).2
  · obtain ⟨e, _, he⟩ := List.mem_flatMap.mp ha
    by_cases h₁ : e.1 ∈ U <;> by_cases h₂ : e.2 ∈ U <;> simp_all [insideEnd]

theorem arcMarks_length (U : Finset V) (L : List (V × V)) :
    (L.flatMap (insideEnd U)).length = L.countP (fun e => decide ((e.1 ∈ U) ≠ (e.2 ∈ U))) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [List.flatMap_cons, List.length_append, List.countP_cons, decide_eq_true_eq,
      insideEnd_length, ih]
    omega

theorem marks_eq_two_mul_pieces [Fintype V] (U : Finset V) (R : List V) :
    (marks U R).length = 2 * (pieces U R).length := by
  change _ = 2 * PiecesProof.cnt (fun u => decide (u ∉ U)) R
  cases R with
  | nil => simp [marks, terminalMark, arcs, PiecesProof.cnt]
  | cons u R =>
    rw [PiecesProof.two_mul_cnt_cons]
    have hl : (u :: R).getLast? = some ((u :: R).getLast (List.cons_ne_nil _ _)) :=
      List.getLast?_eq_some_getLast _
    simp only [marks, List.length_append, arcMarks_length, PiecesProof.bdArcs,
      List.head?_cons, hl, terminalMark, Option.toList_some, List.filter_cons,
      List.filter_nil, decide_eq_true_eq]
    split_ifs <;> simp <;> omega

theorem total_marks_eq_two_mul_pieces [Fintype V] (U : Finset V) (R : Fin k → List V) :
    (∑ j, (marks U (R j)).length) = 2 * numPieces R U := by
  simp only [numPieces, marks_eq_two_mul_pieces, Finset.mul_sum]

end DSPP.Logarithmic
