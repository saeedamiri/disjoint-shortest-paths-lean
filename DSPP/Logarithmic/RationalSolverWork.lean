import DSPP.Logarithmic.SolverInput
import DSPP.Logarithmic.SolverWork

namespace DSPP.Logarithmic.Preprocess

open DirectedInput

variable {V E : Type*} {n k : ℕ} [Fintype V] [DecidableEq V] [Fintype E]
variable (B : BinaryWeights E) (src tgt : E → V) (s t : Fin k → V)
variable (index : Vertex V k ≃ Fin n) (arcs : List E)
variable (complete : ∀ e, e ∈ arcs)

/-- Process exactly the branches of the solver. On the last branch the charges
include sorting the potential order and reading all original witness paths. -/
def rationalSlots : ℕ :=
  if k = 0 then 1
  else
    let check := 1 + 5 * k ^ 2
    if conflictingTerminals s t then check
    else
      let b := prepareBinary B src tgt s t index arcs
      let before := check + binaryPrepareVisits n k arcs.length
      if b.data.reachable then
        let input := binaryTableInput B src tgt s t index arcs complete b rfl
        let tests := preparedCellTests b.data index
        before + (n + 1) ^ 2 + pairCount k * (n + solverWidth (pairCount k) + 1) +
          normalizedSlots input tests
      else before

def originalExponent (k : ℕ) : ℕ := 54540 * (k * (k + 1).log2)

def originalCoefficient (k : ℕ) : ℕ :=
  60 * slotCoefficient (pairCount k) ^ 9 * (2 * pairCount k + 1) ^ originalExponent k

theorem normalizedSlots_original_le {G : Instance (Vertex V k) (pairCount k)}
    (input : TableInput G) (tests : CellTests (Vertex V k) (pairCount k)) (hk : 0 < k) :
    normalizedSlots input tests ≤ originalCoefficient k *
      (Fintype.card V + 1) ^ originalExponent k := by
  have hl := Nat.mul_le_mul_left 27270 (pairCount_log_bound hk)
  have hExp : 27270 * (pairCount k * (pairCount k + 1).log2) ≤ originalExponent k := by
    simpa only [originalExponent, ← Nat.mul_assoc] using hl
  unfold originalCoefficient
  rw [Nat.mul_assoc (60 * slotCoefficient (pairCount k) ^ 9), ← mul_pow]
  refine (normalizedSlots_le input tests).trans (Nat.mul_le_mul_left _ ?_)
  have hb : Fintype.card (Vertex V k) + 1 ≤ (2 * pairCount k + 1) * (Fintype.card V + 1) := by
    rw [card_vertex, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    omega
  exact (Nat.pow_le_pow_right (Nat.succ_pos _) hExp).trans (Nat.pow_le_pow_left hb _)

theorem rationalSlots_le :
    rationalSlots B src tgt s t index arcs complete ≤
      1 + 5 * k ^ 2 + binaryPrepareVisits n k arcs.length +
        (n + 1) ^ 2 + pairCount k * (n + solverWidth (pairCount k) + 1) +
        originalCoefficient k * (Fintype.card V + 1) ^ originalExponent k := by
  unfold rationalSlots
  split
  · omega
  · rename_i hk
    dsimp only
    split
    · omega
    · split
      · gcongr
        exact normalizedSlots_original_le _ _ (Nat.pos_of_ne_zero hk)
      · omega

def coordinateBits (B : BinaryWeights E) (n k : ℕ) : ℕ :=
  B.numeratorBits + B.denominatorBits + (pairCount k * (2 * (n - 1))).size

include complete in
theorem rational_coordinate_size (v : Vertex V k) (j : Fin (pairCount k)) :
    ((prepareBinary B src tgt s t index arcs).data.coordinate (index v) j).natAbs.size ≤
      coordinateBits B n k := by
  obtain ⟨z, hsize, hz⟩ := B.normalized_centered_bits src tgt s t v j
  have heq : (prepareBinary B src tgt s t index arcs).data.coordinate (index v) j = z := by
    exact_mod_cast (prepareBinary_coordinate B src tgt s t index arcs complete v j).trans hz
  rw [heq]
  have hn : Fintype.card (Vertex V k) = n := (Fintype.card_congr index).trans (Fintype.card_fin n)
  simpa [coordinateBits, hn] using hsize

include complete in
theorem rational_deviation_size (center : Fin (pairCount k) → Vertex V k)
    (v : Vertex V k) (j : Fin (pairCount k)) :
    ((prepareBinary B src tgt s t index arcs).data.deviation
      (index ∘ center) (index v) j).natAbs.size ≤ coordinateBits B n k + 1 := by
  let p := (prepareBinary B src tgt s t index arcs).data
  let a := p.coordinate (index v) j
  let b := p.coordinate (index (center j)) j
  have ha := Nat.size_le.mp (rational_coordinate_size B src tgt s t index arcs complete v j)
  have hb := Nat.size_le.mp (rational_coordinate_size B src tgt s t index arcs complete (center j) j)
  change (|a - b| : ℤ).natAbs.size ≤ _
  rw [Int.natAbs_abs, Nat.size_le, pow_succ]
  exact (Int.natAbs_sub_le a b).trans_lt ((Nat.add_lt_add ha hb).trans_eq (by omega))

include complete in
/-- A potential is the sum of two capped distance terms. -/
theorem rational_potential_size (v : Vertex V k) (j : Fin (pairCount k)) :
    (potential (prepareBinary B src tgt s t index arcs).data.table
      (index (source j)) (index (sink j)) (index v)).size ≤
      B.numeratorBits + B.denominatorBits + (2 * (n - 1)).size := by
  let H := (B.integerInput src tgt s t).normalize
  let bits := B.numeratorBits + B.denominatorBits
  let prepared := prepareBinary B src tgt s t index arcs
  obtain ⟨a, ha, hF⟩ := potential_nat_bound H (B.normalized_boundedIntegralWeights src tgt s t) j v
  have hp := potential_correct (prepareBinary_represents B src tgt s t index arcs complete) j v
  have he : potential prepared.data.table (index (source j)) (index (sink j)) (index v) = a := by
    exact_mod_cast hp.trans hF
  have hn : Fintype.card (Vertex V k) = n := (Fintype.card_congr index).trans (Fintype.card_fin n)
  rw [hn] at ha
  change (potential prepared.data.table (index (source j)) (index (sink j)) (index v)).size ≤
    bits + (2 * (n - 1)).size
  rw [he, Nat.size_le, pow_add]
  calc
    a ≤ 2 * ((n - 1) * 2 ^ bits) := ha
    _ = (2 * (n - 1)) * 2 ^ bits := by ring
    _ < 2 ^ (2 * (n - 1)).size * 2 ^ bits :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (by positivity)
    _ = _ := Nat.mul_comm _ _

include complete in
/-- Candidate additions use one more bounded arc than the previous round, even
when this candidate is not retained in the minimum. -/
theorem rational_candidate_size (u v target : Vertex V k) {r d a : ℕ}
    (ha : (prepareBinary B src tgt s t index arcs).weight (index u) (index v) = some a)
    (hd : (toTarget (prepareBinary B src tgt s t index arcs).weight (index target) r).get
      (index v) = some d) :
    (a + d).size ≤ (r + 1).size + (B.numeratorBits + B.denominatorBits) := by
  let bits := B.numeratorBits + B.denominatorBits
  let repr := prepareBinary_represents B src tgt s t index arcs complete
  have hw := B.normalized_boundedIntegralWeights src tgt s t
  obtain ⟨a', ha', hcast⟩ := hw u v (repr.weight_some ha).1
  have he : a = a' := by exact_mod_cast (repr.weight_some ha).2.trans hcast
  have hd' := toTarget_bound repr hw hd
  rw [Nat.size_le, pow_add]
  calc
    a + d ≤ 2 ^ bits + r * 2 ^ bits := Nat.add_le_add (he.symm ▸ ha') hd'
    _ = (r + 1) * 2 ^ bits := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (by positivity)


/-- The positive-weight multigraph theorem with a counted table search. The size
bounds apply to the supplied positive binary integer weights and to the actual
centered data; Bellman–Ford intermediate bounds are in `prepareBinary_round_bits`. -/
theorem rationalDSPP :
    ((solveRational B src tgt s t index arcs complete).isSome = true ↔
      (B.input src tgt s t).HasSolution) ∧
    (∀ P, solveRational B src tgt s t index arcs complete = some P →
      (B.input src tgt s t).graph.IsVertexSolution s t P) ∧
    rationalSlots B src tgt s t index arcs complete ≤
      1 + 5 * k ^ 2 + binaryPrepareVisits n k arcs.length +
        (n + 1) ^ 2 + pairCount k * (n + solverWidth (pairCount k) + 1) +
        originalCoefficient k * (Fintype.card V + 1) ^ originalExponent k :=
  ⟨solveRational_correct B src tgt s t index arcs complete,
    fun _ => solveRational_sound B src tgt s t index arcs complete,
    rationalSlots_le B src tgt s t index arcs complete⟩

end DSPP.Logarithmic.Preprocess
