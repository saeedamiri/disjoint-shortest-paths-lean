import DSPP.Logarithmic.RationalSolverWork

namespace DSPP.Logarithmic.BinaryWeights

variable {E : Type*} [Fintype E] (B : BinaryWeights E)

theorem partialDenominatorProduct_le (es : Finset E) :
    (∏ e ∈ es, B.den e) ≤ 2 ^ B.denominatorBits := by
  refine (Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ es) ?_).trans
    B.denominatorProduct_le
  exact fun e _ _ => B.den_pos e

theorem scalingOperands_size (es : Finset E) (e : E) :
    (∏ j ∈ es, B.den j).size ≤ B.denominatorBits + 1 ∧
      (B.denominatorProduct / B.den e).size ≤ B.denominatorBits + 1 ∧
      (B.den e).size ≤ B.denominatorBits ∧
      (B.num e).size ≤ B.numeratorBits ∧
      (B.scaledWeight e).size ≤ B.numeratorBits + B.denominatorBits := by
  refine ⟨?_, ?_, ?_, ?_, B.scaledWeight_size_le e⟩
  · rw [Nat.size_le, pow_succ]
    have h := B.partialDenominatorProduct_le es
    have hp : 0 < 2 ^ B.denominatorBits := by positivity
    omega
  · rw [Nat.size_le, pow_succ]
    have h := (Nat.div_le_self B.denominatorProduct (B.den e)).trans B.denominatorProduct_le
    have hp : 0 < 2 ^ B.denominatorBits := by positivity
    omega
  · exact Finset.single_le_sum (fun j _ => Nat.zero_le ((B.den j).size)) (Finset.mem_univ e)
  · exact Finset.single_le_sum (fun j _ => Nat.zero_le ((B.num j).size)) (Finset.mem_univ e)

end DSPP.Logarithmic.BinaryWeights

namespace DSPP.Logarithmic.Preprocess

open DirectedInput

private theorem size_le_for_multiplier {a q bits : ℕ} (h : a ≤ q * 2 ^ bits) :
    a.size ≤ bits + q.size := by
  rw [Nat.size_le, pow_add, Nat.mul_comm (2 ^ bits)]
  exact h.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self q) (by positivity))

private theorem foldl_add_bound {α : Type*} (f : α → ℕ) (xs : List α) (acc M : ℕ)
    (h : ∀ x ∈ xs, f x ≤ M) :
    xs.foldl (fun a x => a + f x) acc ≤ acc + xs.length * M := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, List.length_cons, Nat.succ_mul]
    have htail := ih (acc + f x) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (List.mem_cons_self ..)
    omega

variable {V E : Type*} {n k : ℕ} [Fintype V] [DecidableEq V] [Fintype E]
variable (B : BinaryWeights E) (src tgt : E → V) (s t : Fin k → V)
variable (index : Vertex V k ≃ Fin n) (arcs : List E) (complete : ∀ e, e ∈ arcs)

include complete in
private theorem binaryDistance_bound (u v : Fin n) {d : ℕ}
    (hd : getDistance (prepareBinary B src tgt s t index arcs).data.table u v = some d) :
    d ≤ (n - 1) * 2 ^ (B.numeratorBits + B.denominatorBits) := by
  let b := prepareBinary B src tgt s t index arcs
  have h' : (toTarget b.weight (index (index.symm v)) (n - 1)).get (index (index.symm u)) =
      some d := by
    simpa only [Equiv.apply_symm_apply, b, prepareBinary, prepare, getDistance, distances,
      Vector.get_ofFn] using hd
  exact toTarget_bound (prepareBinary_represents B src tgt s t index arcs complete)
    (B.normalized_boundedIntegralWeights src tgt s t) h'

include complete in
theorem binaryDistance_size (u v : Fin n) {d : ℕ}
    (hd : getDistance (prepareBinary B src tgt s t index arcs).data.table u v = some d) :
    d.size ≤ B.numeratorBits + B.denominatorBits + (n - 1).size :=
  size_le_for_multiplier (binaryDistance_bound B src tgt s t index arcs complete u v hd)

include complete in
/-- Bound both additions on the actual successful match branch of `dagTest`,
including sums for entries where the equality subsequently returns false. -/
theorem binaryDAG_additions_size (u v a b : Fin n) {w x y : ℕ}
    (hw : (prepareBinary B src tgt s t index arcs).weight u v = some w)
    (hx : getDistance (prepareBinary B src tgt s t index arcs).data.table a u = some x)
    (hy : getDistance (prepareBinary B src tgt s t index arcs).data.table v b = some y) :
    (x + w).size ≤ B.numeratorBits + B.denominatorBits + (2 * (n - 1) + 1).size ∧
      (x + w + y).size ≤ B.numeratorBits + B.denominatorBits + (2 * (n - 1) + 1).size := by
  let M := 2 ^ (B.numeratorBits + B.denominatorBits)
  have hx' : x ≤ (n - 1) * M := binaryDistance_bound B src tgt s t index arcs complete a u hx
  have hy' : y ≤ (n - 1) * M := binaryDistance_bound B src tgt s t index arcs complete v b hy
  let repr := prepareBinary_represents B src tgt s t index arcs complete
  have hw' : (prepareBinary B src tgt s t index arcs).weight (index (index.symm u))
      (index (index.symm v)) = some w := by simpa using hw
  obtain ⟨w', hw', he'⟩ := B.normalized_boundedIntegralWeights src tgt s t _ _
    (repr.weight_some hw').1
  have he : w = w' := by
    obtain ⟨_, h⟩ := repr.weight_some (u := index.symm u) (v := index.symm v) (by simpa using hw)
    exact_mod_cast h.trans he'
  have h₃ : x + w + y ≤ (2 * (n - 1) + 1) * M := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, two_mul]
    change w' ≤ M at hw'
    omega
  exact ⟨size_le_for_multiplier ((Nat.le_add_right _ _).trans h₃), size_le_for_multiplier h₃⟩

include complete in
/-- Every partial sum in the centering fold and each multiplied potential fit
the same magnitude field as the final centered coordinate. -/
theorem binaryCentering_operands_size (v : Vertex V k) (r : ℕ) (j : Fin (pairCount k)) :
    let p := (prepareBinary B src tgt s t index arcs).data
    let a := fun i : Fin (pairCount k) => potential p.table (index (source i)) (index (sink i)) (index v)
    (((List.finRange (pairCount k)).take r).foldl (fun acc i => acc + a i) 0).size ≤
        coordinateBits B n k ∧
      (pairCount k * a j).size ≤ coordinateBits B n k := by
  dsimp only
  let q := 2 * (n - 1)
  let bits := B.numeratorBits + B.denominatorBits
  let p := (prepareBinary B src tgt s t index arcs).data
  let a := fun i : Fin (pairCount k) => potential p.table (index (source i)) (index (sink i)) (index v)
  have h (i : Fin (pairCount k)) : a i ≤ q * 2 ^ bits := by
    let H := (B.integerInput src tgt s t).normalize
    obtain ⟨a', ha', hF⟩ := potential_nat_bound H (B.normalized_boundedIntegralWeights src tgt s t) i v
    have hp := potential_correct (prepareBinary_represents B src tgt s t index arcs complete) i v
    have he : a i = a' := by exact_mod_cast hp.trans hF
    have hn : Fintype.card (Vertex V k) = n := (Fintype.card_congr index).trans (Fintype.card_fin n)
    rw [hn] at ha'
    dsimp only [q]
    rw [he, Nat.mul_assoc]
    exact ha'
  let initialPart := (List.finRange (pairCount k)).take r
  have hprefix : initialPart.length ≤ pairCount k := by simp [initialPart]
  change _ ≤ bits + (pairCount k * q).size ∧ _ ≤ bits + (pairCount k * q).size
  refine ⟨size_le_for_multiplier ?_, size_le_for_multiplier ?_⟩
  · calc
      initialPart.foldl (fun acc i => acc + a i) 0 ≤ initialPart.length * (q * 2 ^ bits) := by
        simpa only [Nat.zero_add] using foldl_add_bound a initialPart 0 _ (fun i _ => h i)
      _ ≤ pairCount k * (q * 2 ^ bits) := Nat.mul_le_mul_right _ hprefix
      _ = _ := (Nat.mul_assoc ..).symm
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (h j)

/-- Bound the actual natural-number key produced by the binary merge-sort comparator. -/
theorem binarySortKey_size (v : Vertex V k) :
    ((binaryTableInput B src tgt s t index arcs complete
      (prepareBinary B src tgt s t index arcs) rfl).rank v).size ≤
        B.numeratorBits + B.denominatorBits + (n * (2 * (n - 1)) + n).size := by
  let _ : NeZero (pairCount k) := ⟨by have := two_le_pairCount k; omega⟩
  let p := (prepareBinary B src tgt s t index arcs).data
  let a := potential p.table (index (source 0)) (index (sink 0)) (index v)
  let bits := B.numeratorBits + B.denominatorBits
  change (a * n + (index v).val).size ≤ bits + _
  apply size_le_for_multiplier
  let H := (B.integerInput src tgt s t).normalize
  obtain ⟨a', ha', hF⟩ := potential_nat_bound H (B.normalized_boundedIntegralWeights src tgt s t) 0 v
  have hp := potential_correct (prepareBinary_represents B src tgt s t index arcs complete) 0 v
  have he : a = a' := by exact_mod_cast hp.trans hF
  have hn : Fintype.card (Vertex V k) = n := (Fintype.card_congr index).trans (Fintype.card_fin n)
  rw [hn] at ha'
  rw [he, Nat.add_mul]
  apply Nat.add_le_add
  · rw [Nat.mul_comm a', Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ha'
  · exact (index v).isLt.le.trans (Nat.le_mul_of_pos_right n (by positivity))

end DSPP.Logarithmic.Preprocess
