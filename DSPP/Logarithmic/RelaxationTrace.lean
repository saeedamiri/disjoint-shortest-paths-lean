import DSPP.Logarithmic.ArithmeticTrace

namespace DSPP.Logarithmic.Preprocess

open DirectedInput

variable {n : Nat}

private def sumArithmetic (ops : List ArithmeticStep) : Nat :=
  (ops.map ArithmeticStep.bitWork).sum

/-- The successful extension evaluates the candidate even if the old entry wins. -/
def relaxArithmetic (best weight tail : Option Nat) : Option Nat × List ArithmeticStep :=
  match weight, tail with
  | some w, some d =>
    let c := w + d
    (minCost best (some c), .add w d c :: (best.toList.map fun a => .compare a c))
  | _, _ => (best, [])

theorem relaxArithmetic_result (best weight tail : Option Nat) :
    (relaxArithmetic best weight tail).1 = minCost best (extend weight tail) := by
  cases best <;> cases weight <;> cases tail <;> rfl

private def Fits (bound : Nat) (o : Option Nat) : Prop :=
  ∀ a, o = some a → a ≤ bound

private theorem fits_mono {lower upper : Nat} {o : Option Nat} (h : lower ≤ upper)
    (ho : Fits lower o) : Fits upper o := fun a ha => (ho a ha).trans h

private theorem relaxArithmetic_fits {best weight tail : Option Nat} {M r : Nat}
    (hb : Fits ((r + 1) * M) best) (hw : Fits M weight) (hd : Fits (r * M) tail) :
    Fits ((r + 1) * M) (relaxArithmetic best weight tail).1 := by
  rw [relaxArithmetic_result]
  intro a ha
  cases weight with
  | none =>
    apply hb a
    cases best <;> simp [extend, minCost] at ha ⊢ <;> assumption
  | some w =>
    cases tail with
    | none =>
      apply hb a
      cases best <;> simp [extend, minCost] at ha ⊢ <;> assumption
    | some d =>
      have hc : w + d ≤ (r + 1) * M := by
        rw [Nat.succ_mul, Nat.add_comm (r * M) M]
        exact Nat.add_le_add (hw w rfl) (hd d rfl)
      cases best with
      | none =>
        have he : w + d = a := by simpa [extend, minCost] using ha
        exact he ▸ hc
      | some b =>
        have he : min b (w + d) = a := by simpa [extend, minCost] using ha
        rw [← he]
        exact (min_le_right _ _).trans hc

private theorem relaxArithmetic_work {best weight tail : Option Nat} {bits : Nat}
    (hb : ∀ a, best = some a → a.size + 1 ≤ bits)
    (hc : ∀ w d, weight = some w → tail = some d → (w + d).size + 1 ≤ bits) :
    sumArithmetic (relaxArithmetic best weight tail).2 ≤ 2 * bits ^ 2 := by
  cases weight with
  | none => simp [relaxArithmetic, sumArithmetic]
  | some w =>
    cases tail with
    | none => simp [relaxArithmetic, sumArithmetic]
    | some d =>
      have hc' := hc w d rfl rfl
      have hw : w.size + 1 ≤ bits := (Nat.add_le_add_right
        (Nat.size_le_size (Nat.le_add_right w d)) 1).trans hc'
      have hd : d.size + 1 ≤ bits := (Nat.add_le_add_right
        (Nat.size_le_size (Nat.le_add_left d w)) 1).trans hc'
      cases best with
      | none =>
        have h : (ArithmeticStep.add w d (↑(w + d : Nat))).width ≤ bits := by
          simpa only [ArithmeticStep.width, ArithmeticStep.wordSize, Int.natAbs_natCast, max_le_iff]
            using And.intro hw (And.intro hd hc')
        have h' := ArithmeticStep.bitWork_le _ h
        change (ArithmeticStep.add w d (↑(w + d : Nat))).bitWork ≤ _
        omega
      | some b =>
        change ([ArithmeticStep.add w d (↑(w + d : Nat)), .compare b (↑(w + d : Nat))].map
          ArithmeticStep.bitWork).sum ≤ 2 * bits ^ 2
        have hb' := hb b rfl
        apply ArithmeticStep.sum_bitWork_le
        intro op hop
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
        rcases hop with rfl | rfl <;>
          simp only [ArithmeticStep.width, ArithmeticStep.wordSize, Int.natAbs_natCast, max_le_iff] <;> omega

/-- A relaxation row shares its previous row and the running minimum. The
second projection counts the candidate addition and minimum comparison only
when their operands are present. The third counts actual weight lookups. -/
def foldRelaxArithmetic (weight : Weights n) (previous : Row n) (u : Fin n) :
    List (Fin n) → Option Nat → Option Nat × Nat × Nat
  | [], best => (best, 0, 0)
  | v :: vs, best =>
    let here := relaxArithmetic best (weight u v) (previous.get v)
    let rest := foldRelaxArithmetic weight previous u vs here.1
    (rest.1, sumArithmetic here.2 + rest.2.1, rest.2.2 + 1)

theorem foldRelaxArithmetic_result {n : Nat} (weight : Weights n) (previous : Row n)
    (u : Fin n) (vs : List (Fin n)) (best : Option Nat) :
    (foldRelaxArithmetic weight previous u vs best).1 =
      vs.foldl (fun acc v => minCost acc (extend (weight u v) (previous.get v))) best := by
  induction vs generalizing best with
  | nil => rfl
  | cons v vs ih => simp only [foldRelaxArithmetic, ih, relaxArithmetic_result, List.foldl_cons]

theorem foldRelaxArithmetic_reads {n : Nat} (weight : Weights n) (previous : Row n)
    (u : Fin n) (vs : List (Fin n)) (best : Option Nat) :
    (foldRelaxArithmetic weight previous u vs best).2.2 = vs.length := by
  induction vs generalizing best with
  | nil => rfl
  | cons v vs ih => simp only [foldRelaxArithmetic, ih, List.length_cons]

theorem foldRelaxArithmetic_work {n : Nat} (weight : Weights n) (previous : Row n)
    (u : Fin n) (vs : List (Fin n)) (best : Option Nat) {r M bits : Nat}
    (hb : Fits ((r + 1) * M) best) (hw : ∀ v, Fits M (weight u v))
    (hd : ∀ v, Fits (r * M) (previous.get v))
    (hbits : ((r + 1) * M).size + 1 ≤ bits) :
    (foldRelaxArithmetic weight previous u vs best).2.1 ≤ vs.length * (2 * bits ^ 2) := by
  induction vs generalizing best with
  | nil => simp [foldRelaxArithmetic]
  | cons v vs ih =>
    have h := relaxArithmetic_work (best := best) (weight := weight u v) (tail := previous.get v)
      (fun a ha => (Nat.add_le_add_right (Nat.size_le_size (hb a ha)) _).trans hbits)
      (fun w d hwe hdi => by
        have hc : w + d ≤ (r + 1) * M := by
          rw [Nat.succ_mul, Nat.add_comm (r * M) M]
          exact Nat.add_le_add (hw v w hwe) (hd v d hdi)
        exact (Nat.add_le_add_right (Nat.size_le_size hc) _).trans hbits)
    have ht := ih _ (relaxArithmetic_fits hb (hw v) (hd v))
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm (vs.length * _)]
    exact Nat.add_le_add h ht

/-- One row transition, with arithmetic work from each column's actual fold. -/
def roundArithmetic (weight : Weights n) (previous : Row n) : Row n × Nat :=
  let columns := Vector.ofFn fun u =>
    foldRelaxArithmetic weight previous u (List.finRange n) (previous.get u)
  (columns.map Prod.fst, ∑ u : Fin n, (columns.get u).2.1)

theorem roundArithmetic_result (weight : Weights n) (previous : Row n) :
    (roundArithmetic weight previous).1 = step weight previous := by
  ext i
  simp [roundArithmetic, step, foldRelaxArithmetic_result]

/-- Retain each preceding row during the relaxation as in `toTarget`. -/
def targetArithmetic (weight : Weights n) (target : Fin n) : Nat → Row n × Nat
  | 0 => (initial target, 0)
  | r + 1 =>
    let old := targetArithmetic weight target r
    let next := roundArithmetic weight old.1
    (next.1, old.2 + next.2)

theorem targetArithmetic_result (weight : Weights n) (target : Fin n) (r : Nat) :
    (targetArithmetic weight target r).1 = toTarget weight target r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [targetArithmetic, toTarget, roundArithmetic_result, ih]

def distancesArithmetic (weight : Weights n) : Distances n × Nat :=
  let targets := Vector.ofFn fun t => targetArithmetic weight t (n - 1)
  (targets.map Prod.fst, ∑ t : Fin n, (targets.get t).2)

theorem distancesArithmetic_result (weight : Weights n) :
    (distancesArithmetic weight).1 = distances weight := by
  ext i
  simp [distancesArithmetic, distances, targetArithmetic_result]

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] {k : Nat}
variable (B : BinaryWeights E) (src tgt : E → V) (s t : Fin k → V)
variable (index : Vertex V k ≃ Fin n) (arcs : List E) (complete : ∀ e, e ∈ arcs)

include complete in
theorem binaryWeight_fits (u v : Fin n) :
    Fits (2 ^ (B.numeratorBits + B.denominatorBits))
      ((prepareBinary B src tgt s t index arcs).weight u v) := by
  let hw := prepareBinary_represents B src tgt s t index arcs complete
  intro a ha
  have ha' : (prepareBinary B src tgt s t index arcs).weight
      (index (index.symm u)) (index (index.symm v)) = some a := by simpa using ha
  obtain ⟨e, he⟩ := hw.weight_some ha'
  obtain ⟨w, hw, hwa⟩ := B.normalized_boundedIntegralWeights src tgt s t _ _ e
  have h : a = w := by exact_mod_cast he.trans hwa
  exact h ▸ hw

include complete in
theorem binaryTargetArithmetic_work (target : Fin n) {r : Nat} (hr : r ≤ n - 1) :
    let c := prepareBinary B src tgt s t index arcs
    let bits := n.size + (B.numeratorBits + B.denominatorBits) + 1
    (targetArithmetic c.weight target r).2 ≤ r * (n * (n * (2 * bits ^ 2))) := by
  dsimp only
  let c := prepareBinary B src tgt s t index arcs
  let b := B.numeratorBits + B.denominatorBits
  let M := 2 ^ b
  let bits := n.size + b + 1
  change (targetArithmetic c.weight target r).2 ≤ r * (n * (n * (2 * bits ^ 2)))
  induction r with
  | zero => simp [targetArithmetic]
  | succ r ih =>
    have hr' : r + 1 ≤ n := by omega
    have hp : ((r + 1) * M).size + 1 ≤ bits := by
      have h := Nat.lt_size_self (r + 1)
      have hh := Nat.size_le_size hr'
      have hb : ((r + 1) * M).size ≤ n.size + b := by
        rw [Nat.size_le, pow_add]
        exact Nat.mul_lt_mul_of_pos_right (h.trans_le (Nat.pow_le_pow_right (by decide) hh))
          (by positivity)
      omega
    have hd (v : Fin n) : Fits (r * M) ((toTarget c.weight target r).get v) := by
      intro a ha
      have ha' : (toTarget c.weight (index (index.symm target)) r).get
          (index (index.symm v)) = some a := by simpa using ha
      exact toTarget_bound (prepareBinary_represents B src tgt s t index arcs complete)
        (B.normalized_boundedIntegralWeights src tgt s t) ha'
    have hround : (roundArithmetic c.weight (toTarget c.weight target r)).2 ≤
        n * (n * (2 * bits ^ 2)) := by
      unfold roundArithmetic
      simp only [Vector.get_ofFn]
      calc
        _ ≤ ∑ _ : Fin n, n * (2 * bits ^ 2) := by
          apply Finset.sum_le_sum
          intro u _
          simpa only [List.length_finRange] using foldRelaxArithmetic_work c.weight
            (toTarget c.weight target r) u (List.finRange n) ((toTarget c.weight target r).get u)
            (fits_mono (Nat.mul_le_mul_right M (Nat.le_succ r)) (hd u))
            (binaryWeight_fits B src tgt s t index arcs complete u) hd hp
        _ = _ := by simp
    rw [targetArithmetic, Nat.succ_mul r]
    simp only [targetArithmetic_result]
    exact Nat.add_le_add (ih (by omega)) hround

include complete in
theorem binaryDistancesArithmetic_work :
    let c := prepareBinary B src tgt s t index arcs
    let bits := n.size + (B.numeratorBits + B.denominatorBits) + 1
    (distancesArithmetic c.weight).2 ≤
      n * ((n - 1) * (n * (n * (2 * bits ^ 2)))) := by
  let bits := n.size + (B.numeratorBits + B.denominatorBits) + 1
  dsimp only [distancesArithmetic]
  calc
    _ ≤ ∑ _ : Fin n, (n - 1) * (n * (n * (2 * bits ^ 2))) := by
      apply Finset.sum_le_sum
      intro target _
      simpa only [Vector.get_ofFn] using binaryTargetArithmetic_work B src tgt s t index arcs
        complete target (show n - 1 ≤ n - 1 from le_rfl)
    _ = _ := by simp [bits]

end DSPP.Logarithmic.Preprocess
