import DSPP.Logarithmic.RationalPrecision

namespace DSPP.Logarithmic.Preprocess

open DirectedInput

/-- Charge binary fields by their actual size, including a sign bit that also
represents zero. Comparisons, additions and subtractions use linear bit work.
The multiplication and quotient instructions use schoolbook quadratic work. -/
inductive ArithmeticStep where
  | compare (left right : ℤ)
  | add (left right result : ℤ)
  | subtract (left right result : ℤ)
  | multiply (left right result : ℤ)
  | divide (left right result : ℤ)

namespace ArithmeticStep

def wordSize (z : ℤ) : ℕ := z.natAbs.size + 1

def width : ArithmeticStep → ℕ
  | compare a b => max (wordSize a) (wordSize b)
  | add a b c | subtract a b c | multiply a b c | divide a b c =>
    max (wordSize a) (max (wordSize b) (wordSize c))

def bitWork (op : ArithmeticStep) : ℕ :=
  match op with
  | multiply .. | divide .. => op.width ^ 2
  | compare .. | add .. | subtract .. => op.width

theorem bitWork_le (op : ArithmeticStep) {bits : ℕ} (h : op.width ≤ bits) :
    op.bitWork ≤ bits ^ 2 := by
  cases op with
  | multiply | divide => exact Nat.pow_le_pow_left h _
  | compare | add | subtract =>
    apply h.trans
    rw [pow_two]
    cases bits with
    | zero => decide
    | succ b => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem sum_bitWork_le (ops : List ArithmeticStep) {bits : ℕ}
    (h : ∀ step ∈ ops, step.width ≤ bits) :
    (ops.map bitWork).sum ≤ ops.length * bits ^ 2 := by
  induction ops with
  | nil => simp
  | cons op ops ih =>
    simpa only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm] using
      Nat.add_le_add (bitWork_le op (h op (by simp))) (ih (fun s hs => h s (by simp [hs])))

end ArithmeticStep

variable {n k : ℕ}

/-- Preserve the DAG test's match and left-associated additions. -/
def dagArithmetic (weight : Weights n) (table : Distances n) (s t u v : Fin n) :
    Bool × List ArithmeticStep :=
  match weight u v, getDistance table s u, getDistance table v t, getDistance table s t with
  | some w, some a, some b, some d =>
    let first := a + w
    let result := first + b
    (result == d, [.add a w first, .add first b result, .compare result d])
  | _, _, _, _ => (false, [])

theorem dagArithmetic_result (weight : Weights n) (table : Distances n) (s t u v : Fin n) :
    (dagArithmetic weight table s t u v).1 = dagTest weight table s t u v := by
  unfold dagArithmetic dagTest
  cases weight u v <;> cases getDistance table s u <;> cases getDistance table v t <;>
    cases getDistance table s t <;> rfl

def potentialArithmetic (table : Distances n) (s t u : Fin n) : ℕ × List ArithmeticStep :=
  let d := (getDistance table s t).getD 0
  let a := (getDistance table s u).getD d
  let b := (getDistance table u t).getD d
  let lo := min a d
  let hi := d - b
  let total := lo + hi
  (total, [.compare a d, .subtract d b hi, .add lo hi total])

theorem potentialArithmetic_result (table : Distances n) (s t u : Fin n) :
    (potentialArithmetic table s t u).1 = potential table s t u := rfl

private def foldArithmetic {α : Type*} (f : α → ℕ) (combine : ℕ → ℕ → ℕ)
    (instruction : ℤ → ℤ → ℤ → ArithmeticStep) :
    List α → ℕ → ℕ × List ArithmeticStep
  | [], acc => (acc, [])
  | i :: is, acc =>
    let z := combine acc (f i)
    let rest := foldArithmetic f combine instruction is z
    (rest.1, instruction acc (f i) z :: rest.2)

private theorem foldArithmetic_result {α : Type*} (f : α → ℕ) (combine : ℕ → ℕ → ℕ)
    (instruction : ℤ → ℤ → ℤ → ArithmeticStep) (xs : List α) (a : ℕ) :
    (foldArithmetic f combine instruction xs a).1 = xs.foldl (fun acc i => combine acc (f i)) a := by
  induction xs generalizing a with
  | nil => rfl
  | cons i is ih => exact ih (combine a (f i))

private theorem foldArithmetic_length {α : Type*} (f : α → ℕ) (combine : ℕ → ℕ → ℕ)
    (instruction : ℤ → ℤ → ℤ → ArithmeticStep) (xs : List α) (a : ℕ) :
    (foldArithmetic f combine instruction xs a).2.length = xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons i is ih => simp only [foldArithmetic, List.length_cons, ih]

private theorem foldArithmetic_operands {α : Type*} (f : α → ℕ) (combine : ℕ → ℕ → ℕ)
    (instruction : ℤ → ℤ → ℤ → ArithmeticStep) (xs : List α) (a : ℕ)
    {op : ArithmeticStep} (h : op ∈ (foldArithmetic f combine instruction xs a).2) :
    ∃ l i r, xs = l ++ i :: r ∧
      op = instruction (l.foldl (fun acc j => combine acc (f j)) a : ℕ) (f i)
        ((l ++ [i]).foldl (fun acc j => combine acc (f j)) a : ℕ) := by
  induction xs generalizing a with
  | nil => simp [foldArithmetic] at h
  | cons i is ih =>
    simp only [foldArithmetic, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨[], i, is, rfl, rfl⟩
    · obtain ⟨l, j, r, hl, hop⟩ := ih _ h
      refine ⟨i :: l, j, r, by simp [hl], ?_⟩
      simpa only [List.cons_append, List.foldl_cons] using hop

/-- Replay the three passes of the centering loop with a shared sum. -/
def centeredArithmetic (table : Distances n) (s t : Fin k → Fin n) (v : Fin n) :
    Vector ℤ k × List ArithmeticStep :=
  let ps := Vector.ofFn fun i => potentialArithmetic table (s i) (t i) v
  let pairs := List.finRange k
  let total := foldArithmetic (fun i => (ps.get i).1) (· + ·) .add pairs 0
  let scaled (i : Fin k) := k * (ps.get i).1
  let difference (i : Fin k) : ℤ := (scaled i : ℤ) - total.1
  (Vector.ofFn difference, (pairs.flatMap fun i => (ps.get i).2) ++ total.2 ++ pairs.flatMap fun i =>
    [.multiply k (ps.get i).1 (scaled i), .subtract (scaled i) total.1 (difference i)])

theorem centeredArithmetic_result (table : Distances n) (s t : Fin k → Fin n) (v : Fin n) :
    (centeredArithmetic table s t v).1 = centeredRow table s t v := by
  simp [centeredArithmetic, centeredRow, foldArithmetic_result, potentialArithmetic_result]

def sortKeyArithmetic (table : Distances n) (s t u : Fin n) : ℕ × List ArithmeticStep :=
  let p := potentialArithmetic table s t u
  let product := p.1 * n
  let key := product + u.val
  (key, p.2 ++ [.multiply p.1 n product, .add product u.val key])

theorem sortKeyArithmetic_result (table : Distances n) (s t u : Fin n) :
    (sortKeyArithmetic table s t u).1 = potential table s t u * n + u.val := rfl

/-- The two arithmetic operations used to flatten an arc-array address. -/
def arcIndexArithmetic (u v : Fin n) : ℕ × List ArithmeticStep :=
  let base := n * u.val
  let address := v.val + base
  (address, [.multiply n u.val base, .add v.val base address])

theorem arcIndexArithmetic_result (u v : Fin n) :
    (arcIndexArithmetic u v).1 = (finProdFinEquiv (u, v)).val := rfl

theorem arcIndexArithmetic_bitWork (u v : Fin n) :
    ((arcIndexArithmetic u v).2.map ArithmeticStep.bitWork).sum ≤ 2 * ((n * n).size + 1) ^ 2 := by
  have hn : n ≤ n * n := Nat.le_mul_of_pos_right _ u.pos
  have ha : v.val + n * u.val ≤ n * n := (finProdFinEquiv (u, v)).isLt.le
  have hb : n * u.val ≤ n * n := (Nat.le_add_left _ _).trans ha
  have hus := Nat.size_le_size (u.isLt.le.trans hn)
  have hvs := Nat.size_le_size (v.isLt.le.trans hn)
  have hns := Nat.size_le_size hn
  have hab := Nat.size_le_size ha
  have hbs := Nat.size_le_size hb
  change ([ArithmeticStep.multiply _ _ _, ArithmeticStep.add _ _ _].map
    ArithmeticStep.bitWork).sum ≤ _
  apply ArithmeticStep.sum_bitWork_le
  intro op h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;>
    simp only [ArithmeticStep.width, ArithmeticStep.wordSize, Int.natAbs_natCast, max_le_iff] <;> omega

def scaleArithmetic {E : Type*} (B : BinaryWeights E) (denom : ℕ) (e : Arc E k) :
    ℕ × List ArithmeticStep :=
  match e with
  | .inl e =>
    let q := denom / B.den e
    let product := B.num e * q
    (product, [.divide denom (B.den e) q, .multiply (B.num e) q product])
  | .inr _ => (1, [])

theorem scaleArithmetic_result {E : Type*} (B : BinaryWeights E) (denom : ℕ) (e : Arc E k) :
    (scaleArithmetic B denom e).1 = augmentedNatWeight B denom e := by
  cases e <;> rfl

def denominatorArithmetic {m : ℕ} (B : BinaryWeights (Fin m)) : ℕ × List ArithmeticStep :=
  foldArithmetic B.den (· * ·) .multiply (List.finRange m) 1

private theorem foldl_mul_eq_prod {α : Type*} (f : α → ℕ) (l : List α) (a : ℕ) :
    l.foldl (fun u i => u * f i) a = a * (l.map f).prod := by
  induction l generalizing a with
  | nil => simp
  | cons i is ih => simp [ih, Nat.mul_assoc]

theorem denominatorArithmetic_result {m : ℕ} (B : BinaryWeights (Fin m)) :
    (denominatorArithmetic B).1 = B.denominatorProduct := by
  simp only [denominatorArithmetic, foldArithmetic_result, foldl_mul_eq_prod, Nat.one_mul,
    ← List.ofFn_eq_map, List.prod_ofFn, BinaryWeights.denominatorProduct]

theorem denominatorArithmetic_bitWork {m : ℕ} (B : BinaryWeights (Fin m)) :
    ((denominatorArithmetic B).2.map ArithmeticStep.bitWork).sum ≤
      m * (B.denominatorBits + 2) ^ 2 := by
  have hlen : (denominatorArithmetic B).2.length = m := by
    simp only [denominatorArithmetic, foldArithmetic_length, List.length_finRange]
  refine (ArithmeticStep.sum_bitWork_le _ ?_).trans
    (Nat.mul_le_mul_right _ hlen.le)
  intro op hop
  obtain ⟨l, i, r, hl, rfl⟩ := foldArithmetic_operands B.den (· * ·) .multiply
    (List.finRange m) 1 hop
  have hd := List.nodup_finRange m
  rw [hl] at hd
  change (l ++ ([i] ++ r)).Nodup at hd
  rw [← List.append_assoc] at hd
  have h₁ : ((l.map B.den).prod).size ≤ B.denominatorBits + 1 := by
    rw [← List.prod_toFinset B.den (List.Nodup.of_append_left (List.Nodup.of_append_left hd))]
    exact (B.scalingOperands_size l.toFinset i).1
  have h₂ : (((l ++ [i]).map B.den).prod).size ≤ B.denominatorBits + 1 := by
    rw [← List.prod_toFinset B.den (List.Nodup.of_append_left hd)]
    exact (B.scalingOperands_size (l ++ [i]).toFinset i).1
  have h₃ := (B.scalingOperands_size l.toFinset i).2.2.1
  simp only [foldl_mul_eq_prod, Nat.one_mul, ArithmeticStep.width, ArithmeticStep.wordSize,
    Int.natAbs_natCast, max_le_iff]
  omega

theorem scaleArithmetic_bitWork {E : Type*} [Fintype E] (B : BinaryWeights E) (e : Arc E k) :
    ((scaleArithmetic B B.denominatorProduct e).2.map ArithmeticStep.bitWork).sum ≤
      2 * (B.numeratorBits + B.denominatorBits + 2) ^ 2 := by
  cases e with
  | inl e =>
    change ([ArithmeticStep.divide _ _ _, ArithmeticStep.multiply _ _ _].map
      ArithmeticStep.bitWork).sum ≤ _
    apply ArithmeticStep.sum_bitWork_le
    intro op h
    obtain ⟨hd, hq, hd', hn, hw⟩ := B.scalingOperands_size Finset.univ e
    change B.denominatorProduct.size ≤ _ at hd
    change (B.num e * (B.denominatorProduct / B.den e)).size ≤ _ at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;>
      simp only [ArithmeticStep.width, ArithmeticStep.wordSize, Int.natAbs_natCast, max_le_iff] <;>
      omega
  | inr e => simp [scaleArithmetic]

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
variable (B : BinaryWeights E) (src tgt : E → V) (s t : Fin k → V)
variable (index : Vertex V k ≃ Fin n) (arcs : List E) (complete : ∀ e, e ∈ arcs)

include complete in
theorem binaryDAG_bitWork (u v a b : Fin n) :
    let c := prepareBinary B src tgt s t index arcs
    ((dagArithmetic c.weight c.data.table a b u v).2.map ArithmeticStep.bitWork).sum ≤
      3 * (B.numeratorBits + B.denominatorBits + (2 * (n - 1) + 1).size + 1) ^ 2 := by
  let c := prepareBinary B src tgt s t index arcs
  let bits := B.numeratorBits + B.denominatorBits + (2 * (n - 1) + 1).size
  change ((dagArithmetic c.weight c.data.table a b u v).2.map ArithmeticStep.bitWork).sum ≤
    3 * (bits + 1) ^ 2
  unfold dagArithmetic
  split
  · rename_i w x y d hw hx hy hd
    have h := binaryDAG_additions_size B src tgt s t index arcs complete u v a b hw hx hy
    have hcut : (n - 1).size ≤ (2 * (n - 1) + 1).size := Nat.size_le_size (by omega)
    have hd' := binaryDistance_size B src tgt s t index arcs complete a b hd
    have hx' : x.size ≤ bits := (Nat.size_le_size (Nat.le_add_right x w)).trans h.1
    have hw' : w.size ≤ bits := (Nat.size_le_size (Nat.le_add_left w x)).trans h.1
    have hy' : y.size ≤ bits := (Nat.size_le_size (Nat.le_add_left y (x + w))).trans h.2
    apply ArithmeticStep.sum_bitWork_le
    intro op hop
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    obtain h₁ | h₂ | h₃ := hop <;> subst op <;>
      simp only [ArithmeticStep.width, ArithmeticStep.wordSize, Int.natAbs_natCast, max_le_iff] <;>
      dsimp only [bits] at * <;> omega
  · simp

theorem binarySortKeyArithmetic_result (v : Vertex V k) :
    let p := (prepareBinary B src tgt s t index arcs).data
    let j : Fin (pairCount k) := ⟨0, by have := two_le_pairCount k; omega⟩
    (sortKeyArithmetic p.table (index (source j)) (index (sink j)) (index v)).1 =
      (binaryTableInput B src tgt s t index arcs complete (prepareBinary B src tgt s t index arcs) rfl).rank v := by
  dsimp only
  rw [sortKeyArithmetic_result]
  rfl

private theorem size_getD {o : Option ℕ} {a L : ℕ} (ha : a.size ≤ L)
    (ho : ∀ b, o = some b → b.size ≤ L) : (o.getD a).size ≤ L := by
  cases o with
  | none => exact ha
  | some b => exact ho b rfl

private theorem potentialArithmetic_width (table : Distances n) (s t u : Fin n) (L : ℕ)
    (h : ∀ a b d, getDistance table a b = some d → d.size ≤ L) :
    ∀ op ∈ (potentialArithmetic table s t u).2, op.width ≤ L + 2 := by
  let d := (getDistance table s t).getD 0
  let a := (getDistance table s u).getD d
  let b := (getDistance table u t).getD d
  let lo := min a d
  let hi := d - b
  let total := lo + hi
  have hd : d.size ≤ L := size_getD (by simp) (h s t)
  have ha : a.size ≤ L := size_getD hd (h s u)
  have hb : b.size ≤ L := size_getD hd (h u t)
  have hlo : lo.size ≤ L := (Nat.size_le_size (min_le_right a d)).trans hd
  have hhi : hi.size ≤ L := (Nat.size_le_size (Nat.sub_le d b)).trans hd
  have htotal : total.size ≤ L + 1 := by
    rw [Nat.size_le, pow_succ, Nat.mul_two]
    exact Nat.add_lt_add (Nat.size_le.mp hlo) (Nat.size_le.mp hhi)
  intro op hop
  change op ∈ [ArithmeticStep.compare a d, .subtract d b hi, .add lo hi total] at hop
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  obtain rfl | rfl | rfl := hop <;>
    simp only [ArithmeticStep.width, ArithmeticStep.wordSize, Int.natAbs_natCast, max_le_iff] <;> omega

include complete in
theorem binaryPotentialArithmetic_work (u a b : Fin n) :
    let c := prepareBinary B src tgt s t index arcs
    ((potentialArithmetic c.data.table a b u).2.map ArithmeticStep.bitWork).sum ≤
      3 * (B.numeratorBits + B.denominatorBits + (n - 1).size + 2) ^ 2 := by
  dsimp only
  apply ArithmeticStep.sum_bitWork_le
  apply potentialArithmetic_width
  exact binaryDistance_size B src tgt s t index arcs complete

include complete in
theorem binarySortKeyArithmetic_width (v : Vertex V k) :
    let p := (prepareBinary B src tgt s t index arcs).data
    let j : Fin (pairCount k) := ⟨0, by have := two_le_pairCount k; omega⟩
    let r := sortKeyArithmetic p.table (index (source j)) (index (sink j)) (index v)
    ∀ op ∈ r.2, op.width ≤ B.numeratorBits + B.denominatorBits +
      (n * (2 * (n - 1)) + n).size + n.size + 2 := by
  dsimp only
  let j : Fin (pairCount k) := ⟨0, by have := two_le_pairCount k; omega⟩
  let p := (prepareBinary B src tgt s t index arcs).data
  let q := potential p.table (index (source j)) (index (sink j)) (index v)
  let m := n * (2 * (n - 1)) + n
  let bits := B.numeratorBits + B.denominatorBits + m.size
  have hkey : (q * n + (index v).val).size ≤ bits :=
    binarySortKey_size B src tgt s t index arcs complete v
  have hq : q ≤ q * n := Nat.le_mul_of_pos_right _ (index v).pos
  have hprod := (Nat.size_le_size (Nat.le_add_right (q * n) (index v).val)).trans hkey
  have hu := Nat.size_le_size (index v).isLt.le
  have hq' := (Nat.size_le_size hq).trans hprod
  have hm : (n - 1).size ≤ m.size := Nat.size_le_size
    ((Nat.sub_le n 1).trans (Nat.le_add_left _ _))
  intro op hop
  change op.width ≤ bits + n.size + 2
  change op ∈ (potentialArithmetic p.table (index (source j)) (index (sink j)) (index v)).2 ++
      [ArithmeticStep.multiply q n (↑(q * n : ℕ)),
        .add (↑(q * n : ℕ)) (index v).val (↑(q * n + (index v).val : ℕ))] at hop
  rcases List.mem_append.mp hop with h | h
  · have hc := potentialArithmetic_width p.table (index (source j)) (index (sink j)) (index v) _
      (binaryDistance_size B src tgt s t index arcs complete) op h
    dsimp only [bits] at *
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;>
      simp only [ArithmeticStep.width, ArithmeticStep.wordSize, Int.natAbs_natCast, max_le_iff] <;>
      dsimp only [bits] at * <;> omega

include complete in
theorem binaryCenteredArithmetic_width (v : Vertex V k) :
    let c := prepareBinary B src tgt s t index arcs
    let row := centeredArithmetic c.data.table (index ∘ source) (index ∘ sink) (index v)
    ∀ op ∈ row.2, op.width ≤
      max (B.numeratorBits + B.denominatorBits + (n - 1).size)
        (coordinateBits B n k + (pairCount k).size) + 2 := by
  dsimp only
  let c := prepareBinary B src tgt s t index arcs
  let a := fun i : Fin (pairCount k) =>
    potential c.data.table (index (source i)) (index (sink i)) (index v)
  let pairs := List.finRange (pairCount k)
  let total := pairs.foldl (fun acc i => acc + a i) 0
  let coord := coordinateBits B n k
  let dBits := B.numeratorBits + B.denominatorBits + (n - 1).size
  let L := max dBits (coord + (pairCount k).size)
  have hp (i : Fin (pairCount k)) : (pairCount k * a i).size ≤ coord :=
    (binaryCentering_operands_size B src tgt s t index arcs complete v 0 i).2
  have hpair := two_le_pairCount k
  have ha (i : Fin (pairCount k)) : (a i).size ≤ coord :=
    (Nat.size_le_size (Nat.le_mul_of_pos_left _ (by omega))).trans (hp i)
  let j : Fin (pairCount k) := ⟨0, by omega⟩
  have hprefix (l r : List (Fin (pairCount k))) (h : pairs = l ++ r) :
      (l.foldl (fun acc i => acc + a i) 0).size ≤ coord := by
    have h' := (binaryCentering_operands_size B src tgt s t index arcs complete v l.length j).1
    change ((pairs.take l.length).foldl (fun acc i => acc + a i) 0).size ≤ coord at h'
    rwa [h, List.take_left] at h'
  have ht : total.size ≤ coord := hprefix pairs [] (by simp)
  have hL : coord ≤ L := (Nat.le_add_right _ _).trans (le_max_right ..)
  have hL' : (pairCount k).size ≤ L := (Nat.le_add_left _ _).trans (le_max_right ..)
  intro op hop
  change op.width ≤ L + 2
  simp only [centeredArithmetic, Vector.get_ofFn, potentialArithmetic_result,
    foldArithmetic_result] at hop
  simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at hop
  rcases hop with (hpot | hfold) | hsc
  · obtain ⟨i, hi⟩ := hpot
    have h := potentialArithmetic_width c.data.table (index (source i)) (index (sink i)) (index v)
      dBits (binaryDistance_size B src tgt s t index arcs complete) op hi
    exact h.trans (Nat.add_le_add_right (le_max_left ..) _)
  · obtain ⟨l, i, r, hpart, he⟩ := foldArithmetic_operands a (· + ·) .add pairs 0 (op := op) hfold
    subst op
    have hl := hprefix l (i :: r) hpart
    have hr := hprefix (l ++ [i]) r (by simpa [List.append_assoc] using hpart)
    have h := ha i
    simp only [ArithmeticStep.width, ArithmeticStep.wordSize, Int.natAbs_natCast, max_le_iff]
    omega
  · obtain ⟨i, hi⟩ := hsc
    change op ∈ [ArithmeticStep.multiply (pairCount k) (a i) (↑(pairCount k * a i : ℕ)),
        .subtract (↑(pairCount k * a i : ℕ)) total (↑(pairCount k * a i : ℕ) - total)] at hi
    have h₁ := ha i
    have h₂ := hp i
    have h₃ : (↑(pairCount k * a i : ℕ) - (total : ℤ)).natAbs.size ≤ coord + 1 := by
      rw [Nat.size_le, pow_succ, Nat.mul_two]
      exact (Int.natAbs_sub_le ..).trans_lt (Nat.add_lt_add (Nat.size_le.mp h₂) (Nat.size_le.mp ht))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
      simp only [ArithmeticStep.width, ArithmeticStep.wordSize, Int.natAbs_natCast, max_le_iff] <;> omega

theorem centeredArithmetic_length (table : Distances n) (s t : Fin k → Fin n) (v : Fin n) :
    (centeredArithmetic table s t v).2.length = 6 * k := by
  simp only [centeredArithmetic, potentialArithmetic, Vector.get_ofFn, List.length_append,
    foldArithmetic_length, List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
    List.sum_replicate, List.length_finRange]
  change k * 3 + k + k * 2 = 6 * k
  omega

end DSPP.Logarithmic.Preprocess
