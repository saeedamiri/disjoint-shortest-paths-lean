import DSPP.Logarithmic.Hierarchy

namespace DSPP.Logarithmic

/-- A regular mask has at most two threshold choices per coordinate. A vertex supplies each
finite threshold, and `none` supplies the unbounded choice. -/
abbrev BoxIndex (V : Type*) (k : ℕ) := (Fin k → Option V) × (Fin k → Option V)

/-- Zero or an absolute coordinate deviation of an input vertex. -/
abbrev CutIndex (V : Type*) (k : ℕ) := Option (V × Fin k)

abbrev BandIndex (V : Type*) (k : ℕ) :=
  Option (CutIndex V k) × Option (CutIndex V k)

abbrev CodeIndex (k : ℕ) := Equiv.Perm (Fin k) × Fin (2 * k + 1) × Fin (2 * k + 1)

/-- A center, two optional radial boundaries, and a signed-code interval. -/
abbrev CompositeIndex (V : Type*) (k : ℕ) :=
  (Fin k → V) × BandIndex V k × CutIndex V k × CodeIndex k

abbrev CellIndex (V : Type*) (k : ℕ) := BoxIndex V k × Option (CompositeIndex V k)

noncomputable def CutIndex.value {V : Type*} {k : ℕ} (x : V → Fin k → ℝ)
    (c : Fin k → ℝ) : CutIndex V k → ℝ
  | none => 0
  | some (v, j) => |x v j - c j|

def signedIndex {k : ℕ} (i : Fin (2 * k + 1)) : ℤ := (i : ℕ) - (k : ℤ)

/-- Exact comparisons supplied by the preprocessing. The evaluator is executable with any
representation of the input coordinates that decides these comparisons. -/
structure CellTests (V : Type*) (k : ℕ) where
  coordinateLE : Fin k → V → V → Bool
  deviationLE : (Fin k → V) → V → Fin k → CutIndex V k → Bool

namespace CellTests

variable {V : Type*} {k : ℕ}

def Correct (T : CellTests V k) (x : V → Fin k → ℝ) : Prop :=
  (∀ j u v, T.coordinateLE j u v = true ↔ x u j ≤ x v j) ∧
  (∀ c v j r, T.deviationLE c v j r = true ↔
    |x v j - x (c j) j| ≤ r.value x (fun i => x (c i) i))

@[inline] def inBoxOn (T : CellTests V k) (D : BoxIndex V k) (v : V)
    (coordinates : List (Fin k)) : Bool :=
  coordinates.all fun j => (D.1 j).elim true (fun a => T.coordinateLE j a v) &&
    (D.2 j).elim true (fun b => T.coordinateLE j v b)

def inBox (T : CellTests V k) (D : BoxIndex V k) (v : V) : Bool :=
  T.inBoxOn D v (List.finRange k)

@[inline] def withinRadiusOn (T : CellTests V k) (c : Fin k → V)
    (r : CutIndex V k) (v : V) (coordinates : List (Fin k)) : Bool :=
  coordinates.all fun j => T.deviationLE c v j r

def withinRadius (T : CellTests V k) (c : Fin k → V) (r : CutIndex V k) (v : V) : Bool :=
  T.withinRadiusOn c r v (List.finRange k)

@[inline] def firstOutsideOn (T : CellTests V k) (c : Fin k → V) (r : CutIndex V k)
    (σ : Equiv.Perm (Fin k)) (v : V) (coordinates : List (Fin k)) : Option (Fin k) :=
  coordinates.find? fun i => !(T.deviationLE c v (σ.symm i) r)

def firstOutside (T : CellTests V k) (c : Fin k → V) (r : CutIndex V k)
    (σ : Equiv.Perm (Fin k)) (v : V) : Option (Fin k) :=
  T.firstOutsideOn c r σ v (List.finRange k)

@[inline] private def signedCodeOn (T : CellTests V k) (c : Fin k → V) (r : CutIndex V k)
    (σ : Equiv.Perm (Fin k)) (v : V) (coordinates : List (Fin k)) : ℤ :=
  match T.firstOutsideOn c r σ v coordinates with
  | none => 0
  | some i =>
    let j := σ.symm i
    let w : ℤ := (k : ℤ) - (i : ℕ)
    if T.coordinateLE j (c j) v then w else -w

def signedCode (T : CellTests V k) (c : Fin k → V) (r : CutIndex V k)
    (σ : Equiv.Perm (Fin k)) (v : V) : ℤ :=
  T.signedCodeOn c r σ v (List.finRange k)

theorem signedCode_eq (T : CellTests V k) (c : Fin k → V) (r : CutIndex V k)
    (σ : Equiv.Perm (Fin k)) (v : V) :
    T.signedCode c r σ v = match T.firstOutside c r σ v with
      | none => 0
      | some i =>
        let j := σ.symm i
        let w : ℤ := (k : ℤ) - (i : ℕ)
        if T.coordinateLE j (c j) v then w else -w := rfl

/-- Share the coordinate range across all scans reached by a membership test. -/
def test (T : CellTests V k) (D : CellIndex V k) (v : V) : Bool :=
  let coordinates := List.finRange k
  T.inBoxOn D.1 v coordinates && D.2.elim true fun (c, (lo, hi), r, σ, p, q) =>
    !(lo.elim false (fun a => T.withinRadiusOn c a v coordinates)) &&
      hi.elim true (fun b => T.withinRadiusOn c b v coordinates) &&
      let s := T.signedCodeOn c r σ v coordinates
      decide (signedIndex p ≤ s ∧ s ≤ signedIndex q)

theorem test_eq (T : CellTests V k) (D : CellIndex V k) (v : V) :
    T.test D v = (T.inBox D.1 v && D.2.elim true fun (c, (lo, hi), r, σ, p, q) =>
      !(lo.elim false (fun a => T.withinRadius c a v)) &&
        hi.elim true (fun b => T.withinRadius c b v) &&
        let s := T.signedCode c r σ v
        decide (signedIndex p ≤ s ∧ s ≤ signedIndex q)) := rfl

def mask [Fintype V] (T : CellTests V k) (D : CellIndex V k) : Finset V :=
  Finset.univ.filter fun v => T.test D v

/-- Visit the bounded description domain, form each mask, and discard duplicates and the empty
mask. This construction uses only the supplied input comparisons. -/
def family [Fintype V] [DecidableEq V] (T : CellTests V k) : Finset (Finset V) :=
  ((Finset.univ : Finset (CellIndex V k)).image T.mask).erase ∅

end CellTests

open Classical

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} [NeZero k]

/-- The specification oracle for real coordinates, used to state correctness of the executable
enumerator. -/
def CellTests.ofCoordinates (x : V → Fin k → ℝ) : CellTests V k where
  coordinateLE j u v := decide (x u j ≤ x v j)
  deviationLE c v j r := decide (|x v j - x (c j) j| ≤ r.value x (fun i => x (c i) i))

omit [Fintype V] [DecidableEq V] [NeZero k] in
theorem CellTests.ofCoordinates_correct (x : V → Fin k → ℝ) :
    (CellTests.ofCoordinates x).Correct x := by simp [CellTests.Correct, CellTests.ofCoordinates]

omit [Fintype V] [DecidableEq V] [NeZero k] in
theorem CutIndex.value_nonneg (x : V → Fin k → ℝ) (c : Fin k → ℝ) (d : CutIndex V k) :
    0 ≤ d.value x c := by cases d <;> simp [CutIndex.value]

omit [DecidableEq V] [NeZero k] in
theorem exists_cutIndex (x : V → Fin k → ℝ) (c : Fin k → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ d : CutIndex V k, ∀ v j, |x v j - c j| ≤ d.value x c ↔ |x v j - c j| ≤ r := by
  let S := (Finset.univ : Finset (CutIndex V k)).image (CutIndex.value x c)
  let A := S.filter fun t => t ≤ r
  have hA : A.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨none, Finset.mem_univ _, rfl⟩, hr⟩⟩
  have hm := Finset.mem_filter.mp (Finset.max'_mem A hA)
  obtain ⟨d, _, hd⟩ := Finset.mem_image.mp hm.1
  refine ⟨d, fun v j => ⟨fun h => h.trans (hd ▸ hm.2), fun h => ?_⟩⟩
  rw [hd]
  exact Finset.le_max' A _ (Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨some (v, j), Finset.mem_univ _, rfl⟩, h⟩)

omit [Fintype V] [DecidableEq V] [NeZero k] in
theorem exists_boxIndex (x : V → Fin k → ℝ) {U : Finset V} (hU : Regular x U)
    (hn : U.Nonempty) : ∃ D : BoxIndex V k, ∀ v, v ∈ U ↔
      ∀ j, (D.1 j).elim True (fun a => x a j ≤ x v j) ∧
        (D.2 j).elim True (fun b => x v j ≤ x b j) := by
  obtain ⟨A, hA, hEq⟩ := hU
  have hLo (j : Fin k) : ∃ u ∈ U, ∀ v ∈ U, x u j ≤ x v j := by
    let P := U.image fun v => x v j
    have hp : P.Nonempty := hn.image _
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (Finset.min'_mem P hp)
    exact ⟨u, hu, fun v hv => he ▸ Finset.min'_le P _ (Finset.mem_image_of_mem _ hv)⟩
  have hHi (j : Fin k) : ∃ u ∈ U, ∀ v ∈ U, x v j ≤ x u j := by
    let P := U.image fun v => x v j
    have hp : P.Nonempty := hn.image _
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (Finset.max'_mem P hp)
    exact ⟨u, hu, fun v hv => he ▸ Finset.le_max' P _ (Finset.mem_image_of_mem _ hv)⟩
  choose l hl hlow using hLo
  choose h hh hhigh using hHi
  refine ⟨⟨fun j => some (l j), fun j => some (h j)⟩, fun v => ?_⟩
  constructor
  · intro hv j
    exact ⟨hlow j v hv, hhigh j v hv⟩
  · intro hv
    apply (hEq v).mpr
    intro j
    exact (hA j).out ((hEq _).mp (hl j) j) ((hEq _).mp (hh j) j) (hv j)

omit [NeZero k] in
theorem exists_signedIndex {z : ℤ} (hl : -(k : ℤ) ≤ z) (hr : z ≤ k) :
    ∃ i : Fin (2 * k + 1), signedIndex i = z := by
  let a := (z + (k : ℤ)).toNat
  have ha : (a : ℤ) = z + (k : ℤ) := Int.toNat_of_nonneg (by omega)
  refine ⟨⟨a, by omega⟩, ?_⟩
  change (a : ℤ) - (k : ℤ) = z
  omega

omit [Fintype V] [DecidableEq V] [NeZero k] in
theorem CellTests.inBox_correct {T : CellTests V k} {x : V → Fin k → ℝ} (hT : T.Correct x)
    (D : BoxIndex V k) (v : V) : T.inBox D v = true ↔
      ∀ j, (D.1 j).elim True (fun a => x a j ≤ x v j) ∧
        (D.2 j).elim True (fun b => x v j ≤ x b j) := by
  simp only [CellTests.inBox, CellTests.inBoxOn, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.and_eq_true]
  apply forall_congr'
  intro j
  cases D.1 j <;> cases D.2 j <;> simp [hT.1]

omit [Fintype V] [DecidableEq V] in
theorem CellTests.withinRadius_correct {T : CellTests V k} {x : V → Fin k → ℝ}
    (hT : T.Correct x) (c : Fin k → V) (r : CutIndex V k) (v : V) :
    T.withinRadius c r v = true ↔ radius x (fun j => x (c j) j) v ≤
      r.value x (fun j => x (c j) j) := by
  rw [radius_le_iff]
  simp [CellTests.withinRadius, CellTests.withinRadiusOn, hT.2]

theorem ternary_of_abs (z : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ternary r z = if |z| ≤ r then 0 else if 0 ≤ z then 1 else -1 := by
  by_cases h : |z| ≤ r
  · rw [ite_eq_left h, (ternary_zero_iff hr).mpr h]
  · rw [ite_eq_right h]
    by_cases hz : 0 ≤ z
    · rw [abs_of_nonneg hz, not_le] at h
      rw [ite_eq_left hz, (ternary_eq_one hr).mpr h]
    · rw [abs_of_neg (lt_of_not_ge hz), not_le] at h
      rw [ite_eq_right hz, ternary_eq_neg_one.mpr (by linarith)]

private theorem bool_not_eq_true (b : Bool) : (!b) = true ↔ ¬ b = true := by
  cases b <;> decide

theorem CellTests.signedCode_correct {T : CellTests V k} {x : V → Fin k → ℝ}
    (hT : T.Correct x) (c : Fin k → V) (r : CutIndex V k) (σ : Equiv.Perm (Fin k)) (v : V) :
    T.signedCode c r σ v = cutCode x (fun j => x (c j) j) (r.value x (fun j => x (c j) j)) σ v := by
  let b := fun j => x (c j) j
  let t := r.value x b
  let z := fun j => x v j - b j
  have ht : 0 ≤ t := r.value_nonneg x b
  let active := fun i => !(T.deviationLE c v (σ.symm i) r)
  have hact (i : Fin k) : active i = true ↔ σ.symm i ∈ activeAt z t := by
    rw [mem_activeAt]
    exact (bool_not_eq_true _).trans
      ((hT.2 c v (σ.symm i) r).not.trans (ternary_zero_iff ht).symm.not)
  change (match (List.finRange k).find? active with
    | none => 0
    | some i => if T.coordinateLE (σ.symm i) (c (σ.symm i)) v
        then (k : ℤ) - (i : ℕ) else -((k : ℤ) - (i : ℕ))) = code z t σ
  rw [← Fin.find?_eq_find?_finRange]
  split
  · rename_i he
    have hn : ¬ (activeAt z t).Nonempty := by
      rintro ⟨j, hj⟩
      have hj' : active (σ j) = true := (hact (σ j)).mpr (by simpa using hj)
      have hx : ∃ i, active i := ⟨σ j, hj'⟩
      rw [Fin.find?_eq_some_find_of_exists hx] at he
      contradiction
    simp [code, hn]
  · rename_i i he
    have hi : i ∈ Fin.find? active := by rw [he]; simp
    obtain ⟨hyes, hbefore⟩ := Fin.mem_find?_iff.mp hi
    let j := σ.symm i
    have hfirst : IsFirst σ (activeAt z t) j := by
      refine ⟨(hact i).mp hyes, fun u hu => le_of_not_gt fun hlt => ?_⟩
      have hlt' : σ u < i := by simpa [j] using hlt
      exact hbefore (σ u) hlt' ((hact (σ u)).mpr (by simpa using hu))
    have habs : ¬ |z j| ≤ t := (mem_activeAt.mp hfirst.1) ∘ (ternary_zero_iff ht).mpr
    rw [code_eq_of_first hfirst, ternary_of_abs (z j) ht, ite_eq_right habs]
    have hinv : σ j = i := σ.apply_symm_apply i
    have hcond : T.coordinateLE j (c j) v = true ↔ 0 ≤ z j :=
      (hT.1 j (c j) v).trans sub_nonneg.symm
    by_cases hz : 0 ≤ z j
    · rw [ite_eq_left hz, ite_eq_left (hcond.mpr hz)]
      simp [priorityWeight, hinv]
    · rw [ite_eq_right hz, ite_eq_right (hcond.not.mpr hz)]
      simp [priorityWeight, hinv]

omit [Fintype V] [DecidableEq V] [NeZero k] in
theorem cutCode_eq_of_tests (x : V → Fin k → ℝ) (c : Fin k → ℝ) (σ : Equiv.Perm (Fin k))
    (v : V) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ j, |x v j - c j| ≤ a ↔ |x v j - c j| ≤ b) :
    cutCode x c a σ v = cutCode x c b σ v := by
  let z := fun j => x v j - c j
  have he (j : Fin k) : ternary a (z j) = ternary b (z j) := by
    rw [ternary_of_abs _ ha, ternary_of_abs _ hb]
    simp only [z, h j]
  have hA : activeAt z a = activeAt z b := by
    ext j
    simp only [mem_activeAt, he]
  change code z a σ = code z b σ
  by_cases hn : (activeAt z a).Nonempty
  · let i := first σ _ hn
    have hi : IsFirst σ (activeAt z a) i := first_isFirst σ _ hn
    have hi' : IsFirst σ (activeAt z b) i := hA ▸ hi
    rw [code_eq_of_first hi, code_eq_of_first hi', he i]
  · simp [code, ← hA, hn]

theorem exists_bandIndex (x : V → Fin k → ℝ) (c : Fin k → ℝ)
    (o : Option ℝ) (h : Nonnegative o) :
    ∃ t : Option (CutIndex V k), ∀ v,
      o.elim True (fun a => a < radius x c v) =
        t.elim True (fun a => a.value x c < radius x c v) ∧
      o.elim True (fun b => radius x c v ≤ b) =
        t.elim True (fun b => radius x c v ≤ b.value x c) := by
  cases o with
  | none => exact ⟨none, fun _ => ⟨rfl, rfl⟩⟩
  | some r =>
    obtain ⟨d, hd⟩ := exists_cutIndex x c h
    refine ⟨some d, fun v => ?_⟩
    have he : radius x c v ≤ d.value x c ↔ radius x c v ≤ r := by
      simp only [radius_le_iff, hd]
    exact ⟨propext (by simpa only [Option.elim_some, ← not_le] using he.symm.not),
      propext he.symm⟩

private theorem CellTests.test_composite {T : CellTests V k} {x : V → Fin k → ℝ}
    (hT : T.Correct x) {U : Finset V} (D : BoxIndex V k)
    (hD : ∀ v, T.inBox D v = true ↔ v ∈ U)
    (c : Fin k → V) (lo hi : Option (CutIndex V k)) (r : CutIndex V k)
    (σ : Equiv.Perm (Fin k)) (p q : Fin (2 * k + 1)) (v : V) :
    T.test (D, some (c, (lo, hi), r, σ, p, q)) v = true ↔
      v ∈ composite x U (fun j => x (c j) j) (lo.map (CutIndex.value x (fun j => x (c j) j)))
        (hi.map (CutIndex.value x (fun j => x (c j) j))) (r.value x (fun j => x (c j) j))
        σ (signedIndex p) (signedIndex q) := by
  let b := fun j => x (c j) j
  let ρ := radius x b v
  have hl : (!(lo.elim false (fun a => T.withinRadius c a v))) = true ↔
      (lo.map (CutIndex.value x b)).elim True (fun a => a < ρ) := by
    cases lo with
    | none => simp
    | some a =>
      simpa only [Option.elim_some, Option.map_some, bool_not_eq_true,
        ← not_le, ρ, b] using (CellTests.withinRadius_correct hT c a v).not
  have hh : (hi.elim true (fun a => T.withinRadius c a v)) = true ↔
      (hi.map (CutIndex.value x b)).elim True (fun a => ρ ≤ a) := by
    cases hi <;> simp [CellTests.withinRadius_correct hT, ρ, b]
  simp only [CellTests.test_eq, Option.elim_some, Bool.and_eq_true, hD, hl, hh, decide_eq_true_eq,
    CellTests.signedCode_correct hT, composite, mem_codeInterval, mem_band, InBand]
  tauto

theorem CellTests.realizes {T : CellTests V k} {x : V → Fin k → ℝ} (hT : T.Correct x)
    {S : Finset V} (hS : Describable x S) (hn : S.Nonempty) : S ∈ T.family := by
  have insert_mask (D : CellIndex V k) (h : T.mask D = S) : S ∈ T.family := by
    exact Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hn,
      Finset.mem_image.mpr ⟨D, Finset.mem_univ _, h⟩⟩
  rcases hS with hbox | ⟨U, b, lo, hi, r, σ, p, q, hU, hb, hlo, hhi, hr, hp, hpq, hq, rfl⟩
  · obtain ⟨D, hD⟩ := exists_boxIndex x hbox hn
    apply insert_mask (D, none)
    ext v
    simp [CellTests.mask, CellTests.test_eq, CellTests.inBox_correct hT, hD]
  · have hun : U.Nonempty := hn.mono ((codeInterval_subset _ _ _ _).trans (band_subset _ _ _ _))
    obtain ⟨D, hD⟩ := exists_boxIndex x hU hun
    choose c hc using hb
    have he : (fun j => x (c j) j) = b := funext hc
    obtain ⟨l, hl⟩ := exists_bandIndex x b lo hlo
    obtain ⟨h, hh⟩ := exists_bandIndex x b hi hhi
    obtain ⟨t, ht⟩ := exists_cutIndex x b hr
    obtain ⟨i, hi'⟩ := exists_signedIndex hp (hpq.trans hq)
    obtain ⟨j, hj'⟩ := exists_signedIndex (hp.trans hpq) hq
    apply insert_mask (D, some (c, (l, h), t, σ, i, j))
    ext v
    have hbox' (w : V) : T.inBox D w = true ↔ w ∈ U :=
      (CellTests.inBox_correct hT D w).trans (hD w).symm
    have hl' : (l.map (CutIndex.value x b)).elim True (fun a => a < radius x b v) =
        lo.elim True (fun a => a < radius x b v) := by
      cases l <;> simpa using (hl v).1.symm
    have hh' : (h.map (CutIndex.value x b)).elim True (fun a => radius x b v ≤ a) =
        hi.elim True (fun a => radius x b v ≤ a) := by
      cases h <;> simpa using (hh v).2.symm
    have hc' : cutCode x b (t.value x b) σ v = cutCode x b r σ v :=
      cutCode_eq_of_tests x b σ v (t.value_nonneg x b) hr (ht v)
    simp only [CellTests.mask, Finset.mem_filter, Finset.mem_univ, true_and,
      CellTests.test_composite hT D hbox', he, hi', hj', composite, mem_codeInterval,
      mem_band, InBand, hl', hh', hc']

/-- The description space is the actual Cartesian domain enumerated by `CellTests.family`. -/
theorem cellIndex_card (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Fintype.card (CellIndex V k) =
      (Fintype.card V + 1) ^ k * (Fintype.card V + 1) ^ k *
        (Fintype.card V ^ k * (((Fintype.card V * k + 1) + 1) *
          ((Fintype.card V * k + 1) + 1)) *
          ((Fintype.card V * k + 1) * (k.factorial * ((2 * k + 1) * (2 * k + 1)))) + 1) := by
  simp [CellIndex, BoxIndex, CompositeIndex, BandIndex, CutIndex, CodeIndex,
    Fintype.card_perm, mul_assoc]

def descriptionBound (k n : ℕ) : ℕ :=
  (n + 2) ^ (2 * k) * (1 + n ^ k * (n * k + 2) ^ 3 * k.factorial * (2 * k + 2) ^ 2)

theorem cellIndex_card_le (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Fintype.card (CellIndex V k) ≤ descriptionBound k (Fintype.card V) := by
  rw [cellIndex_card]
  let n := Fintype.card V
  have hb : (n + 1) ^ k * (n + 1) ^ k ≤ (n + 2) ^ (2 * k) := by
    rw [← pow_add, show 2 * k = k + k by omega]
    gcongr
    omega
  have hc : (n * k + 1) ≤ (n * k + 2) := by omega
  have hd : 2 * k + 1 ≤ 2 * k + 2 := by omega
  have he : n ^ k * (((n * k + 1) + 1) * ((n * k + 1) + 1)) *
      ((n * k + 1) * (k.factorial * ((2 * k + 1) * (2 * k + 1)))) + 1 ≤
        1 + n ^ k * (n * k + 2) ^ 3 * k.factorial * (2 * k + 2) ^ 2 := by
    calc
      _ ≤ n ^ k * ((n * k + 2) * (n * k + 2)) *
          ((n * k + 2) * (k.factorial * ((2 * k + 2) * (2 * k + 2)))) + 1 := by gcongr
      _ = _ := by ring
  exact Nat.mul_le_mul hb he

omit [NeZero k] in
theorem CellTests.family_card_le (T : CellTests V k) :
    T.family.card ≤ descriptionBound k (Fintype.card V) := by
  refine (Finset.card_erase_le).trans (Finset.card_image_le.trans ?_)
  simpa only [Finset.card_univ] using cellIndex_card_le V k

/-- The Cartesian domain of the vertex membership tests performed when constructing the masks. -/
def membershipTests (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Finset (CellIndex V k × V) := Finset.univ

theorem membershipTests_card_le (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    (membershipTests V k).card ≤ descriptionBound k (Fintype.card V) * Fintype.card V := by
  rw [membershipTests, Finset.card_univ, Fintype.card_prod]
  exact Nat.mul_le_mul_right _ (cellIndex_card_le V k)

/-- A witness tree in the deterministic family, with the piece bound at every node. -/
theorem hierarchy_in_family (G : Instance V k) (R : Fin k → List V) (hR : G.IsSolution R)
    (T : CellTests V k) (hT : T.Correct (centered G)) :
    ∃ H : MaskTree (fun U => U ∈ T.family ∧ numPieces R U ≤ 12 * cutBound k)
        (AtMostOnePosition (centered G) R) Finset.univ,
      H.nodeCount ≤ 2 * Fintype.card V - 1 := by
  obtain ⟨H⟩ := centered_hierarchy G R hR
  have ho {U : Finset V} (S : MaskTree (HierarchyNode (centered G) R)
      (AtMostOnePosition (centered G) R) U) :
      Nonempty (MaskTree (fun U => U ∈ T.family ∧ numPieces R U ≤ 12 * cutBound k)
        (AtMostOnePosition (centered G) R) U) := by
    induction S with
    | leaf hn hN hL =>
      exact ⟨.leaf hn ⟨CellTests.realizes hT hN.1 hn, node_piece_bound hN⟩ hL⟩
    | split hN hd he L R ihL ihR =>
      obtain ⟨L'⟩ := ihL
      obtain ⟨R'⟩ := ihR
      have hne := (MaskTree.split hN hd he L R).nonempty
      exact ⟨.split ⟨CellTests.realizes hT hN.1 hne, node_piece_bound hN⟩ hd he L' R'⟩
  obtain ⟨H'⟩ := ho H
  refine ⟨H', ?_⟩
  have hsize := H'.nodeCount_bound
  simp only [Finset.card_univ] at hsize
  omega

/-- The finite mask family specified by the input's centered coordinates. -/
def inputCells (G : Instance V k) : Finset (Finset V) :=
  (CellTests.ofCoordinates (centered G)).family

omit [NeZero k] in
theorem inputCells_hierarchy (G : Instance V k) (R : Fin k → List V) (hR : G.IsSolution R) :
    ∃ H : MaskTree (fun U => U ∈ inputCells G ∧ numPieces R U ≤ 12 * cutBound k)
        (AtMostOnePosition (centered G) R) Finset.univ,
      H.nodeCount ≤ 2 * Fintype.card V - 1 := by
  letI : NeZero k := ⟨by have := G.two_le_k; omega⟩
  exact hierarchy_in_family G R hR _ (CellTests.ofCoordinates_correct (centered G))

end

end DSPP.Logarithmic
