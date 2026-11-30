import DSPP.Logarithmic.Input
import DSPP.Logarithmic.Centered

namespace DSPP.Logarithmic

namespace DirectedInput

variable {V E : Type*} {k : ℕ} (I : DirectedInput V E k)

/-- Multiplying every input length by a positive common factor. -/
noncomputable def scale (c : ℝ) (hc : 0 < c) : DirectedInput V E k :=
  { I with weight := fun e => I.weight e * c, weight_pos := fun e => mul_pos (I.weight_pos e) hc }

theorem scale_walk_iff (c : ℝ) (hc : 0 < c) {a b : V} {R : List (E × V)} :
    (I.scale c hc).graph.IsWalk a R b ↔ I.graph.IsWalk a R b := by
  induction R generalizing a with
  | nil => rfl
  | cons e R ih => exact and_congr_right' ih

theorem scale_path_iff (c : ℝ) (hc : 0 < c) {a b : V} {R : List (E × V)} :
    (I.scale c hc).graph.IsPath a R b ↔ I.graph.IsPath a R b :=
  and_congr_left' (I.scale_walk_iff c hc)

theorem scale_mlen (c : ℝ) (hc : 0 < c) (R : List (E × V)) :
    (I.scale c hc).graph.mlen R = I.graph.mlen R * c := by
  induction R with
  | nil => simp
  | cons e R ih =>
    rw [MGraph.mlen_cons, MGraph.mlen_cons, ih, add_mul]
    rfl

theorem scale_shortest_iff (c : ℝ) (hc : 0 < c) {a b : V} {R : List (E × V)} :
    (I.scale c hc).graph.IsShortestPath a R b ↔ I.graph.IsShortestPath a R b := by
  simp only [MGraph.IsShortestPath, I.scale_path_iff, I.scale_mlen,
    mul_le_mul_iff_left₀ hc]

theorem scale_solution_iff (c : ℝ) (hc : 0 < c) (P : StepFamily V E k) :
    (I.scale c hc).graph.IsVertexSolution I.s I.t P ↔ I.graph.IsVertexSolution I.s I.t P := by
  simp only [MGraph.IsVertexSolution, I.scale_shortest_iff]

end DirectedInput

/-- The positive numerator and denominator recorded for each arc. The encoding
does not require reduced fractions. -/
structure BinaryWeights (E : Type*) where
  num : E → ℕ
  den : E → ℕ
  num_pos : ∀ e, 0 < num e
  den_pos : ∀ e, 0 < den e

namespace BinaryWeights

variable {V E : Type*} {k : ℕ} [Fintype E] (B : BinaryWeights E)

def denominatorProduct : ℕ := ∏ e, B.den e

theorem denominatorProduct_pos : 0 < B.denominatorProduct :=
  Finset.prod_pos fun e _ => B.den_pos e

theorem den_dvd_denominatorProduct (e : E) : B.den e ∣ B.denominatorProduct :=
  Finset.dvd_prod_of_mem B.den (Finset.mem_univ e)

def scaledWeight (e : E) : ℕ := B.num e * (B.denominatorProduct / B.den e)

def numeratorBits : ℕ := ∑ e, (B.num e).size

def denominatorBits : ℕ := ∑ e, (B.den e).size

theorem denominatorProduct_le : B.denominatorProduct ≤ 2 ^ B.denominatorBits := by
  rw [denominatorProduct, denominatorBits, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun _ _ => (Nat.lt_size_self _).le)

theorem scaledWeight_size_le (e : E) : (B.scaledWeight e).size ≤
    B.numeratorBits + B.denominatorBits := by
  have hn : (B.num e).size ≤ B.numeratorBits :=
    Finset.single_le_sum (fun e _ => Nat.zero_le ((B.num e).size)) (Finset.mem_univ e)
  have hnum : B.num e < 2 ^ B.numeratorBits := Nat.size_le.mp hn
  have hdiv := (Nat.div_le_self B.denominatorProduct (B.den e)).trans B.denominatorProduct_le
  rw [Nat.size_le, scaledWeight, pow_add]
  calc
    _ ≤ B.num e * 2 ^ B.denominatorBits := Nat.mul_le_mul_left _ hdiv
    _ < _ := Nat.mul_lt_mul_of_pos_right hnum (by positivity)

theorem cast_scaledWeight (e : E) : (B.scaledWeight e : ℝ) =
    ((B.num e : ℝ) / (B.den e : ℝ)) * (B.denominatorProduct : ℝ) := by
  have hm : (B.denominatorProduct / B.den e) * B.den e = B.denominatorProduct :=
    Nat.div_mul_cancel (B.den_dvd_denominatorProduct e)
  have hmR : (↑(B.denominatorProduct / B.den e) : ℝ) * (B.den e : ℝ) =
      B.denominatorProduct := by exact_mod_cast hm
  have hden : (B.den e : ℝ) ≠ 0 := by exact_mod_cast (B.den_pos e).ne'
  rw [scaledWeight, Nat.cast_mul, ← hmR, div_mul_eq_mul_div]
  field_simp

noncomputable def input (src tgt : E → V) (s t : Fin k → V) : DirectedInput V E k where
  src := src
  tgt := tgt
  weight e := (B.num e : ℝ) / B.den e
  weight_pos e := div_pos (by exact_mod_cast B.num_pos e) (by exact_mod_cast B.den_pos e)
  s := s
  t := t

noncomputable def integerInput (src tgt : E → V) (s t : Fin k → V) : DirectedInput V E k where
  src := src
  tgt := tgt
  weight e := ↑(B.scaledWeight e)
  weight_pos e := by
    rw [B.cast_scaledWeight]
    exact mul_pos ((B.input src tgt s t).weight_pos e) (by exact_mod_cast B.denominatorProduct_pos)
  s := s
  t := t

theorem integerInput_eq_scale (src tgt : E → V) (s t : Fin k → V) :
    B.integerInput src tgt s t =
      (B.input src tgt s t).scale B.denominatorProduct (by exact_mod_cast B.denominatorProduct_pos) := by
  unfold integerInput input DirectedInput.scale
  congr
  exact funext B.cast_scaledWeight

theorem integerInput_solution_iff (src tgt : E → V) (s t : Fin k → V)
    (P : DirectedInput.StepFamily V E k) :
    (B.integerInput src tgt s t).graph.IsVertexSolution s t P ↔
      (B.input src tgt s t).graph.IsVertexSolution s t P := by
  rw [integerInput_eq_scale]
  exact (B.input src tgt s t).scale_solution_iff _ _ P

theorem integerNormalized_hasSolution_iff [Fintype V] [DecidableEq V]
    (src tgt : E → V) (s t : Fin k → V) :
    (B.integerInput src tgt s t).normalize.HasSolution ↔ (B.input src tgt s t).HasSolution := by
  rw [DirectedInput.normalize_hasSolution_iff]
  exact exists_congr (B.integerInput_solution_iff src tgt s t)

end BinaryWeights

section IntegralCoordinates

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (G : Instance V k)

/-- Every arc can be represented by a natural number no greater than `M`. -/
def BoundedIntegralWeights (M : ℕ) : Prop :=
  ∀ u v, G.arc u v → ∃ a : ℕ, a ≤ M ∧ G.len u v = a

theorem wlen_nat_bound {M : ℕ} (hM : BoundedIntegralWeights G M) {R : List V}
    (hR : R.IsChain G.arc) : ∃ a : ℕ, a ≤ (R.length - 1) * M ∧ G.wlen R = a := by
  induction R with
  | nil => exact ⟨0, by simp, G.wlen_nil⟩
  | cons x R ih =>
    cases R with
    | nil => exact ⟨0, by simp, G.wlen_singleton x⟩
    | cons y Q =>
      obtain ⟨hxy, hy⟩ := List.isChain_cons_cons.mp hR
      obtain ⟨u, hu, hxu⟩ := hM x y hxy
      obtain ⟨v, hv, hyv⟩ := ih hy
      refine ⟨u + v, ?_, by simp [G.wlen_cons_cons, hxu, hyv, Nat.cast_add]⟩
      simpa [Nat.succ_mul, add_comm] using Nat.add_le_add hu hv

theorem dist_nat_bound {M : ℕ} (hM : BoundedIntegralWeights G M) (u v : V) :
    ∃ a : ℕ, a ≤ (Fintype.card V - 1) * M ∧ G.dist u v = a := by
  classical
  by_cases hr : G.Reach u v
  · obtain ⟨R, hR, heq⟩ := G.dist_eq_min_path hr
    obtain ⟨m, hm, hl⟩ := wlen_nat_bound G hM hR.1.2.2
    exact ⟨m, hm.trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hR.2.length_le_card 1)),
      heq.symm.trans hl⟩
  · refine ⟨0, by simp, ?_⟩
    have he : {a | ∃ R, G.IsWalk R u v ∧ G.wlen R = a} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨R, hR, _⟩ => hr ⟨R, hR⟩
    simp [Instance.dist, he]

private theorem max_sub_nat (a b : ℕ) : max ((a : ℝ) - b) 0 = ↑(a - b) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h, max_eq_left (by exact sub_nonneg.mpr (by exact_mod_cast h))]
  · have h' : a ≤ b := (Nat.lt_of_not_ge h).le
    rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero,
      max_eq_right (by exact sub_nonpos.mpr (by exact_mod_cast h'))]

theorem potential_nat_bound {M : ℕ} (hM : BoundedIntegralWeights G M) (i : Fin k) (v : V) :
    ∃ a : ℕ, a ≤ 2 * ((Fintype.card V - 1) * M) ∧ G.F i v = a := by
  classical
  obtain ⟨d, hd, hdi⟩ := dist_nat_bound G hM (G.s i) (G.t i)
  obtain ⟨u, -, hu⟩ := dist_nat_bound G hM (G.s i) v
  obtain ⟨w, -, hw⟩ := dist_nat_bound G hM v (G.t i)
  let a := if G.Reach (G.s i) v then min u d else d
  let b := if G.Reach v (G.t i) then d - w else 0
  have ha : a ≤ d := by dsimp [a]; split_ifs <;> simp
  have hb : b ≤ d := by dsimp [b]; split_ifs <;> simp
  refine ⟨a + b, ?_, ?_⟩
  · rw [two_mul]
    exact Nat.add_le_add (ha.trans hd) (hb.trans hd)
  · simp only [Instance.F, Instance.d, hdi, hu, hw, Nat.cast_add]
    congr 1
    · dsimp [a]
      split_ifs <;> simp [Nat.cast_min]
    · dsimp [b]
      split_ifs <;> simp [max_sub_nat]

/-- Multiplying the centered coordinates by `k` produces signed integers.
Both nonnegative terms in the difference are bounded by `2 k (n-1) M`. -/
theorem centered_int_bound {M : ℕ} (hM : BoundedIntegralWeights G M) (v : V) (i : Fin k) :
    ∃ z : ℤ, z.natAbs ≤ k * (2 * ((Fintype.card V - 1) * M)) ∧
      (k : ℝ) * centered G v i = z := by
  classical
  let p (j : Fin k) := (potential_nat_bound G hM j v).choose
  have hp (j : Fin k) := (potential_nat_bound G hM j v).choose_spec
  let L := 2 * ((Fintype.card V - 1) * M)
  have hsum : (∑ j : Fin k, p j) ≤ k * L := by
    calc
      _ ≤ ∑ _ : Fin k, L := Finset.sum_le_sum (fun j _ => (hp j).1)
      _ = _ := by simp
  refine ⟨↑(k * p i) - ↑(∑ j, p j),
    Int.natAbs_coe_sub_coe_le_of_le (Nat.mul_le_mul_left _ (hp i).1) hsum, ?_⟩
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt i.pos)
  have hpcast (j : Fin k) : (p j : ℝ) = G.F j v := (hp j).2.symm
  have hsumcast : ((∑ j, p j : ℕ) : ℝ) = ∑ j, G.F j v := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl (fun j _ => hpcast j)
  rw [centered, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul, hpcast, hsumcast]
  field_simp <;> ring

end IntegralCoordinates

namespace BinaryWeights

variable {V E : Type*} {k : ℕ} [Fintype V] [DecidableEq V] [Fintype E]
variable (B : BinaryWeights E) (src tgt : E → V) (s t : Fin k → V)

theorem normalized_boundedIntegralWeights :
    BoundedIntegralWeights (B.integerInput src tgt s t).normalize
      (2 ^ (B.numeratorBits + B.denominatorBits)) := by
  let I := B.integerInput src tgt s t
  intro u v huv
  change u ≠ v ∧ ∃ e, I.augmentedSrc e = u ∧ I.augmentedTgt e = v at huv
  change ∃ a : ℕ, a ≤ _ ∧ minLen I.augmentedSrc I.augmentedTgt I.augmentedWeight u v = a
  obtain ⟨e, -, -, he⟩ := exists_minLen I.augmentedSrc I.augmentedTgt I.augmentedWeight huv.2
  rw [← he]
  cases e with
  | inl e => exact ⟨B.scaledWeight e, (Nat.size_le.mp (B.scaledWeight_size_le e)).le, rfl⟩
  | inr e => exact ⟨1, Nat.succ_le_of_lt (by positivity), rfl⟩

/-- The integer centered coordinates need the input weight bits and the bits
of `2k(n-1)`, plus a sign. Here `k` and `n` count the normalized pairs and vertices. -/
theorem normalized_centered_bits (v : DirectedInput.Vertex V k) (i : Fin (DirectedInput.pairCount k)) :
    ∃ z : ℤ, z.natAbs.size ≤ B.numeratorBits + B.denominatorBits +
      (DirectedInput.pairCount k * (2 * (Fintype.card (DirectedInput.Vertex V k) - 1))).size ∧
      (DirectedInput.pairCount k : ℝ) * centered (B.integerInput src tgt s t).normalize v i = z := by
  let K := DirectedInput.pairCount k
  let N := Fintype.card (DirectedInput.Vertex V k) - 1
  let bits := B.numeratorBits + B.denominatorBits
  obtain ⟨z, hb, hz⟩ := centered_int_bound _ (B.normalized_boundedIntegralWeights src tgt s t) v i
  refine ⟨z, ?_, hz⟩
  change z.natAbs ≤ K * (2 * (N * 2 ^ bits)) at hb
  change z.natAbs.size ≤ bits + (K * (2 * N)).size
  rw [Nat.size_le, pow_add]
  calc
    z.natAbs ≤ (K * (2 * N)) * 2 ^ bits := by simpa [Nat.mul_assoc] using hb
    _ = 2 ^ bits * (K * (2 * N)) := Nat.mul_comm _ _
    _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (by positivity)

end BinaryWeights

end DSPP.Logarithmic
