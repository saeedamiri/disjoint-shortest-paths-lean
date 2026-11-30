import DSPP.Logarithmic.PreprocessData
import DSPP.Logarithmic.ArcScan
import DSPP.Logarithmic.RationalWeights

namespace DSPP.Logarithmic.Preprocess

open DirectedInput

variable {V E : Type*} {n k : ℕ}

def augmentedArcList (arcs : List E) : List (Arc E k) :=
  arcs.map baseArc ++ (List.finRange k).map enterArc ++
    (List.finRange k).map exitArc ++ (List.finRange (2 - k)).map dummyArc

theorem mem_augmentedArcList {arcs : List E} (h : ∀ e, e ∈ arcs) (e : Arc E k) :
    e ∈ augmentedArcList arcs := by
  simp only [augmentedArcList, List.mem_append]
  rcases e with e | (i | i | i)
  · exact Or.inl (Or.inl (Or.inl (List.mem_map_of_mem (f := baseArc) (h e))))
  · exact Or.inl (Or.inl (Or.inr (List.mem_map_of_mem (f := enterArc) (List.mem_finRange i))))
  · exact Or.inl (Or.inr (List.mem_map_of_mem (f := exitArc) (List.mem_finRange i)))
  · exact Or.inr (List.mem_map_of_mem (f := dummyArc) (List.mem_finRange i))

theorem length_augmentedArcList (arcs : List E) :
    (augmentedArcList (k := k) arcs).length = arcs.length + k + k + (2 - k) := by
  simp [augmentedArcList, Nat.add_assoc]

/-- The endpoints of the augmented labels, computed directly from input indices. -/
def augmentedEnds (src tgt : E → V) (s t : Fin k → V) :
    Arc E k → Vertex V k × Vertex V k
  | .inl e => (core (src e), core (tgt e))
  | .inr (.inl i) => (source (originalPair i), core (s i))
  | .inr (.inr (.inl i)) => (core (t i), sink (originalPair i))
  | .inr (.inr (.inr i)) => (source (dummyPair i), sink (dummyPair i))

def augmentedNatWeight (B : BinaryWeights E) (denom : ℕ) : Arc E k → ℕ
  | .inl e => B.num e * (denom / B.den e)
  | .inr _ => 1

def looplessWeights (labels : ArcScan.Table E n) (len : E → ℕ) : Weights n :=
  fun u v => if u = v then none else (ArcScan.get labels (finProdFinEquiv (u, v))).map len

structure BinaryPrepared (E : Type*) (n k : ℕ) where
  labels : ArcScan.Table (Arc E k) n
  weight : Weights n
  data : Prepared n (pairCount k)

variable [Fintype E] (B : BinaryWeights E) (src tgt : E → V) (s t : Fin k → V)
variable (index : Vertex V k ≃ Fin n) (arcs : List E)

/-- Scale the rational weights, keep a least-length label per ordered vertex pair,
and compute the distance, shortest-path DAG and centered position tables. -/
def prepareBinary : BinaryPrepared E n k :=
  let denom := B.denominatorProduct
  let len := augmentedNatWeight B denom
  let ends := augmentedEnds src tgt s t
  let slot := ArcScan.key (fun e => index (ends e).1) (fun e => index (ends e).2)
  let labels := ArcScan.scan slot len (augmentedArcList arcs)
  let weight := looplessWeights labels len
  ⟨labels, weight, prepare weight (index ∘ source) (index ∘ sink)⟩

/-- Product and list generation visits, followed by the dense arc scan and table construction. -/
def binaryPrepareVisits (n k m : ℕ) : ℕ :=
  m + (m + k + k + (2 - k)) + (n * n + (m + k + k + (2 - k))) + prepareVisits n (pairCount k)

theorem binaryPrepareVisits_le (n k m : ℕ) :
    binaryPrepareVisits n k m ≤
      m + (m + k + k + 2) + (n * n + (m + k + k + 2)) +
      (n * (n + n * (n + n * n)) + (k + 2) * n * n + n * ((k + 2) + (k + 2) + (k + 2)) +
        (k + 2)) := by
  have hk := pairCount_le k
  have hd := prepareVisits_le n (pairCount k)
  have hm := Nat.mul_le_mul_right n (Nat.mul_le_mul_right n hk)
  have hs := Nat.mul_le_mul_left n (Nat.add_le_add (Nat.add_le_add hk hk) hk)
  unfold binaryPrepareVisits
  omega

omit [Fintype E] in
private theorem scan_castWeight (slot : E → Fin (n * n)) (len : E → ℕ) (L : List E) :
    ArcScan.scan slot (fun e => (len e : ℝ)) L = ArcScan.scan slot len L := by
  have h : ArcScan.insert slot (fun e => (len e : ℝ)) = ArcScan.insert slot len := by
    funext a e
    unfold ArcScan.insert
    cases ArcScan.get a (slot e) <;> simp
  simp [ArcScan.scan, h]

theorem cast_augmentedNatWeight (e : Arc E k) :
    (augmentedNatWeight B B.denominatorProduct e : ℝ) =
      (B.integerInput src tgt s t).augmentedWeight e := by
  cases e <;> rfl

/-- The retained labels are the same ones used by the certified recovery scan. -/
theorem prepareBinary_labels :
    (prepareBinary B src tgt s t index arcs).labels =
      ArcScan.scan
        (ArcScan.key (index ∘ (B.integerInput src tgt s t).augmentedSrc)
          (index ∘ (B.integerInput src tgt s t).augmentedTgt))
        (B.integerInput src tgt s t).augmentedWeight (augmentedArcList arcs) := by
  unfold prepareBinary
  dsimp only
  rw [← scan_castWeight]
  congr 1
  · funext e
    rcases e with e | (i | i | i) <;> rfl
  · exact funext (cast_augmentedNatWeight B src tgt s t)

variable [Fintype V] [DecidableEq V]

theorem prepareBinary_represents (h : ∀ e, e ∈ arcs) :
    Represents (B.integerInput src tgt s t).normalize index
      (prepareBinary B src tgt s t index arcs).weight := by
  let I := B.integerInput src tgt s t
  let result := prepareBinary B src tgt s t index arcs
  intro u v
  have hl := ArcScan.lookup_minLen index I.augmentedSrc I.augmentedTgt I.augmentedWeight
    (augmentedArcList arcs) (mem_augmentedArcList h) u v
  dsimp only at hl
  rw [← prepareBinary_labels B src tgt s t index arcs] at hl
  change (match looplessWeights result.labels (augmentedNatWeight B B.denominatorProduct)
      (index u) (index v) with
    | none => ¬ I.normalize.arc u v
    | some w => I.normalize.arc u v ∧ (w : ℝ) = I.normalize.len u v)
  by_cases huv : u = v
  · subst v
    simp [looplessWeights, DirectedInput.normalize, simpleInst]
  · have hidx : index u ≠ index v := fun he => huv (index.injective he)
    simp only [looplessWeights, ite_eq_right hidx]
    cases he : ArcScan.get (prepareBinary B src tgt s t index arcs).labels
      (finProdFinEquiv (index u, index v)) with
    | none =>
      rw [he] at hl
      exact fun ha => hl ha.2
    | some e =>
      rw [he] at hl
      exact ⟨⟨huv, e, hl.1, hl.2.1⟩, (cast_augmentedNatWeight B src tgt s t e).trans hl.2.2⟩

theorem prepareBinary_reachable (h : ∀ e, e ∈ arcs) :
    (prepareBinary B src tgt s t index arcs).data.reachable = true ↔
      (B.integerInput src tgt s t).AllReachable :=
  (prepared_reachable (prepareBinary_represents B src tgt s t index arcs h)).trans
    (B.integerInput src tgt s t).allReachable_normalize_iff

theorem prepareBinary_rejects_unreachable (h : ∀ e, e ∈ arcs)
    (hr : (prepareBinary B src tgt s t index arcs).data.reachable = false) :
    ¬ (B.input src tgt s t).HasSolution := by
  intro hs
  let I := B.integerInput src tgt s t
  have hnorm := (B.integerNormalized_hasSolution_iff src tgt s t).mpr hs
  have hi := I.normalize_hasSolution_iff.mp hnorm
  have ht := (prepareBinary_reachable B src tgt s t index arcs h).mpr
    (I.allReachable_of_hasSolution hi)
  simp [hr] at ht

theorem prepareBinary_inD (h : ∀ e, e ∈ arcs) (i : Fin (pairCount k)) (u v : Vertex V k) :
    (prepareBinary B src tgt s t index arcs).data.inD i (index u) (index v) = true ↔
      (B.integerInput src tgt s t).normalize.inD i u v :=
  prepared_inD (prepareBinary_represents B src tgt s t index arcs h) i u v

theorem prepareBinary_coordinate (h : ∀ e, e ∈ arcs) (v : Vertex V k) (j : Fin (pairCount k)) :
    ((prepareBinary B src tgt s t index arcs).data.coordinate (index v) j : ℝ) =
      (pairCount k : ℝ) * centered (B.integerInput src tgt s t).normalize v j :=
  prepared_coordinate (prepareBinary_represents B src tgt s t index arcs h) v j

/-- The numeric bound applies to every retained intermediate distance, not just
the final shortest distances. A new arc added in round `r + 1` also fits the
same bound with `r + 1` in place of `r`. -/
theorem toTarget_bound {G : Instance V k} {index : V ≃ Fin n} {weight : Weights n}
    (h : Represents G index weight) {M : ℕ} (hw : BoundedIntegralWeights G M)
    {u v : V} {r d : ℕ} (hd : (toTarget weight (index v) r).get (index u) = some d) :
    d ≤ r * M := by
  obtain ⟨R, hR, hr, hlen⟩ := toTarget_some_isWalk h hd
  obtain ⟨a, ha, hwa⟩ := wlen_nat_bound G hw hR.2.2
  have hda : d = a := by exact_mod_cast hlen.trans hwa
  rw [hda]
  exact ha.trans (Nat.mul_le_mul_right _ (by omega))

theorem prepareBinary_round_bits (h : ∀ e, e ∈ arcs) (u v : Vertex V k) {r d : ℕ}
    (hd : (toTarget (prepareBinary B src tgt s t index arcs).weight (index v) r).get
      (index u) = some d) :
    d.size ≤ r.size + (B.numeratorBits + B.denominatorBits) := by
  have hw := B.normalized_boundedIntegralWeights src tgt s t
  have hb := toTarget_bound (prepareBinary_represents B src tgt s t index arcs h) hw hd
  rw [Nat.size_le, pow_add]
  exact hb.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self r) (by positivity))

end DSPP.Logarithmic.Preprocess
