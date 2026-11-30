import DSPP.Logarithmic.CellWork
import DSPP.Logarithmic.TableWork

namespace DSPP.Logarithmic

namespace CellEnumeration

variable {V : Type*}

private def optional (xs : List V) : List (Option V) := none :: xs.map some

@[simp] private theorem mem_optional {xs : List V} {x : Option V} :
    x ∈ optional xs ↔ ∀ a ∈ x, a ∈ xs := by
  cases x <;> simp [optional]

private theorem nodup_optional {xs : List V} (h : xs.Nodup) : (optional xs).Nodup := by
  simp [optional, h.map (Option.some_injective _)]

private def vectors (xs : List V) : (k : ℕ) → List (Fin k → V)
  | 0 => [Fin.elim0]
  | k + 1 => (xs.product (vectors xs k)).map fun (x, f) => Fin.cons x f

private theorem mem_vectors {xs : List V} {k : ℕ} {f : Fin k → V} :
    f ∈ vectors xs k ↔ ∀ j, f j ∈ xs := by
  induction k with
  | zero =>
    have h : f = Fin.elim0 := funext fun j => j.elim0
    simp [vectors, h]
  | succ k ih =>
    constructor
    · simp only [vectors, List.mem_map, Prod.exists]
      rintro ⟨x, g, hm, rfl⟩ j
      obtain ⟨hx, hg⟩ := List.mem_product.mp hm
      exact Fin.cases hx (fun i => ih.mp hg i) j
    · intro h
      exact List.mem_map.mpr
        ⟨(f 0, fun j => f j.succ), List.mem_product.mpr ⟨h 0, ih.mpr (fun j => h j.succ)⟩,
          Fin.cons_self_tail _⟩

private theorem nodup_vectors {xs : List V} (h : xs.Nodup) (k : ℕ) :
    (vectors xs k).Nodup := by
  induction k with
  | zero => simp [vectors]
  | succ k ih =>
    refine (h.product ih).map ?_
    rintro ⟨a, f⟩ ⟨b, g⟩ hfg
    exact Prod.ext (congrFun hfg 0) (funext fun j => congrFun hfg j.succ)

/-- A fixed-order enumeration of the entire input description domain. -/
def descriptions (vertices : List V) (k : ℕ) : List (CellIndex V k) :=
  let bounds := vectors (optional vertices) k
  let cuts := optional (vertices.product (List.finRange k))
  let band := (optional cuts).product (optional cuts)
  let signed := List.finRange (2 * k + 1)
  let code := (permsOfList (List.finRange k)).product (signed.product signed)
  let composite := (vectors vertices k).product (band.product (cuts.product code))
  (bounds.product bounds).product (optional composite)

theorem descriptions_nodup {vertices : List V} (h : vertices.Nodup) (k : ℕ) :
    (descriptions vertices k).Nodup := by
  have hbound := nodup_vectors (nodup_optional h) k
  have hcuts := nodup_optional (h.product (List.nodup_finRange k))
  have hband := (nodup_optional hcuts).product (nodup_optional hcuts)
  have hs := List.nodup_finRange (2 * k + 1)
  have hcode := (nodup_permsOfList (List.nodup_finRange k)).product (hs.product hs)
  exact (hbound.product hbound).product
    (nodup_optional ((nodup_vectors h k).product (hband.product (hcuts.product hcode))))

theorem mem_descriptions {vertices : List V} (h : ∀ v, v ∈ vertices) {k : ℕ}
    (d : CellIndex V k) : d ∈ descriptions vertices k := by
  have hp (p : Equiv.Perm (Fin k)) : p ∈ permsOfList (List.finRange k) :=
    mem_permsOfList_of_mem fun j _ => List.mem_finRange j
  rcases d with ⟨⟨l, u⟩, a⟩
  cases a with
  | none =>
    simp [descriptions, mem_optional, mem_vectors, h]
  | some a =>
    rcases a with ⟨c, ⟨l', u'⟩, r, p, i, j⟩
    simp [descriptions, mem_optional, mem_vectors, h, hp]

end CellEnumeration

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

open CellEnumeration

/-- Generate masks from comparisons in the order supplied by the explicit vertex enumeration. -/
def cellsFor (tests : CellTests V k) (vertices : List V) : List (Finset V) :=
  (dedupMasks ((descriptions vertices k).map tests.mask)).1

theorem cellsFor_family (tests : CellTests V k) (vertices : List V)
    (h : ∀ v, v ∈ vertices) : (cellsFor tests vertices).toFinset = tests.family := by
  classical
  exact tests.dedupMasks_family _ (Finset.eq_univ_of_forall fun d =>
    List.mem_toFinset.mpr (mem_descriptions h d))

theorem cellsFor_length_le (tests : CellTests V k) {vertices : List V} (h : vertices.Nodup) :
    (cellsFor tests vertices).length ≤ descriptionBound k (Fintype.card V) := by
  classical
  refine ((dedupMasks_work _).1.trans ?_)
  rw [List.length_map, ← List.toFinset_card_of_nodup (descriptions_nodup h k)]
  exact (Finset.card_le_univ _).trans (cellIndex_card_le V k)

/-- The computable width dominates the harmonic width used to prove the hierarchy. -/
def solverWidth (k : ℕ) : ℕ := 504 * k * (k.log2 + 2)

theorem geometricWidth_le_solverWidth (k : ℕ) [NeZero k] :
    12 * cutBound k ≤ solverWidth k := by
  have h := Nat.mul_le_mul_left 12 (cutBound_le_log2 k)
  simpa only [solverWidth, ← Nat.mul_assoc] using h

private theorem tableTree {G : Instance V k} [NeZero k]
    {P : Fin k → List V} {tests : CellTests V k} {vertices : List V}
    (h : ∀ v, v ∈ vertices) {U : Finset V}
    (T : MaskTree (fun S => S ∈ tests.family ∧ numPieces P S ≤ 12 * cutBound k)
      (AtMostOnePosition (centered G) P) U) :
    BoundedWitnessTree G P (cellsFor tests vertices) (solverWidth k) U := by
  have hcell {S : Finset V} (hm : S ∈ tests.family) : S ∈ cellsFor tests vertices := by
    apply List.mem_toFinset.mp
    rwa [cellsFor_family tests vertices h]
  induction T with
  | leaf _ hN hL =>
    refine .leaf (hcell hN.1) (hN.2.trans (geometricWidth_le_solverWidth k)) ?_
    rintro u hu v hv ⟨i, hi⟩ ⟨j, hj⟩
    exact (centered_eq_iff G _ _).mp (hL u hu i hi v hv j hj)
  | split hN hd hU L R ihL ihR =>
    have hs := MaskTree.split_child_cards hd hU L R
    exact .split (hcell hN.1) (hN.2.trans (geometricWidth_le_solverWidth k))
      ⟨hs.1, hs.2, hU, hd⟩ ihL ihR

/-- The normalized evaluator uses the actual generated cells and recovers a solution by table lookup. -/
def solveNormalizedAt {G : Instance V k} (input : TableInput G) (tests : CellTests V k)
    (s t : Fin k → V) : Option (Fin k → List V) :=
  solveTableAt input (solverWidth k) (cellsFor tests input.vertices) s t

def solveNormalized {G : Instance V k} (input : TableInput G) (tests : CellTests V k) :
    Option (Fin k → List V) :=
  solveNormalizedAt input tests G.s G.t

theorem solveNormalized_sound {G : Instance V k} (input : TableInput G) (tests : CellTests V k)
    {P : Fin k → List V} (h : solveNormalized input tests = some P) : G.IsSolution P := by
  let _ : NeZero k := ⟨by have := G.two_le_k; omega⟩
  exact solveTable_sound input h

theorem solveNormalized_correct {G : Instance V k} (input : TableInput G) (tests : CellTests V k)
    (hTests : tests.Correct (centered G)) :
    (solveNormalized input tests).isSome = true ↔ G.HasSolution := by
  let _ : NeZero k := ⟨by have := G.two_le_k; omega⟩
  apply solveTable_correct
  intro P hP
  obtain ⟨T, _⟩ := hierarchy_in_family G P hP tests hTests
  exact tableTree input.vertices_complete T

end DSPP.Logarithmic
