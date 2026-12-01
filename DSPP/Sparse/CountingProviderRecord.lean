import DSPP.Sparse.EncodedPreparation
import ToTuring.EncLemmas

namespace DSPP.Sparse.CountingProvider

open Groundwork

abbrev Arc := ℕ × ℕ
abbrev EndCode := ℕ ⊕ (ℕ ⊕ ℕ)
abbrev Demand := ℕ × ℕ × ℕ
abbrev Template := ℕ × EndCode × EndCode
abbrev Child := List Bool × List ℕ × List Template
abbrev Group := List ℕ × List ℕ × List (List ℕ)

/-- Arcs, allowed columns, child records, demand alphabet, positive row keys,
and conditions. The dimensions are implicit in the lists. -/
abbrev Factors := List Arc × List (List Bool) × List Child × List Demand × List (List Bool) × List Arc

/-- The slot width is unary so that constructing a fixed-width label remains
polynomial in the encoded input, including on malformed records. -/
abbrev Record := List Unit × Factors × List Group

def endCode {n x : ℕ} : EncodedEnd n x → EndCode
  | .fixed v => .inl v.val
  | .tail j => .inr (.inl j.val)
  | .head j => .inr (.inr j.val)

def demandCode {n k : ℕ} (d : EncodedDemand n k) : Demand :=
  (d.1.val, d.2.1.val, d.2.2.val)

def childRecord {n k x : ℕ} (c : EncodedChild n k x) : Child :=
  (c.mask.toList, c.ports.map Fin.val, c.templates.map fun t => (t.1.val, endCode t.2.1, endCode t.2.2))

def groupRecord {c x g : ℕ} (P : EncodedGroupPlan c x g) (i : Fin g) : Group :=
  ((P.scope.get i).map Fin.val, (P.members.get i).map Fin.val,
    List.ofFn fun j : Fin g => (((P.shared.get i).get j).map Fin.val))

/-- Enumerate the keys with the present bit set. Empty tries and allocated
prefixes with a clear present bit contribute no key. -/
def positiveKeys : EncodedRowTrie → List (List Bool)
  | .empty => []
  | .branch present left right =>
    ((if present then [[]] else []) ++ (positiveKeys left).map (false :: ·)) ++
      (positiveKeys right).map (true :: ·)

@[simp] theorem mem_positiveKeys (t : EncodedRowTrie) (key : List Bool) :
    key ∈ positiveKeys t ↔ (t.lookup key).1 = true := by
  induction t generalizing key with
  | empty => simp [positiveKeys, EncodedRowTrie.lookup]
  | branch present left right ihL ihR =>
    cases key with
    | nil => cases present <;> simp [positiveKeys, EncodedRowTrie.lookup]
    | cons b tail =>
      cases present <;> cases b <;>
        simp [positiveKeys, EncodedRowTrie.lookup, ihL, ihR]

def encode {n k c x a g : ℕ} (Q : PreparedQueries n k c x a g) : Record :=
  (List.replicate Q.width (),
    (List.ofFn fun i : Fin a => ((Q.factors.arcs.get i).1.val, (Q.factors.arcs.get i).2.val),
      List.ofFn fun j : Fin x => (Q.factors.allowed.get j).toList,
      List.ofFn fun i : Fin c => childRecord (Q.factors.children.get i),
      (EncodedFactors.demandAlphabet n k).map demandCode,
      positiveKeys Q.factors.rows,
      Q.factors.conditions.map fun p => (p.1.val, p.2.val)),
    List.ofFn (groupRecord Q.plan))

theorem getD_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) (fallback : α) :
    (List.ofFn f).getD i.val fallback = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using i.isLt)]
  simp

theorem getD_toList {α : Type} {n : ℕ} (v : Vector α n) (i : Fin n) (fallback : α) :
    v.toList.getD i.val fallback = v.get i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using i.isLt)]
  simp [Vector.get]

end DSPP.Sparse.CountingProvider
