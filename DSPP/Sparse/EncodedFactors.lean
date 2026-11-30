import DSPP.Sparse.EncodedRowTrie
import Mathlib.Data.Finset.Basic

namespace DSPP.Sparse

abbrev EncodedDemand (vertices roles : ℕ) := Fin roles × Fin vertices × Fin vertices

inductive EncodedEnd (vertices crossings : ℕ) where
  | fixed (vertex : Fin vertices)
  | tail (position : Fin crossings)
  | head (position : Fin crossings)

structure EncodedChild (vertices roles crossings : ℕ) where
  mask : Vector Bool vertices
  ports : List (Fin crossings)
  templates : List (Fin roles × EncodedEnd vertices crossings × EncodedEnd vertices crossings)

/-- Each factor uses indexed graph records, local templates and a shared positive
row trie. Conditioning adds a constraint without rewriting the graph or rows. -/
structure EncodedFactors (vertices roles children crossings alphabet : ℕ) where
  arcs : Vector (Fin vertices × Fin vertices) alphabet
  allowed : Vector (Vector Bool alphabet) crossings
  children : Vector (EncodedChild vertices roles crossings) children
  rows : EncodedRowTrie
  conditions : List (Fin crossings × Fin alphabet) := []

namespace EncodedFactors

variable {vertices roles children crossings alphabet : ℕ}

def demandAlphabet (vertices roles : ℕ) : List (EncodedDemand vertices roles) :=
  (List.finRange roles).flatMap fun i =>
    (List.finRange vertices).flatMap fun u => (List.finRange vertices).map fun v => (i, u, v)

@[simp] theorem mem_demandAlphabet (d : EncodedDemand vertices roles) :
    d ∈ demandAlphabet vertices roles := by
  rcases d with ⟨i, u, v⟩
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_flatMap.mpr
    ⟨u, List.mem_finRange _, List.mem_map.mpr ⟨v, List.mem_finRange _, rfl⟩⟩⟩

def rowKey (mask : Vector Bool vertices) (D : List (EncodedDemand vertices roles)) : List Bool :=
  mask.toList ++ (demandAlphabet vertices roles).map fun d => decide (d ∈ D)

def readEnd (arcs : Vector (Fin vertices × Fin vertices) alphabet)
    (loc : Fin crossings → Option (Fin alphabet)) : EncodedEnd vertices crossings → Option (Fin vertices)
  | .fixed v => some v
  | .tail j => (loc j).map fun a => (arcs.get a).1
  | .head j => (loc j).map fun a => (arcs.get a).2

def materialize (arcs : Vector (Fin vertices × Fin vertices) alphabet)
    (loc : Fin crossings → Option (Fin alphabet))
    (t : Fin roles × EncodedEnd vertices crossings × EncodedEnd vertices crossings) :
    Option (EncodedDemand vertices roles) := do
  let u ← readEnd arcs loc t.2.1
  let v ← readEnd arcs loc t.2.2
  return (t.1, u, v)

def ends (d : EncodedDemand vertices roles) : List (Fin vertices) :=
  if d.2.1 = d.2.2 then [d.2.1] else [d.2.1, d.2.2]

def endpointCheck (mask : Vector Bool vertices) (ds : List (EncodedDemand vertices roles)) : Bool :=
  decide (ds.flatMap ends).Nodup && ds.all (fun d => mask.get d.2.1 && mask.get d.2.2)

variable (E : EncodedFactors vertices roles children crossings alphabet)

def portCheck (c : Fin children) (loc : Fin crossings → Option (Fin alphabet)) : Bool :=
  (E.children.get c).ports.all fun j => (loc j).any fun a => (E.allowed.get j).get a

def conditionCheck (c : Fin children) (loc : Fin crossings → Option (Fin alphabet)) : Bool :=
  E.conditions.all fun (j, a) =>
    if j ∈ (E.children.get c).ports then decide (loc j = some a) else true

def childAccept (c : Fin children) (loc : Fin crossings → Option (Fin alphabet)) : Bool :=
  let child := E.children.get c
  E.portCheck c loc &&
    (match child.templates.mapM (materialize E.arcs loc) with
      | none => false
      | some D => endpointCheck child.mask D && (E.rows.lookup (rowKey child.mask D)).1) &&
    E.conditionCheck c loc

def fix (j : Fin crossings) (a : Fin alphabet) : EncodedFactors vertices roles children crossings alphabet :=
  { E with conditions := E.conditions ++ [(j, a)] }

theorem childAccept_fix (j : Fin crossings) (a : Fin alphabet)
    (c : Fin children) (loc : Fin crossings → Option (Fin alphabet)) :
    (E.fix j a).childAccept c loc = (E.childAccept c loc &&
      (if j ∈ (E.children.get c).ports then decide (loc j = some a) else true)) := by
  simp only [childAccept, fix, portCheck, conditionCheck, List.all_append, List.all_cons,
    List.all_nil, Bool.and_true, Bool.and_assoc]
  rfl

end EncodedFactors
end DSPP.Sparse
