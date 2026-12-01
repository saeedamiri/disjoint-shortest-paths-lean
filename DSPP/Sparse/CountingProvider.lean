import DSPP.Sparse.CountingProviderRecord
import StepMachines.Prog.Chunks

namespace DSPP.Sparse.CountingProvider

open Groundwork

def allMap {α β : Type} (f : α → Option β) (xs : List α) : Option (List β) :=
  let ys := xs.filterMap f
  if ys.length = xs.length then some ys else none

def testEq {α : Type} [DecidableEq α] (x y : α) : Bool := decide (x = y)

@[simp] theorem testEq_eq {α : Type} [DecidableEq α] (x y : α) : testEq x y = decide (x = y) := rfl

theorem allMap_eq_mapM {α β : Type} (f : α → Option β) (xs : List α) :
    allMap f xs = xs.mapM f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x with
    | none =>
      have hLen := List.length_filterMap_le f xs
      have hne : (xs.filterMap f).length ≠ xs.length + 1 := by omega
      simp [allMap, List.mapM_cons, h, hne]
    | some y =>
      unfold allMap at ih ⊢
      simp only [List.filterMap_cons, h, List.length_cons, Nat.add_right_cancel_iff, List.mapM_cons]
      rw [← ih]
      split <;> rename_i hLen <;> simp [hLen]

def block (alphabet : ℕ) (bits : List Bool) : Option ℕ :=
  let value := ofWord bits
  if value < alphabet then some value else none

def node (width alphabet : ℕ) (scope : List ℕ) (word : List Bool) : Option (Option (List ℕ)) :=
  if word.length = scope.length * width then
    some (allMap (block alphabet) (chunks (scope.map fun _ => width) word))
  else none

def valueAt (slots : List (ℕ × ℕ)) (position : ℕ) : Option ℕ :=
  (slots.find? fun p => decide (p.1 = position)).map Prod.snd

def localValue (ports : List ℕ) (slots : List (ℕ × ℕ)) (j : ℕ) : Option ℕ :=
  if ports.any (fun p => decide (p = j)) then valueAt slots j else none

def readEnd (arcs : List Arc) (ports : List ℕ) (slots : List (ℕ × ℕ)) (code : EndCode) : Option ℕ :=
  code.elim some fun other =>
    other.elim (fun j => (localValue ports slots j).map fun a => (arcs.getD a (0, 0)).1)
      (fun j => (localValue ports slots j).map fun a => (arcs.getD a (0, 0)).2)

def materialize (arcs : List Arc) (ports : List ℕ) (slots : List (ℕ × ℕ))
    (t : Template) : Option Demand :=
  (readEnd arcs ports slots t.2.1).bind fun u =>
    (readEnd arcs ports slots t.2.2).map fun v => (t.1, u, v)

def ends (d : Demand) : List ℕ :=
  if d.2.1 = d.2.2 then [d.2.1] else [d.2.1, d.2.2]

def endpointsOK (mask : List Bool) (demands : List Demand) : Bool :=
  let used := demands.flatMap ends
  used.all (fun v => decide (used.count v = 1)) &&
    demands.all (fun d => mask.getD d.2.1 false && mask.getD d.2.2 false)

def rowKey (mask : List Bool) (alphabet demands : List Demand) : List Bool :=
  mask ++ alphabet.map fun d => demands.any (fun u => decide (d = u))

def portsOK (allowed : List (List Bool)) (ports : List ℕ) (slots : List (ℕ × ℕ)) : Bool :=
  ports.all fun j =>
    ((localValue ports slots j).map fun a => (allowed.getD j []).getD a false).getD false

def conditionsOK (conditions : List Arc) (ports : List ℕ) (slots : List (ℕ × ℕ)) : Bool :=
  conditions.all fun p =>
    if ports.any (fun j => decide (j = p.1)) then testEq (valueAt slots p.1) (some p.2) else true

def childAccept (data : Factors) (slots : List (ℕ × ℕ)) (child : Child) : Bool :=
  let checkRows := allMap (materialize data.1 child.2.1 slots) child.2.2
  portsOK data.2.1 child.2.1 slots &&
    (checkRows.map (fun ds => endpointsOK child.1 ds &&
      data.2.2.2.2.1.any (fun w => testEq w (rowKey child.1 data.2.2.2.1 ds)))).getD false &&
    conditionsOK data.2.2.2.2.2 child.2.1 slots

def groupAccept (data : Factors) (group : Group) (values : List ℕ) : Bool :=
  let slots := group.1.zip values
  group.2.1.all fun i => childAccept data slots (data.2.2.1.getD i ([], [], []))

def labelWord (width : List Unit) (value : ℕ) : List Bool := toWord width.length value

def label (width : List Unit) (left : Group) (right : ℕ) (values : List ℕ) : List Bool :=
  let slots := left.1.zip values
  ((left.2.2.getD right []).filterMap (valueAt slots)).flatMap (labelWord width)

def integerBit (b : Bool) : ℤ := if b then 1 else 0

def memberAnswer (data : Record) (q : CountingQuery.NodeFields) : Option ℤ :=
  if q.1 < data.2.2.length then
    let group := data.2.2.getD q.1 ([], [], [])
    (node data.1.length data.2.1.1.length group.1 q.2).map fun result => integerBit result.isSome
  else none

def weightAnswer (data : Record) (q : CountingQuery.NodeFields) : Option ℤ :=
  if q.1 < data.2.2.length then
    let group := data.2.2.getD q.1 ([], [], [])
    ((node data.1.length data.2.1.1.length group.1 q.2).join).map fun values =>
      integerBit (groupAccept data.2.1 group values)
  else none

def interactionAnswer (data : Record) (q : CountingQuery.PairFields) : Option ℤ :=
  let i := q.1.1
  let j := q.1.2
  if i < data.2.2.length ∧ j < data.2.2.length ∧ i ≠ j then
    let left := data.2.2.getD i ([], [], [])
    let right := data.2.2.getD j ([], [], [])
    ((node data.1.length data.2.1.1.length left.1 q.2.1).join).bind fun li =>
      ((node data.1.length data.2.1.1.length right.1 q.2.2).join).map fun ri =>
        integerBit (testEq (label data.1 left j li) (label data.1 right i ri))
  else none

def factorAnswer (data : Record) (q : CountingQuery.PairFields) : Option ℤ :=
  let i := q.1.1
  let j := q.1.2
  if i < data.2.2.length ∧ j < data.2.2.length ∧ i ≠ j then
    let left := data.2.2.getD i ([], [], [])
    if q.2.2.length = (left.2.2.getD j []).length * data.1.length then
      ((node data.1.length data.2.1.1.length left.1 q.2.1).join).map fun li =>
        integerBit (testEq (label data.1 left j li) q.2.2)
    else none
  else none

def answer (p : Record × CountingQuery.Wire) : Option ℤ :=
  p.2.elim (memberAnswer p.1) fun r =>
    r.elim (weightAnswer p.1) fun t => t.elim (interactionAnswer p.1) (factorAnswer p.1)

/-- The record and request form an actual program input. In the stepped model
one operation executes the scan. Its finite-tape price is proved separately. -/
def program : Stepped (Record × CountingQuery.Wire) ℤ where
  σ := (Record × CountingQuery.Wire) ⊕ Option ℤ
  init := .inl
  step := fun s => s.elim (fun p => .inr (answer p)) Sum.inr
  out := fun s => s.elim (fun _ => none) id

theorem program_runs (data : Record) (wire : CountingQuery.Wire) (v : ℤ)
    (h : answer (data, wire) = some v) :
    program.Runs (data, wire) 1 (size data + size wire + size v + 3) v := by
  apply Stepped.Reaches.step (t := 0) rfl
  · change size data + size wire + 1 ≤ _
    omega
  · apply Stepped.Reaches.halt h
    change size (Sum.inr (answer (data, wire)) : (Record × CountingQuery.Wire) ⊕ Option ℤ) ≤ _
    rw [h, size_inr, size_some]
    omega

end DSPP.Sparse.CountingProvider
