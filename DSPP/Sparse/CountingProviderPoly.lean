import DSPP.Sparse.CountingProvider
import ToTuring.Lib.List2
import ToTuring.Lib.List1b
import ToTuring.Lib.Nat2
import ToTuring.Lib.Unary

namespace DSPP.Sparse.CountingProvider

open Groundwork

variable {α β γ : Type} [Enc α] [Enc β] [Enc γ]

@[fun_prop] theorem poly_testEq [DecidableEq β] [PolyT.EqT β] {f g : α → β}
    (hf : PolyT f) (hg : PolyT g) : PolyT (fun a => testEq (f a) (g a)) :=
  PolyT.decide_eq hf hg

@[fun_prop] theorem poly_allMap {xs : α → List β} {f : α → β → Option γ}
    (hl : PolyT xs) (hf : PolyT fun p : α × β => f p.1 p.2) :
    PolyT (fun p => allMap (f p) (xs p)) := by
  unfold allMap
  fun_prop

@[fun_prop] theorem poly_block : PolyT (fun p : ℕ × List Bool => block p.1 p.2) := by
  unfold block
  fun_prop

@[fun_prop] theorem poly_node : PolyT (fun p : ℕ × ℕ × List ℕ × List Bool => node p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold node
  refine PolyT.ite' (PolyT.decide_eq (by fun_prop) (by fun_prop)) ?_ (PolyT.const none)
  fun_prop

@[fun_prop] theorem poly_valueAt : PolyT (fun p : List (ℕ × ℕ) × ℕ => valueAt p.1 p.2) := by
  unfold valueAt
  fun_prop

@[fun_prop] theorem poly_localValue : PolyT (fun p : List ℕ × List (ℕ × ℕ) × ℕ => localValue p.1 p.2.1 p.2.2) := by
  unfold localValue
  fun_prop

@[fun_prop] theorem poly_readEnd : PolyT
    (fun p : List Arc × List ℕ × List (ℕ × ℕ) × EndCode => readEnd p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold readEnd
  fun_prop

@[fun_prop] theorem poly_materialize : PolyT
    (fun p : List Arc × List ℕ × List (ℕ × ℕ) × Template => materialize p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold materialize
  fun_prop

@[fun_prop] theorem poly_ends : PolyT ends := by unfold ends; fun_prop

@[fun_prop] theorem poly_endpointsOK : PolyT (fun p : List Bool × List Demand => endpointsOK p.1 p.2) := by
  unfold endpointsOK
  fun_prop

@[fun_prop] theorem poly_rowKey : PolyT (fun p : List Bool × List Demand × List Demand => rowKey p.1 p.2.1 p.2.2) := by
  unfold rowKey
  fun_prop

@[fun_prop] theorem poly_portsOK : PolyT
    (fun p : List (List Bool) × List ℕ × List (ℕ × ℕ) => portsOK p.1 p.2.1 p.2.2) := by
  unfold portsOK
  fun_prop

@[fun_prop] theorem poly_conditionsOK : PolyT
    (fun p : List Arc × List ℕ × List (ℕ × ℕ) => conditionsOK p.1 p.2.1 p.2.2) := by
  unfold conditionsOK
  fun_prop

@[fun_prop] theorem poly_childAccept : PolyT (fun p : Factors × List (ℕ × ℕ) × Child => childAccept p.1 p.2.1 p.2.2) := by
  unfold childAccept
  fun_prop

@[fun_prop] theorem poly_groupAccept : PolyT (fun p : Factors × Group × List ℕ => groupAccept p.1 p.2.1 p.2.2) := by
  unfold groupAccept
  fun_prop

@[fun_prop] theorem poly_word : PolyT (fun p : List Unit × ℕ => labelWord p.1 p.2) :=
  PolyT.toWord' (Unary.of_length (w := Prod.fst) (by fun_prop)) (by fun_prop)

@[fun_prop] theorem poly_label : PolyT (fun p : List Unit × Group × ℕ × List ℕ => label p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold label
  fun_prop

@[fun_prop] theorem poly_join {f : α → Option (Option β)} (hf : PolyT f) :
    PolyT (fun p => (f p).join) := by
  exact PolyT.optionBind (f := fun (_ : α) (o : Option β) => o) (by fun_prop) hf

@[fun_prop] theorem poly_integerBit : PolyT integerBit := by unfold integerBit; fun_prop

@[fun_prop] theorem poly_memberAnswer : PolyT (fun p : Record × CountingQuery.NodeFields => memberAnswer p.1 p.2) := by
  unfold memberAnswer
  fun_prop

@[fun_prop] theorem poly_weightAnswer : PolyT (fun p : Record × CountingQuery.NodeFields => weightAnswer p.1 p.2) := by
  unfold weightAnswer
  fun_prop

private theorem poly_pairGuard : PolyT (fun p : Record × CountingQuery.PairFields =>
    decide (p.2.1.1 < p.1.2.2.length ∧ p.2.1.2 < p.1.2.2.length ∧ p.2.1.1 ≠ p.2.1.2)) :=
  PolyT.decide_and (by fun_prop) (PolyT.decide_and (by fun_prop) (PolyT.decide_ne (by fun_prop) (by fun_prop)))

@[fun_prop] theorem poly_interactionAnswer : PolyT
    (fun p : Record × CountingQuery.PairFields => interactionAnswer p.1 p.2) := by
  unfold interactionAnswer
  refine PolyT.ite' poly_pairGuard ?_ (PolyT.const none)
  fun_prop

@[fun_prop] theorem poly_factorAnswer : PolyT (fun p : Record × CountingQuery.PairFields => factorAnswer p.1 p.2) := by
  unfold factorAnswer
  refine PolyT.ite' poly_pairGuard ?_ (PolyT.const none)
  refine PolyT.ite' (PolyT.decide_eq (by fun_prop) (by fun_prop)) ?_ (PolyT.const none)
  fun_prop

@[fun_prop] theorem poly_answer : PolyT answer := by unfold answer; fun_prop

instance program_isPolyT : IsPolyT program where
  enc := (inferInstance : Enc ((Record × CountingQuery.Wire) ⊕ Option ℤ))
  carried := (inferInstance : Carried ((Record × CountingQuery.Wire) ⊕ Option ℤ))
  init := by change PolyT (fun p => Sum.inl p); fun_prop
  step := by
    change PolyT (fun s : (Record × CountingQuery.Wire) ⊕ Option ℤ =>
      s.elim (fun p => (Sum.inr (answer p) : (Record × CountingQuery.Wire) ⊕ Option ℤ)) Sum.inr)
    fun_prop
  out := by
    change PolyT (fun s : (Record × CountingQuery.Wire) ⊕ Option ℤ => s.elim (fun _ => none) id)
    fun_prop

end DSPP.Sparse.CountingProvider
