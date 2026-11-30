import DSPP.Sparse.TableEvaluator
import Mathlib.Data.List.Lex
import Mathlib.Data.Finset.Sort

namespace DSPP.Sparse

open Logarithmic

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {G : Instance V k}

private def sortOnCertified {α β : Type*} [LinearOrder β] (f : α → β) (hf : Function.Injective f)
    (s : Finset α) : { as : List α // ∀ a, a ∈ as ↔ a ∈ s } :=
  let r : α → α → Prop := fun a b => f a ≤ f b
  letI : DecidableRel r := fun a b => inferInstanceAs (Decidable (f a ≤ f b))
  letI : IsTrans α r := ⟨fun _ _ _ a b => le_trans a b⟩
  letI : Std.Antisymm r := ⟨fun _ _ a b => hf (le_antisymm a b)⟩
  letI : Std.Total r := ⟨fun a b => le_total (f a) (f b)⟩
  ⟨s.sort r, fun _ => Finset.mem_sort r⟩

private def sortOn {α β : Type*} [LinearOrder β] (f : α → β) (hf : Function.Injective f)
    (s : Finset α) : List α := (sortOnCertified f hf s).val

private theorem mem_sortOn {α β : Type*} [LinearOrder β] (f : α → β) (hf : Function.Injective f)
    (s : Finset α) (a : α) : a ∈ sortOn f hf s ↔ a ∈ s := (sortOnCertified f hf s).property a

private def maskKey (input : TableInput G) (A : Finset V) : List Bool :=
  input.vertices.map fun v => decide (v ∈ A)

private theorem maskKey_injective (input : TableInput G) : Function.Injective (maskKey input) := by
  intro A B h
  ext v
  change (input.vertices.map fun v => decide (v ∈ A)) =
    (input.vertices.map fun v => decide (v ∈ B)) at h
  have hv := List.map_inj_left.mp h v (input.vertices_complete v)
  simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp hv

private def splitKey (input : TableInput G) (children : Finset (Finset V)) : List (List Bool) :=
  (sortOn (maskKey input) (maskKey_injective input) children).map (maskKey input)

private theorem splitKey_injective (input : TableInput G) : Function.Injective (splitKey input) := by
  intro A B h
  have hl := List.map_inj_right (maskKey_injective input) |>.mp h
  ext X
  rw [← mem_sortOn (maskKey input) (maskKey_injective input) A X, hl,
    mem_sortOn (maskKey input) (maskKey_injective input) B X]

/-- Search the enumerated splits in a reproducible order, using only masks and the
supplied vertex order. The keys are lists of characteristic bits. -/
def orderedSplits (input : TableInput G) (T : Comparisons V k) (U : Finset V) :
    List (Finset (Finset V)) := sortOn (splitKey input) (splitKey_injective input) (T.inputSplits U)

theorem mem_orderedSplits (input : TableInput G) (T : Comparisons V k) (U : Finset V)
    (children : Finset (Finset V)) : children ∈ orderedSplits input T U ↔ children ∈ T.inputSplits U :=
  mem_sortOn _ _ _ _

theorem orderedSplits_length (input : TableInput G) (T : Comparisons V k) (U : Finset V) :
    (orderedSplits input T U).length = (T.inputSplits U).card := by
  simp only [orderedSplits, sortOn, sortOnCertified, Finset.length_sort]

end DSPP.Sparse
