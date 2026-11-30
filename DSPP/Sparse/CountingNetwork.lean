import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.OfFn

namespace DSPP.Sparse

open scoped BigOperators

/-- The finite set of Boolean words of a prescribed length. Used to specify the
sum and its factorization identities, independently of access to an entry. -/
def bitWords (n : ℕ) : Finset (List Bool) :=
  Finset.univ.image (fun w : Fin n → Bool => List.ofFn w)

@[simp] theorem mem_bitWords {n : ℕ} {w : List Bool} :
    w ∈ bitWords n ↔ w.length = n := by
  simp only [bitWords, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩
    simp
  · intro hn
    subst n
    exact ⟨w.get, List.ofFn_get w⟩

/-- Queries use Boolean membership and three integer-valued data fields. The
same query can be answered without listing every setting of a node. -/
structure CountingNetwork (g : ℕ) where
  length : Fin g → ℕ
  legal : Fin g → List Bool → Bool
  weight : Fin g → List Bool → ℤ
  capacity : Fin g → Fin g → ℕ
  interaction : Fin g → Fin g → List Bool → List Bool → ℤ
  factor : Fin g → Fin g → List Bool → List Bool → ℤ

inductive CountingQuery (g : ℕ) where
  | member (a : Fin g) (word : List Bool)
  | weight (a : Fin g) (word : List Bool)
  | interaction (a b : Fin g) (left right : List Bool)
  | factor (a b : Fin g) (word label : List Bool)

namespace CountingQuery

abbrev NodeFields := ℕ × List Bool
abbrev PairFields := (ℕ × ℕ) × (List Bool × List Bool)

/-- The four wire formats carry ordinary naturals as node indices. -/
abbrev Wire := NodeFields ⊕ (NodeFields ⊕ (PairFields ⊕ PairFields))

variable {g : ℕ}

def encode : CountingQuery g → Wire
  | .member a w => .inl (a.val, w)
  | .weight a w => .inr (.inl (a.val, w))
  | .interaction a b x y => .inr (.inr (.inl ((a.val, b.val), (x, y))))
  | .factor a b w θ => .inr (.inr (.inr ((a.val, b.val), (w, θ))))

def decode : Wire → Option (CountingQuery g)
  | .inl (a, w) =>
    if h : a < g then some (.member ⟨a, h⟩ w) else none
  | .inr (.inl (a, w)) =>
    if h : a < g then some (.weight ⟨a, h⟩ w) else none
  | .inr (.inr (.inl ((a, b), (x, y)))) =>
    if h : a < g ∧ b < g then some (.interaction ⟨a, h.1⟩ ⟨b, h.2⟩ x y) else none
  | .inr (.inr (.inr ((a, b), (w, θ)))) =>
    if h : a < g ∧ b < g then some (.factor ⟨a, h.1⟩ ⟨b, h.2⟩ w θ) else none

@[simp] theorem decode_encode (q : CountingQuery g) : decode q.encode = some q := by
  cases q with
  | member a w => simp [encode, decode, a.isLt]
  | weight a w => simp [encode, decode, a.isLt]
  | interaction a b x y => simp [encode, decode, a.isLt, b.isLt]
  | factor a b w θ => simp [encode, decode, a.isLt, b.isLt]

end CountingQuery

namespace CountingNetwork

variable {g : ℕ} (N : CountingNetwork g)

def settings (a : Fin g) : Finset (List Bool) :=
  (bitWords (N.length a)).filter (fun w => N.legal a w)

@[simp] theorem mem_settings {a : Fin g} {w : List Bool} :
    w ∈ N.settings a ↔ w.length = N.length a ∧ N.legal a w = true := by
  simp [settings]

private def legalWord (a : Fin g) (w : List Bool) : Bool :=
  decide (w.length = N.length a) && N.legal a w

private theorem legalWord_iff {a : Fin g} {w : List Bool} :
    N.legalWord a w = true ↔ w ∈ N.settings a := by
  simp [legalWord]

/-- Answer one query using the size metadata and local data fields. Malformed
queries have no answer. This function never constructs a set of settings or labels. -/
def answer : CountingQuery g → Option ℤ
  | .member a w => if w.length = N.length a then some (if N.legal a w then 1 else 0) else none
  | .weight a w => if N.legalWord a w then some (N.weight a w) else none
  | .interaction a b x y =>
    if a ≠ b ∧ N.legalWord a x ∧ N.legalWord b y then some (N.interaction a b x y) else none
  | .factor a b w θ =>
    if a ≠ b ∧ N.legalWord a w ∧ θ.length = N.capacity a b then some (N.factor a b w θ) else none

def wireAnswer (q : CountingQuery.Wire) : Option ℤ :=
  (CountingQuery.decode q).bind N.answer

@[simp] theorem wireAnswer_encode (q : CountingQuery g) : N.wireAnswer q.encode = N.answer q := by
  simp [wireAnswer]

theorem answer_member {a : Fin g} {w : List Bool} (h : w.length = N.length a) :
    N.answer (.member a w) = some (if w ∈ N.settings a then 1 else 0) := by
  simp [answer, h]

theorem answer_weight {a : Fin g} {w : List Bool} (h : w ∈ N.settings a) :
    N.answer (.weight a w) = some (N.weight a w) := by
  simp [answer, (legalWord_iff N).mpr h]

theorem answer_interaction {a b : Fin g} {x y : List Bool} (hab : a ≠ b)
    (hx : x ∈ N.settings a) (hy : y ∈ N.settings b) :
    N.answer (.interaction a b x y) = some (N.interaction a b x y) := by
  simp [answer, hab, (legalWord_iff N).mpr hx, (legalWord_iff N).mpr hy]

theorem answer_factor {a b : Fin g} {w θ : List Bool} (hab : a ≠ b)
    (hw : w ∈ N.settings a) (hθ : θ ∈ bitWords (N.capacity a b)) :
    N.answer (.factor a b w θ) = some (N.factor a b w θ) := by
  simp [answer, hab, (legalWord_iff N).mpr hw, mem_bitWords.mp hθ]

def pairs (g : ℕ) : Finset (Fin g × Fin g) :=
  Finset.univ.filter (fun p => p.1 < p.2)

@[simp] theorem mem_pairs {p : Fin g × Fin g} : p ∈ pairs g ↔ p.1 < p.2 := by
  simp [pairs]

def totalCapacity : ℕ := ∑ a, ∑ b ∈ Finset.univ.erase a, N.capacity a b

def value : ℤ :=
  ∑ z ∈ Fintype.piFinset N.settings,
    (∏ a, N.weight a (z a)) * (∏ p ∈ pairs g, N.interaction p.1 p.2 (z p.1) (z p.2))

structure Valid (P B : ℕ) : Prop where
  positiveLengthBudget : 1 ≤ P
  positiveBitBudget : 1 ≤ B
  lengthBound : ∀ a, N.length a ≤ P
  capacityBound : ∀ a, ∑ b ∈ Finset.univ.erase a, N.capacity a b ≤ P
  symmetricCapacity : ∀ a b, N.capacity a b = N.capacity b a
  symmetricInteraction : ∀ a b, a ≠ b → ∀ x ∈ N.settings a, ∀ y ∈ N.settings b,
    N.interaction b a y x = N.interaction a b x y
  factorization : ∀ a b, a ≠ b → ∀ x ∈ N.settings a, ∀ y ∈ N.settings b,
    N.interaction a b x y =
      ∑ label ∈ bitWords (N.capacity a b), N.factor a b x label * N.factor b a y label
  weightBound : ∀ a, ∀ x ∈ N.settings a, |N.weight a x| < 2 ^ B
  interactionBound : ∀ a b, a ≠ b → ∀ x ∈ N.settings a, ∀ y ∈ N.settings b,
    |N.interaction a b x y| < 2 ^ B
  factorBound : ∀ a b, a ≠ b → ∀ x ∈ N.settings a, ∀ label ∈ bitWords (N.capacity a b),
    |N.factor a b x label| < 2 ^ B

end CountingNetwork
end DSPP.Sparse
