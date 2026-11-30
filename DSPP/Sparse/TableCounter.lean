import DSPP.Logarithmic.TableEnumeration

namespace DSPP.Sparse

/-- A crossing variable identifies a directed arc by its position in a shared alphabet.
A child receives a lookup containing just the identifiers for its ports. -/
structure EndpointQuery (children crossings alphabet : ℕ) where
  ports : Fin children → List (Fin crossings)
  localAccept : Fin children → (Fin crossings → Option (Fin alphabet)) → Bool

namespace EndpointQuery

variable {children crossings alphabet : ℕ}

abbrev Assignment (crossings alphabet : ℕ) := Fin crossings → Fin alphabet

def localSetting (Q : EndpointQuery children crossings alphabet)
    (a : Fin children) (z : Assignment crossings alphabet) (j : Fin crossings) :
    Option (Fin alphabet) :=
  if j ∈ Q.ports a then some (z j) else none

def accepts (Q : EndpointQuery children crossings alphabet)
    (z : Assignment crossings alphabet) : Bool :=
  (List.finRange children).all fun a => Q.localAccept a (Q.localSetting a z)

theorem accepts_spec (Q : EndpointQuery children crossings alphabet)
    (z : Assignment crossings alphabet) :
    Q.accepts z = true ↔ ∀ a, Q.localAccept a (Q.localSetting a z) = true := by
  simp [accepts, List.all_eq_true]

/-- The specification counts each common assignment once. This expression is only used
in the correctness contract for a counter. -/
def exactValue (Q : EndpointQuery children crossings alphabet) : ℕ :=
  (Finset.univ.filter fun z => Q.accepts z = true).card

theorem exactValue_pos (Q : EndpointQuery children crossings alphabet) :
    0 < Q.exactValue ↔ ∃ z, Q.accepts z = true := by
  rw [exactValue, Finset.card_pos]
  simp [Finset.Nonempty]

def totalPorts (Q : EndpointQuery children crossings alphabet) : ℕ :=
  ((List.finRange children).map fun a => (Q.ports a).length).sum

end EndpointQuery

/-- The evaluator makes one counter call per qualifying abstract pattern. An exact
implementation and its quantitative cost are separate integration requirements. -/
abbrev EndpointCounter := {children crossings alphabet : ℕ} →
  EndpointQuery children crossings alphabet → ℕ

def EndpointCounter.Exact (counter : EndpointCounter) : Prop :=
  ∀ {children crossings alphabet : ℕ} (Q : EndpointQuery children crossings alphabet),
    counter Q = Q.exactValue

/-- Used for binary joins, where the direct product has at most `2 * width` factors. -/
def EndpointCounter.direct : EndpointCounter := fun Q => Q.exactValue

theorem EndpointCounter.direct_exact : EndpointCounter.direct.Exact := by
  intro _ _ _ _
  rfl

theorem EndpointCounter.pos_iff (counter : EndpointCounter) (h : counter.Exact)
    {children crossings alphabet : ℕ} (Q : EndpointQuery children crossings alphabet) :
    0 < counter Q ↔ ∃ z, Q.accepts z = true := by
  rw [h Q, Q.exactValue_pos]

end DSPP.Sparse
