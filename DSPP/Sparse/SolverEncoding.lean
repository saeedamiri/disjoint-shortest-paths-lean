import DSPP.Sparse.SolverBitWork
import DSPP.Sparse.SolverNetworkWork

namespace DSPP.Sparse.PreparedQueries

open scoped BigOperators

variable {n k c x a g : ℕ}

/-- Length of the callback input with fixed-width index fields, tagged endpoints,
    delimited lists and the prefix-encoded row trie. The machine separately
    receives the unary network lengths and capacities. -/
def encodingBits (Q : PreparedQueries n k c x a g) (indexWidth : ℕ) : ℕ :=
  let w := indexWidth + 1
  let F := Q.factors
  let P := Q.plan
  Q.factors.rows.bits + 7 * w + 2 * a * w + x * a +
    (∑ i : Fin c,
      (1 + n + ((F.children.get i).ports.length + 1) * w +
        ((F.children.get i).templates.length + 1) * (3 * w + 2))) +
    (F.conditions.length + 1) * (2 * w + 1) +
    (∑ i : Fin g, (((P.members.get i).length + (P.scope.get i).length + 2) * w)) +
    (∑ i : Fin g, ∑ j : Fin g, ((((P.shared.get i).get j).length + 1) * w))

theorem encodingBits_le (Q : PreparedQueries n k c x a g) {d : ℕ} (h : Q.plan.Fits Q.factors d) :
    Q.encodingBits d ≤ Q.factors.rows.bits +
      (7 * (d + 1) + 2 * d * (d + 1) + d * d +
        d * (1 + d + (d + 1) * (d + 1) + (d + 1) * (3 * (d + 1) + 2)) +
        (d + 1) * (2 * (d + 1) + 1) +
        d * ((d + d + 2) * (d + 1)) + d * (d * ((d + 1) * (d + 1)))) := by
  let w := d + 1
  let F := Q.factors
  let P := Q.plan
  let child := 1 + d + w * w + w * (3 * w + 2)
  let plan := (d + d + 2) * w
  let separator := w * w
  have hChild : (∑ i : Fin c, (1 + n + ((F.children.get i).ports.length + 1) * w +
      ((F.children.get i).templates.length + 1) * (3 * w + 2))) ≤ d * child := by
    calc
      _ ≤ ∑ _ : Fin c, child := Finset.sum_le_sum fun i _ => by
        unfold child w
        gcongr <;> first | exact h.vertices | exact h.ports i | exact h.templates i
      _ = c * child := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ h.children
  have hMembers : (∑ i : Fin g, (((P.members.get i).length + (P.scope.get i).length + 2) * w)) ≤ d * plan := by
    calc
      _ ≤ ∑ _ : Fin g, plan := Finset.sum_le_sum fun i _ => by
        unfold plan
        gcongr <;> first | exact h.members i | exact h.scope i
      _ = g * plan := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ h.groups
  have hShared : (∑ i : Fin g, ∑ j : Fin g, ((((P.shared.get i).get j).length + 1) * w)) ≤ d * (d * separator) := by
    calc
      _ ≤ ∑ _ : Fin g, ∑ _ : Fin g, separator := Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (Nat.add_le_add_right (h.shared i j) 1)
      _ = g * (g * separator) := by simp
      _ ≤ _ := Nat.mul_le_mul h.groups (Nat.mul_le_mul_right _ h.groups)
  have hAllowed := Nat.mul_le_mul h.crossings h.alphabet
  have hArcs : 2 * a * w ≤ 2 * d * w := by gcongr; exact h.alphabet
  have hConditions := Nat.mul_le_mul_right (2 * w + 1) (Nat.add_le_add_right h.conditions 1)
  unfold encodingBits
  change F.rows.bits + 7 * w + 2 * a * w + x * a + _ + _ + _ + _ ≤
    F.rows.bits + (7 * w + 2 * d * w + d * d + d * child + w * (2 * w + 1) + d * plan + d * (d * separator))
  dsimp only [F, P, w] at hChild hMembers hShared hConditions hArcs ⊢
  omega

/-- A retained row tape may contain a separate word for every positive key.
    Enumeration and serialization of those words use a quadratic trie budget. -/
def sequentialRowBits (trie : EncodedRowTrie) : ℕ := 9 * (trie.bits + 1) ^ 2

/-- Envelope for the length plus twice the size of the finite provider record.
    The adapter verifies its concrete encoding against these two terms. -/
def sequentialFootprint (Q : PreparedQueries n k c x a g) (d : ℕ) : ℕ :=
  468 * (d + 1) ^ 4 + 3 * sequentialRowBits Q.factors.rows

theorem sequentialFootprint_le_pow (Q : PreparedQueries n k c x a g)
    {N d A B dimExp rowExp : ℕ} (hDim : d + 1 ≤ A * (N + 2) ^ dimExp)
    (hRows : Q.factors.rows.bits + 1 ≤ B * (N + 2) ^ rowExp) :
    Q.sequentialFootprint d ≤ (468 * A ^ 4 + 27 * B ^ 2) *
      (N + 2) ^ max (4 * dimExp) (2 * rowExp) := by
  let base := N + 2
  let exp := max (4 * dimExp) (2 * rowExp)
  have hBase : 0 < base := by unfold base; omega
  have hDim' : (d + 1) ^ 4 ≤ A ^ 4 * base ^ (4 * dimExp) := by
    refine (Nat.pow_le_pow_left hDim 4).trans_eq ?_
    rw [mul_pow, ← pow_mul, Nat.mul_comm dimExp 4]
  have hRows' : (Q.factors.rows.bits + 1) ^ 2 ≤ B ^ 2 * base ^ (2 * rowExp) := by
    refine (Nat.pow_le_pow_left hRows 2).trans_eq ?_
    rw [mul_pow, ← pow_mul, Nat.mul_comm rowExp 2]
  have hD : (d + 1) ^ 4 ≤ A ^ 4 * base ^ exp := hDim'.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hBase (le_max_left _ _)))
  have hR : (Q.factors.rows.bits + 1) ^ 2 ≤ B ^ 2 * base ^ exp := hRows'.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hBase (le_max_right _ _)))
  unfold sequentialFootprint sequentialRowBits
  calc
    _ ≤ 468 * (A ^ 4 * base ^ exp) + 3 * (9 * (B ^ 2 * base ^ exp)) := by gcongr
    _ = _ := by unfold exp base; ring

end DSPP.Sparse.PreparedQueries

namespace DSPP.Sparse.EncodedFactors

def dimensionCoefficient (k limit width groups : ℕ) : ℕ :=
  3 + k + (2 * k + 1) + 3 * limit + width * (limit + 1) + groups

theorem queryEnvelope_le_pow {n k c x a : ℕ} (F : EncodedFactors n k c x a)
    {g b limit width : ℕ} (hA : a ≤ n ^ 2) (hC : c ≤ 2 * k + 1) (hX : x ≤ limit)
    (hb : b ≤ a + 1) (hCond : F.conditions.length ≤ limit)
    (hp : ∀ i, (F.children.get i).ports.length ≤ limit)
    (ht : ∀ i, (F.children.get i).templates.length ≤ width * (limit + 1)) :
    F.queryEnvelope g b + 1 ≤ dimensionCoefficient k limit width g * (n + 2) ^ 2 := by
  let A := k + (2 * k + 1) + 3 * limit + width * (limit + 1) + g
  have hPorts : Finset.univ.sup (fun i => (F.children.get i).ports.length) ≤ limit :=
    Finset.sup_le fun i _ => hp i
  have hTemplates : Finset.univ.sup (fun i => (F.children.get i).templates.length) ≤ width * (limit + 1) :=
    Finset.sup_le fun i _ => ht i
  have hN : n + 2 * n ^ 2 + 3 ≤ 3 * (n + 2) ^ 2 := by nlinarith
  have hBase : 1 ≤ (n + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hMul : A ≤ A * (n + 2) ^ 2 := by simpa using Nat.mul_le_mul_left A hBase
  unfold queryEnvelope dimensionCoefficient
  calc
    _ ≤ n + 2 * n ^ 2 + 3 + A := by dsimp [A]; omega
    _ ≤ 3 * (n + 2) ^ 2 + A * (n + 2) ^ 2 := Nat.add_le_add hN hMul
    _ = _ := by unfold A; ring

end DSPP.Sparse.EncodedFactors
