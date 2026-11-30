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
      1 + n + ((F.children.get i).ports.length + 1) * w +
        ((F.children.get i).templates.length + 1) * (3 * w + 2)) +
    (F.conditions.length + 1) * (2 * w + 1) +
    (∑ i : Fin g, ((P.members.get i).length + (P.scope.get i).length + 2) * w) +
    (∑ i : Fin g, ∑ j : Fin g, (((P.shared.get i).get j).length + 1) * w)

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
  have hChild : (∑ i : Fin c, 1 + n + ((F.children.get i).ports.length + 1) * w +
      ((F.children.get i).templates.length + 1) * (3 * w + 2)) ≤ d * child := by
    calc
      _ ≤ ∑ _ : Fin c, child := Finset.sum_le_sum fun i _ => by
        unfold child w
        gcongr
        · exact h.vertices
        · exact h.ports i
        · exact h.templates i
      _ = c * child := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ h.children
  have hMembers : (∑ i : Fin g, ((P.members.get i).length + (P.scope.get i).length + 2) * w) ≤ d * plan := by
    calc
      _ ≤ ∑ _ : Fin g, plan := Finset.sum_le_sum fun i _ => by
        unfold plan
        gcongr
        · exact h.members i
        · exact h.scope i
      _ = g * plan := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ h.groups
  have hShared : (∑ i : Fin g, ∑ j : Fin g, (((P.shared.get i).get j).length + 1) * w) ≤ d * (d * separator) := by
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
  omega

end DSPP.Sparse.PreparedQueries
