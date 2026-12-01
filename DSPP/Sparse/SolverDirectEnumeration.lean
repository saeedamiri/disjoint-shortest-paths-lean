import DSPP.Sparse.SolverJoin

namespace DSPP.Sparse.EndpointQuery

open scoped BigOperators

/-- Sum a Boolean predicate one prefix at a time. Each recursive level ranges
    over single symbols, so no complete assignment table needs to be stored. -/
def countPrefixes (alphabet : ℕ) :
    (crossings : ℕ) → (Assignment crossings alphabet → Bool) → ℕ
  | 0, test => if test Fin.elim0 then 1 else 0
  | crossings + 1, test =>
    ∑ a : Fin alphabet, countPrefixes alphabet crossings
      (fun z => test (Fin.consEquiv (fun _ => Fin alphabet) (a, z)))

theorem countPrefixes_eq_sum (alphabet crossings : ℕ) (test : Assignment crossings alphabet → Bool) :
    countPrefixes alphabet crossings test = ∑ z : Assignment crossings alphabet, (if test z then 1 else 0) := by
  induction crossings with
  | zero =>
    have h : (Finset.univ : Finset (Assignment 0 alphabet)) = {Fin.elim0} := by
      ext z
      exact ⟨fun _ => Finset.mem_singleton.mpr (funext fun i => i.elim0), fun _ => Finset.mem_univ z⟩
    rw [countPrefixes, h, Finset.sum_singleton]
  | succ crossings ih =>
    rw [countPrefixes]
    simp_rw [ih]
    let e := Fin.consEquiv (fun _ : Fin (crossings + 1) => Fin alphabet)
    let f : Assignment (crossings + 1) alphabet → ℕ := fun z => if test z then 1 else 0
    calc
      (∑ i : Fin alphabet, ∑ z : Assignment crossings alphabet, f (e (i, z))) =
        ∑ iz : Fin alphabet × Assignment crossings alphabet, f (e iz) :=
          (Fintype.sum_prod_type (fun iz : Fin alphabet × Assignment crossings alphabet => f (e iz))).symm
      _ = ∑ z : Assignment (crossings + 1) alphabet, f z := Fintype.sum_equiv e _ _ fun _ => rfl

def directCount {children crossings alphabet : ℕ} (Q : EndpointQuery children crossings alphabet) : ℕ :=
  countPrefixes alphabet crossings Q.accepts

theorem directCount_exact {children crossings alphabet : ℕ} (Q : EndpointQuery children crossings alphabet) :
    directCount Q = Q.exactValue := by
  rw [directCount, countPrefixes_eq_sum, exactValue, Finset.card_eq_sum_ones, Finset.sum_filter]

theorem exactValue_le_assignments {children crossings alphabet : ℕ} (Q : EndpointQuery children crossings alphabet) :
    Q.exactValue ≤ alphabet ^ crossings := by
  calc
    _ ≤ Fintype.card (Assignment crossings alphabet) := Finset.card_filter_le _ _
    _ = _ := by simp [Assignment]

theorem directCount_size_le {children crossings alphabet : ℕ} (Q : EndpointQuery children crossings alphabet) :
    (directCount Q).size ≤ alphabet * crossings + 1 := by
  rw [directCount_exact]
  apply Nat.size_le.mpr
  calc
    Q.exactValue ≤ alphabet ^ crossings := Q.exactValue_le_assignments
    _ ≤ (2 ^ alphabet) ^ crossings := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ < 2 ^ (alphabet * crossings + 1) := by
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

end DSPP.Sparse.EndpointQuery
