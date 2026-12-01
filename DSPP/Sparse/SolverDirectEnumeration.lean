import DSPP.Sparse.EncodedEndpointQuery

namespace DSPP.Sparse.EndpointQuery

open scoped BigOperators

private theorem foldl_weight {α : Type*} (weight : α → ℕ) (xs : List α) (total : ℕ) :
    xs.foldl (fun acc x => acc + weight x) total = total + (xs.map weight).sum := by
  induction xs generalizing total with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

/-- Traverse one assignment prefix at a time. Each level keeps only a cursor
    through the alphabet and an accumulated count of the completed branches. -/
def sumPrefixes (alphabet : ℕ) :
    (crossings : ℕ) → (Assignment crossings alphabet → ℕ) → ℕ
  | 0, weight => weight Fin.elim0
  | crossings + 1, weight =>
    (List.finRange alphabet).foldl (fun total a =>
      total + sumPrefixes alphabet crossings
        (fun z => weight (Fin.consEquiv (fun _ => Fin alphabet) (a, z)))) 0

theorem sumPrefixes_eq_sum (alphabet crossings : ℕ) (weight : Assignment crossings alphabet → ℕ) :
    sumPrefixes alphabet crossings weight = ∑ z : Assignment crossings alphabet, weight z := by
  induction crossings with
  | zero =>
    have h : (Finset.univ : Finset (Assignment 0 alphabet)) = {Fin.elim0} := by
      ext z
      exact ⟨fun _ => Finset.mem_singleton.mpr (funext fun i => i.elim0), fun _ => Finset.mem_univ z⟩
    rw [sumPrefixes, h, Finset.sum_singleton]
  | succ crossings ih =>
    have hRange : (List.finRange alphabet).toFinset = Finset.univ := by ext a; simp
    rw [sumPrefixes, foldl_weight, Nat.zero_add, ← List.sum_toFinset _ (List.nodup_finRange _), hRange]
    simp_rw [ih]
    let e := Fin.consEquiv (fun _ : Fin (crossings + 1) => Fin alphabet)
    calc
      (∑ i : Fin alphabet, ∑ z : Assignment crossings alphabet, weight (e (i, z))) =
        ∑ iz : Fin alphabet × Assignment crossings alphabet, weight (e iz) :=
          (Fintype.sum_prod_type (fun iz : Fin alphabet × Assignment crossings alphabet => weight (e iz))).symm
      _ = ∑ z : Assignment (crossings + 1) alphabet, weight z := Fintype.sum_equiv e _ _ fun _ => rfl

def countPrefixes (alphabet crossings : ℕ) (test : Assignment crossings alphabet → Bool) : ℕ :=
  sumPrefixes alphabet crossings fun z => if test z then 1 else 0

theorem countPrefixes_eq_sum (alphabet crossings : ℕ) (test : Assignment crossings alphabet → Bool) :
    countPrefixes alphabet crossings test = ∑ z : Assignment crossings alphabet, (if test z then 1 else 0) :=
  sumPrefixes_eq_sum _ _ _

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
