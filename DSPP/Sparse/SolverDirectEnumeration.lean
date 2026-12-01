import DSPP.Sparse.EncodedEndpointQuery

namespace DSPP.Sparse.EndpointQuery

open scoped BigOperators

private theorem foldl_weight {α β : Type*} [AddMonoid β] (weight : α → β) (xs : List α) (total : β) :
    xs.foldl (fun acc x => acc + weight x) total = total + (xs.map weight).sum := by
  induction xs generalizing total with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

/-- Traverse one assignment prefix at a time. Each level keeps only a cursor
    through the alphabet and an accumulated count of the completed branches. -/
def sumPrefixes {β : Type*} [Add β] [Zero β] (alphabet : ℕ) :
    (crossings : ℕ) → (Assignment crossings alphabet → β) → β
  | 0, weight => weight Fin.elim0
  | crossings + 1, weight =>
    (List.finRange alphabet).foldl (fun total a =>
      total + sumPrefixes alphabet crossings
        (fun z => weight (Fin.consEquiv (fun _ => Fin alphabet) (a, z)))) 0

theorem sumPrefixes_eq_sum {β : Type*} [AddCommMonoid β] (alphabet crossings : ℕ)
    (weight : Assignment crossings alphabet → β) :
    sumPrefixes alphabet crossings weight = ∑ z : Assignment crossings alphabet, weight z := by
  induction crossings with
  | zero =>
    have h : (Finset.univ : Finset (Assignment 0 alphabet)) = {Fin.elim0} := by
      ext z
      exact ⟨fun _ => Finset.mem_singleton.mpr (funext fun i => i.elim0), fun _ => Finset.mem_univ z⟩
    rw [sumPrefixes, h, Finset.sum_singleton]
  | succ crossings ih =>
    have hRange : (List.finRange alphabet).toFinset = Finset.univ := by ext a; simp
    rw [sumPrefixes, foldl_weight, zero_add, ← List.sum_toFinset _ (List.nodup_finRange _), hRange]
    simp_rw [ih]
    let e := Fin.consEquiv (fun _ : Fin (crossings + 1) => Fin alphabet)
    calc
      (∑ i : Fin alphabet, ∑ z : Assignment crossings alphabet, weight (e (i, z))) =
        ∑ iz : Fin alphabet × Assignment crossings alphabet, weight (e iz) :=
          (Fintype.sum_prod_type (fun iz : Fin alphabet × Assignment crossings alphabet => weight (e iz))).symm
      _ = ∑ z : Assignment (crossings + 1) alphabet, weight z := Fintype.sum_equiv e _ _ fun _ => rfl

theorem sumPrefixes_fst (alphabet crossings : ℕ) (weight : Assignment crossings alphabet → ℕ × ℕ) :
    (sumPrefixes alphabet crossings weight).1 = sumPrefixes alphabet crossings (fun z => (weight z).1) := by
  rw [sumPrefixes_eq_sum, sumPrefixes_eq_sum]
  exact map_sum (AddMonoidHom.fst ℕ ℕ) _ _

theorem sumPrefixes_snd (alphabet crossings : ℕ) (weight : Assignment crossings alphabet → ℕ × ℕ) :
    (sumPrefixes alphabet crossings weight).2 = sumPrefixes alphabet crossings (fun z => (weight z).2) := by
  rw [sumPrefixes_eq_sum, sumPrefixes_eq_sum]
  exact map_sum (AddMonoidHom.snd ℕ ℕ) _ _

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

/-- This counts entries into the recursive routine, including the root and a
    root with no possible next symbol. Each non-root entry has one fold step. -/
def prefixNodes (alphabet : ℕ) : ℕ → ℕ
  | 0 => 1
  | crossings + 1 => 1 + alphabet * prefixNodes alphabet crossings

theorem prefixNodes_fold (alphabet crossings : ℕ) :
    prefixNodes alphabet (crossings + 1) =
      (List.finRange alphabet).foldl (fun entries _ => entries + prefixNodes alphabet crossings) 1 := by
  simp [prefixNodes, foldl_weight]

theorem prefixNodes_le (alphabet crossings : ℕ) :
    prefixNodes alphabet crossings ≤ (crossings + 1) * (alphabet ^ crossings + 1) := by
  by_cases ha : alphabet = 0
  · subst alphabet
    cases crossings <;> simp [prefixNodes]
  · have hpos : 0 < alphabet := Nat.pos_of_ne_zero ha
    have h (x : ℕ) : prefixNodes alphabet x ≤ (x + 1) * alphabet ^ x := by
      induction x with
      | zero => simp [prefixNodes]
      | succ x ih =>
        have hOne : 1 ≤ alphabet ^ (x + 1) := Nat.one_le_pow _ _ hpos
        calc
          _ ≤ 1 + alphabet * ((x + 1) * alphabet ^ x) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _
          _ = 1 + (x + 1) * alphabet ^ (x + 1) := by rw [pow_succ]; ac_rfl
          _ ≤ (x + 1) * alphabet ^ (x + 1) + alphabet ^ (x + 1) := by omega
          _ = (x + 1 + 1) * alphabet ^ (x + 1) := by ring
    exact (h crossings).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

/-- In a frame that has processed only the listed branches, the accumulator
    stays below the number of complete suffixes of that frame. -/
theorem prefixAccumulator_le (alphabet crossings : ℕ) (xs : List (Fin alphabet))
    (hxs : xs.length ≤ alphabet) (test : Assignment (crossings + 1) alphabet → Bool) :
    xs.foldl (fun total a =>
      total + countPrefixes alphabet crossings
        (fun z => test (Fin.consEquiv (fun _ => Fin alphabet) (a, z)))) 0 ≤
      alphabet ^ (crossings + 1) := by
  classical
  let weight (i : Fin alphabet) := countPrefixes alphabet crossings
    (fun z => test (Fin.consEquiv (fun _ => Fin alphabet) (i, z)))
  have hw (i : Fin alphabet) : weight i ≤ alphabet ^ crossings := by
    unfold weight
    rw [countPrefixes_eq_sum]
    calc
      _ ≤ ∑ _ : Assignment crossings alphabet, 1 := Finset.sum_le_sum fun z _ => by split <;> decide
      _ = _ := by simp [Assignment]
  change xs.foldl (fun total i => total + weight i) 0 ≤ _
  rw [foldl_weight, Nat.zero_add, pow_succ]
  have hb (ys : List (Fin alphabet)) : (ys.map weight).sum ≤ ys.length * alphabet ^ crossings := by
    induction ys with
    | nil => simp
    | cons i ys ih =>
      simpa only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
        using Nat.add_le_add (hw i) ih
  rw [Nat.mul_comm]
  exact (hb xs).trans (Nat.mul_le_mul_right _ hxs)

theorem prefixAccumulator_size_le (alphabet crossings root : ℕ) (hRoot : crossings + 1 ≤ root)
    (xs : List (Fin alphabet)) (hxs : xs.length ≤ alphabet)
    (test : Assignment (crossings + 1) alphabet → Bool) :
    (xs.foldl (fun total a =>
      total + countPrefixes alphabet crossings
        (fun z => test (Fin.consEquiv (fun _ => Fin alphabet) (a, z)))) 0).size ≤ alphabet * root + 1 := by
  apply Nat.size_le.mpr
  calc
    _ ≤ alphabet ^ (crossings + 1) := prefixAccumulator_le alphabet crossings xs hxs test
    _ ≤ (2 ^ alphabet) ^ (crossings + 1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ ≤ 2 ^ (alphabet * root) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hRoot)
    _ < _ := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

end DSPP.Sparse.EndpointQuery
