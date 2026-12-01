import DSPP.Sparse.CountingProviderRecord
import DSPP.Sparse.SolverNetworkWork

namespace DSPP.Sparse.CountingProvider

open Groundwork

private theorem size_list_power {α : Type} [HasSize α] (items : List α) {X c m d : ℕ}
    (hX : 1 ≤ X) (hCount : items.length ≤ X ^ m) (hItem : ∀ a ∈ items, size a ≤ c * X ^ d) :
    size items ≤ (c + 2) * X ^ (m + d) := by
  have hSum (xs : List α) (h : ∀ a ∈ xs, size a ≤ c * X ^ d) :
      (xs.map fun a => size a + 1).sum ≤ xs.length * (c * X ^ d + 1) := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have ha := h a (by simp)
      have hs := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  have hBase (e : ℕ) : 1 ≤ X ^ e := Nat.one_le_pow _ _ (by omega)
  have hCost : c * X ^ d + 1 ≤ (c + 1) * X ^ d := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left (hBase d) _
  rw [size_list]
  calc
    _ ≤ items.length * (c * X ^ d + 1) + 1 := Nat.add_le_add_right (hSum items hItem) _
    _ ≤ X ^ m * ((c + 1) * X ^ d) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul hCount hCost) _
    _ = (c + 1) * X ^ (m + d) + 1 := by rw [pow_add]; ring
    _ ≤ (c + 1) * X ^ (m + d) + X ^ (m + d) := Nat.add_le_add_left (hBase _) _
    _ = _ := by ring

private theorem size_fin_le {n X : ℕ} (i : Fin n) (h : n ≤ X) : size i.val ≤ X := by
  have hs : i.val.size ≤ i.val := Nat.size_le.mpr Nat.lt_two_pow_self
  have hi := i.isLt
  rw [size_nat]
  omega

private theorem size_exported_index {n b : ℕ} (i : Fin n) (h : n ≤ b) : size i.val ≤ b + 1 := by
  exact size_fin_le i (by omega)

private theorem size_endCode {n x b : ℕ} (hn : n ≤ b) (hx : x ≤ b) (e : EncodedEnd n x) :
    size (endCode e) ≤ 3 * (b + 1) := by
  cases e with
  | fixed v => have := size_exported_index v hn; simp only [endCode, size_inl]; omega
  | tail j => have := size_exported_index j hx; simp only [endCode, size_inl, size_inr]; omega
  | head j => have := size_exported_index j hx; simp only [endCode, size_inr]; omega

theorem metadata_size_le {n k c x a g b : ℕ} (Q : PreparedQueries n k c x a g)
    (h : Q.plan.Fits Q.factors b) (hWidth : Q.width ≤ b) :
    size (withoutRows (encode Q)) ≤ 52 * (b + 1) ^ 4 := by
  let X := b + 1
  have hX : 1 ≤ X := by dsimp [X]; omega
  have hXb : b ≤ X := by dsimp [X]; omega
  have hXpow {e f : ℕ} (h : e ≤ f) : X ^ e ≤ X ^ f := Nat.pow_le_pow_right (by omega) h
  have h12 : X ≤ X ^ 2 := by simpa using hXpow (by decide : 1 ≤ 2)
  have h24 : X ^ 2 ≤ X ^ 4 := hXpow (by decide)
  have h34 : X ^ 3 ≤ X ^ 4 := hXpow (by decide)
  have unarySize {α : Type} [HasSize α] (xs : List α) (hLen : xs.length ≤ b)
      (hElt : ∀ v ∈ xs, size v = 1) : size xs ≤ 3 * X := by
    simpa using (size_list_power (X := X) (c := 1) (m := 1) (d := 0) xs hX
      (by simpa using hLen.trans hXb) (fun v hv => by simp [hElt v hv]))
  have finListSize {q : ℕ} (hq : q ≤ b) (xs : List (Fin q)) (hLen : xs.length ≤ b) :
      size (xs.map Fin.val) ≤ 3 * X ^ 2 := by
    simpa using (size_list_power (X := X) (c := 1) (m := 1) (d := 1) (xs.map Fin.val) hX
      (by simpa using hLen.trans hXb) (fun v hv => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
        simpa [X] using size_exported_index i hq))
  have hUnary : size (encode Q).1 ≤ 3 * X := by
    apply unarySize
    · simpa [encode] using hWidth
    · intro v _
      exact size_unit v
  have hArc (p : Fin n × Fin n) : size (p.1.val, p.2.val) ≤ 2 * X := by
    have h1 := size_exported_index p.1 h.vertices
    have h2 := size_exported_index p.2 h.vertices
    simp only [size_nat] at h1 h2
    simp only [size_prod, size_nat, X]
    omega
  have hArcs : size (encode Q).2.1.1 ≤ 4 * X ^ 2 := by
    apply size_list_power (c := 2) (m := 1) (d := 1) _ hX
    · simpa [encode] using h.alphabet.trans hXb
    · intro v hv
      change v ∈ List.ofFn _ at hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      simpa using hArc (Q.factors.arcs.get i)
  have hAllowed : size (encode Q).2.1.2.1 ≤ 5 * X ^ 2 := by
    apply size_list_power (c := 3) (m := 1) (d := 1) _ hX
    · simpa [encode] using h.crossings.trans hXb
    · intro v hv
      change v ∈ List.ofFn _ at hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      simpa using unarySize (Q.factors.allowed.get i).toList (by simpa using h.alphabet) (fun x _ => size_bool x)
  have hChild (i : Fin c) : size (childRecord (Q.factors.children.get i)) ≤ 15 * X ^ 2 := by
    let child := Q.factors.children.get i
    have hMask := unarySize child.mask.toList (by simpa using h.vertices) (fun x _ => size_bool x)
    have hPorts := finListSize h.crossings child.ports (h.ports i)
    have hTemplates : size (childRecord child).2.2 ≤ 9 * X ^ 2 := by
      apply size_list_power (c := 7) (m := 1) (d := 1) _ hX
      · simpa [childRecord, child] using (h.templates i).trans hXb
      · intro v hv
        unfold childRecord at hv
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hv
        have h1 := size_exported_index t.1 h.roles
        have h2 := size_endCode h.vertices h.crossings t.2.1
        have h3 := size_endCode h.vertices h.crossings t.2.2
        simp only [size_nat] at h1
        simp only [size_prod, size_nat, pow_one]
        dsimp [X]
        omega
    change size child.mask.toList + (size (child.ports.map Fin.val) + size (childRecord child).2.2) ≤ _
    omega
  have hChildren : size (encode Q).2.1.2.2.1 ≤ 17 * X ^ 3 := by
    apply size_list_power (c := 15) (m := 1) (d := 2) _ hX
    · simpa [encode] using h.children.trans hXb
    · intro v hv
      change v ∈ List.ofFn _ at hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      exact hChild i
  have hDemand : size (encode Q).2.1.2.2.2.1 ≤ 5 * X ^ 4 := by
    apply size_list_power (c := 3) (m := 3) (d := 1) _ hX
    · have hKn := Nat.mul_le_mul (Nat.mul_le_mul (h.roles.trans hXb) (h.vertices.trans hXb)) (h.vertices.trans hXb)
      simpa [encode, pow_succ] using hKn
    · intro v hv
      change v ∈ (EncodedFactors.demandAlphabet n k).map demandCode at hv
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hv
      have h1 := size_exported_index t.1 h.roles
      have h2 := size_exported_index t.2.1 h.vertices
      have h3 := size_exported_index t.2.2 h.vertices
      simp only [size_nat] at h1 h2 h3
      simp only [demandCode, size_prod, size_nat, pow_one]
      dsimp [X]
      omega
  have hConditions : size (encode Q).2.1.2.2.2.2.2 ≤ 4 * X ^ 2 := by
    apply size_list_power (c := 2) (m := 1) (d := 1) _ hX
    · simpa [encode] using h.conditions.trans hXb
    · intro v hv
      change v ∈ Q.factors.conditions.map _ at hv
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv
      have h1 := size_exported_index p.1 h.crossings
      have h2 := size_exported_index p.2 h.alphabet
      simp only [size_nat] at h1 h2
      simp only [size_prod, size_nat, pow_one]
      dsimp [X]
      omega
  have hGroup (i : Fin g) : size (groupRecord Q.plan i) ≤ 11 * X ^ 3 := by
    have hScope := finListSize h.crossings (Q.plan.scope.get i) (h.scope i)
    have hMember := finListSize h.children (Q.plan.members.get i) (h.members i)
    have hShared : size (groupRecord Q.plan i).2.2 ≤ 5 * X ^ 3 := by
      apply size_list_power (c := 3) (m := 1) (d := 2) _ hX
      · simpa [groupRecord] using h.groups.trans hXb
      · intro v hv
        unfold groupRecord at hv
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
        exact finListSize h.crossings _ (h.shared i j)
    have h23 : X ^ 2 ≤ X ^ 3 := hXpow (by decide)
    simp only [groupRecord, size_prod] at hShared ⊢
    omega
  have hGroups : size (encode Q).2.2 ≤ 13 * X ^ 4 := by
    apply size_list_power (c := 11) (m := 1) (d := 3) _ hX
    · simpa [encode] using h.groups.trans hXb
    · intro v hv
      change v ∈ List.ofFn (groupRecord Q.plan) at hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      exact hGroup i
  have hEmpty : size ([] : List (List Bool)) = 1 := rfl
  have hOne : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ (by omega)
  change size (withoutRows (encode Q)) ≤ 52 * X ^ 4
  simp only [withoutRows, size_prod, hEmpty]
  omega

theorem metadata_footprint_le {n k c x a g b : ℕ} (Q : PreparedQueries n k c x a g)
    (h : Q.plan.Fits Q.factors b) (hWidth : Q.width ≤ b) :
    len (encode Q) + 2 * size (encode Q) ≤
      468 * (b + 1) ^ 4 + 3 * len (positiveKeys Q.factors.rows) := by
  have hSize := metadata_size_le Q h hWidth
  have hLen := Carried.le (withoutRows (encode Q))
  have hSplit := record_footprint_le (encode Q)
  have hRows : rows (encode Q) = positiveKeys Q.factors.rows := rfl
  rw [hRows] at hSplit
  omega

theorem metadata_footprint_power {n k c x a g b N A R dimExp rowExp : ℕ}
    (Q : PreparedQueries n k c x a g) (h : Q.plan.Fits Q.factors b) (hWidth : Q.width ≤ b)
    (hDimension : b + 1 ≤ A * (N + 2) ^ dimExp)
    (hRows : len (positiveKeys Q.factors.rows) ≤ R * (N + 2) ^ rowExp) :
    len (encode Q) + 2 * size (encode Q) ≤
      (468 * A ^ 4 + 3 * R) * (N + 2) ^ max (4 * dimExp) rowExp := by
  let base := N + 2
  let exp := max (4 * dimExp) rowExp
  have hBase : 0 < base := by dsimp [base]; omega
  have hDim : (b + 1) ^ 4 ≤ A ^ 4 * base ^ (4 * dimExp) := by
    calc
      _ ≤ (A * base ^ dimExp) ^ 4 := Nat.pow_le_pow_left hDimension _
      _ = _ := by rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm dimExp 4]
  have hD : base ^ (4 * dimExp) ≤ base ^ exp := Nat.pow_le_pow_right hBase (le_max_left _ _)
  have hR : base ^ rowExp ≤ base ^ exp := Nat.pow_le_pow_right hBase (le_max_right _ _)
  apply (metadata_footprint_le Q h hWidth).trans
  rw [Nat.add_mul, Nat.mul_assoc 468, Nat.mul_assoc 3]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (hDim.trans (Nat.mul_le_mul_left _ hD)))
    (Nat.mul_le_mul_left _ (hRows.trans (Nat.mul_le_mul_left _ hR)))

end DSPP.Sparse.CountingProvider
