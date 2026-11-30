import DSPP.Basic

open Classical

namespace DSPP.Logarithmic

variable {V : Type*} [DecidableEq V]

/-- A full binary partition of a nonempty mask. The node predicate applies at every vertex of
the tree. The leaf predicate describes when recursion stops. -/
inductive MaskTree (Node Leaf : Finset V → Prop) : Finset V → Type _
  | leaf {U} (nonempty : U.Nonempty) (node : Node U) (leaf : Leaf U) : MaskTree Node Leaf U
  | split {U A B} (node : Node U) (disjoint : Disjoint A B) (cover : A ∪ B = U)
      (left : MaskTree Node Leaf A) (right : MaskTree Node Leaf B) : MaskTree Node Leaf U

namespace MaskTree

variable {Node Leaf Leaf' : Finset V → Prop} {U A B : Finset V}

theorem nonempty (T : MaskTree Node Leaf U) : U.Nonempty := by
  induction T with
  | leaf h _ _ => exact h
  | split _ _ h _ _ ih _ =>
    rw [← h]
    exact ih.mono Finset.subset_union_left

theorem split_child_cards (hd : Disjoint A B) (he : A ∪ B = U)
    (L : MaskTree Node Leaf A) (R : MaskTree Node Leaf B) :
    A.card < U.card ∧ B.card < U.card := by
  have hA := Finset.card_pos.mpr L.nonempty
  have hB := Finset.card_pos.mpr R.nonempty
  rw [← he, Finset.card_union_of_disjoint hd]
  omega

def nodeCount : {U : Finset V} → MaskTree Node Leaf U → ℕ
  | _, .leaf .. => 1
  | _, .split _ _ _ L R => nodeCount L + nodeCount R + 1

theorem nodeCount_bound (T : MaskTree Node Leaf U) : T.nodeCount + 1 ≤ 2 * U.card := by
  induction T with
  | leaf h _ _ =>
    have hc := Finset.card_pos.mpr h
    simp [nodeCount]
    omega
  | split _ hd he _ _ ih₁ ih₂ =>
    simp only [nodeCount]
    rw [← he, Finset.card_union_of_disjoint hd]
    omega

def graft : {U : Finset V} → MaskTree Node Leaf U → (∀ S, S.Nonempty → Node S → Leaf S →
    MaskTree Node Leaf' S) → MaskTree Node Leaf' U
  | _, .leaf hn hN hL, replace => replace _ hn hN hL
  | _, .split hN hd he L R, replace => .split hN hd he (graft L replace) (graft R replace)

theorem exists_graft (T : MaskTree Node Leaf U) (replace : ∀ S, S.Nonempty → Node S → Leaf S →
    Nonempty (MaskTree Node Leaf' S)) : Nonempty (MaskTree Node Leaf' U) :=
  ⟨T.graft fun S hn hN hL => Classical.choice (replace S hn hN hL)⟩

theorem combine (hN : Node U) (hd : Disjoint A B) (he : A ∪ B = U)
    (left : A.Nonempty → Nonempty (MaskTree Node Leaf A))
    (right : B.Nonempty → Nonempty (MaskTree Node Leaf B))
    (hn : U.Nonempty) : Nonempty (MaskTree Node Leaf U) := by
  by_cases ha : A.Nonempty
  · by_cases hb : B.Nonempty
    · obtain ⟨L⟩ := left ha
      obtain ⟨R⟩ := right hb
      exact ⟨.split hN hd he L R⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hb, Finset.union_empty] at he
      exact he ▸ left ha
  · rw [Finset.not_nonempty_iff_eq_empty.mp ha, Finset.empty_union] at he
    exact he ▸ right (he ▸ hn)

/-- Split a sequence of successive suffixes, suppressing empty cells. -/
theorem peel (m : ℕ) (part suffix : ℕ → Finset V)
    (split_at : ∀ j < m, Disjoint (part j) (suffix (j + 1)) ∧
      part j ∪ suffix (j + 1) = suffix j)
    (nodes : ∀ j < m, Node (suffix j))
    (finish_part : ∀ j < m, (part j).Nonempty → Nonempty (MaskTree Node Leaf (part j)))
    (finish_last : (suffix m).Nonempty → Nonempty (MaskTree Node Leaf (suffix m))) :
    (suffix 0).Nonempty → Nonempty (MaskTree Node Leaf (suffix 0)) := by
  induction m generalizing part suffix with
  | zero => exact finish_last
  | succ m ih =>
    have h₀ : 0 < m + 1 := Nat.zero_lt_succ _
    obtain ⟨hd, he⟩ := split_at 0 h₀
    apply combine (nodes 0 h₀) hd he (finish_part 0 h₀)
    apply ih (fun j => part (j + 1)) (fun j => suffix (j + 1))
    · exact fun j hj => split_at (j + 1) (by omega)
    · exact fun j hj => nodes (j + 1) (by omega)
    · exact fun j hj => finish_part (j + 1) (by omega)
    · exact finish_last

end MaskTree

end DSPP.Logarithmic
