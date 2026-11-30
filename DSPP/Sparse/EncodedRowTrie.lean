import Mathlib.Data.List.Basic

namespace DSPP.Sparse

/-- Positive table rows in a persistent binary trie. Inserting a row changes
only the nodes on its key path. An empty key may itself denote a positive row. -/
inductive EncodedRowTrie where
  | empty
  | branch (present : Bool) (zero one : EncodedRowTrie)

namespace EncodedRowTrie

/-- The result carries the number of visited nodes, including a failed visit. -/
def lookup : EncodedRowTrie → List Bool → Bool × ℕ
  | .empty, _ => (false, 1)
  | .branch present _ _, [] => (present, 1)
  | .branch _ zero one, bit :: bits =>
    let result := lookup (if bit then one else zero) bits
    (result.1, result.2 + 1)

def insert : List Bool → EncodedRowTrie → EncodedRowTrie
  | [], .empty => .branch true .empty .empty
  | [], .branch _ zero one => .branch true zero one
  | false :: bits, .empty => .branch false (insert bits .empty) .empty
  | true :: bits, .empty => .branch false .empty (insert bits .empty)
  | false :: bits, .branch present zero one => .branch present (insert bits zero) one
  | true :: bits, .branch present zero one => .branch present zero (insert bits one)

theorem lookup_work (t : EncodedRowTrie) (key : List Bool) :
    (t.lookup key).2 ≤ key.length + 1 := by
  induction key generalizing t with
  | nil => cases t <;> simp [lookup]
  | cons bit bits ih =>
    cases t with
    | empty => simp [lookup]
    | branch present zero one =>
      simpa [lookup, Nat.add_assoc] using Nat.add_le_add_right (ih (if bit then one else zero)) 1

@[simp] theorem lookup_insert (key target : List Bool) (t : EncodedRowTrie) :
    ((t.insert key).lookup target).1 = (decide (key = target) || (t.lookup target).1) := by
  induction key generalizing target t with
  | nil => cases t <;> cases target <;> simp [insert, lookup]
  | cons bit bits ih =>
    cases bit <;> cases t <;> cases target <;> simp [insert, lookup]
    all_goals rename_i bit target
    all_goals cases bit <;> simp [lookup, ih]

def ofKeys : List (List Bool) → EncodedRowTrie
  | [] => .empty
  | k :: ks => (ofKeys ks).insert k

@[simp] theorem lookup_ofKeys (ks : List (List Bool)) (key : List Bool) :
    ((ofKeys ks).lookup key).1 = true ↔ key ∈ ks := by
  induction ks with
  | nil => simp [ofKeys, lookup]
  | cons k ks ih =>
    simp only [ofKeys, lookup_insert, Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

end EncodedRowTrie
end DSPP.Sparse
