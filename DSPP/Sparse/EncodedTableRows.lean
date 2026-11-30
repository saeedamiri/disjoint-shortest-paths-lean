import DSPP.Sparse.EncodedFactors
import DSPP.Demands

namespace DSPP.Sparse.EncodedTable

variable {V : Type*} [DecidableEq V] {n k : ℕ}

def mask (index : V ≃ Fin n) (A : Finset V) : Vector Bool n :=
  Vector.ofFn fun i => decide (index.symm i ∈ A)

@[simp] theorem mask_get (index : V ≃ Fin n) (A : Finset V) (v : V) :
    (mask index A).get (index v) = decide (v ∈ A) := by simp [mask]

def demand (index : V ≃ Fin n) (d : Demand V k) : EncodedDemand n k :=
  (d.1, index d.2.1, index d.2.2)

omit [DecidableEq V] in
theorem demand_injective (index : V ≃ Fin n) :
    Function.Injective (demand (k := k) index) := by
  intro ⟨i, u, v⟩ ⟨j, x, y⟩ h
  simpa [demand, Prod.mk.injEq, index.injective.eq_iff] using h

def key (index : V ≃ Fin n) (A : Finset V) (ds : List (Demand V k)) : List Bool :=
  EncodedFactors.rowKey (mask index A) (ds.map (demand index))

private theorem map_eq_iff {α β : Type*} (l : List α) (f g : α → β) :
    l.map f = l.map g ↔ ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem key_injective (index : V ≃ Fin n) (A B : Finset V) (ds es : List (Demand V k)) :
    key index A ds = key index B es ↔ A = B ∧ ds.toFinset = es.toFinset := by
  have hl : (mask index A).toList.length = (mask index B).toList.length := by simp
  constructor
  · intro h
    obtain ⟨hm, hd⟩ := List.append_inj h hl
    refine ⟨?_, ?_⟩
    · have hvec : mask index A = mask index B := Vector.toList_inj.mp hm
      ext v
      have hv := congrArg (fun m : Vector Bool n => m.get (index v)) hvec
      simpa only [mask_get, decide_eq_decide] using hv
    · ext d
      have hword := (map_eq_iff _ _ _).mp hd (demand index d) (EncodedFactors.mem_demandAlphabet _)
      simp only [decide_eq_decide, List.mem_map, (demand_injective index).eq_iff,
        exists_eq_right, List.mem_toFinset] at hword ⊢
      exact hword
  · rintro ⟨rfl, h⟩
    unfold key EncodedFactors.rowKey
    congr 1
    apply (map_eq_iff _ _ _).mpr
    intro d _
    simp only [decide_eq_decide, List.mem_map]
    have hmem (t : Demand V k) : t ∈ ds ↔ t ∈ es := by
      rw [← List.mem_toFinset, h, List.mem_toFinset]
    exact exists_congr fun t => and_congr (hmem t) Iff.rfl

/-- A row is keyed by its vertex mask and demand set. Multiplicity and ordering
are checked separately by the child factor before it reads the row. -/
def Represents (index : V ≃ Fin n) (trie : EncodedRowTrie)
    (rows : Finset (Finset V × Finset (Demand V k))) : Prop :=
  ∀ A ds, (trie.lookup (key index A ds)).1 = decide ((A, ds.toFinset) ∈ rows)

theorem represents_empty (index : V ≃ Fin n) : Represents (k := k) index .empty ∅ := by
  intro A ds
  simp [EncodedRowTrie.lookup]

theorem represents_insert {index : V ≃ Fin n} {trie : EncodedRowTrie}
    {rows : Finset (Finset V × Finset (Demand V k))}
    (h : Represents index trie rows) (A : Finset V) (ds : List (Demand V k)) :
    Represents index (trie.insert (key index A ds)) (insert (A, ds.toFinset) rows) := by
  intro B es
  rw [EncodedRowTrie.lookup_insert, h]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, key_injective, Finset.mem_insert, Prod.mk.injEq]
  exact or_congr (and_congr eq_comm eq_comm) Iff.rfl

def rowTrie (index : V ≃ Fin n) : List (Finset V × List (Demand V k)) → EncodedRowTrie
  | [] => .empty
  | (A, ds) :: rows => (rowTrie index rows).insert (key index A ds)

theorem rowTrie_represents (index : V ≃ Fin n) (rows : List (Finset V × List (Demand V k))) :
    Represents index (rowTrie index rows) (rows.map fun (A, ds) => (A, ds.toFinset)).toFinset := by
  induction rows with
  | nil => exact represents_empty index
  | cons row rest ih =>
    obtain ⟨A, ds⟩ := row
    simpa [rowTrie] using represents_insert ih A ds

end DSPP.Sparse.EncodedTable
