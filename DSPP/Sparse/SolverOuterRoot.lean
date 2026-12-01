import DSPP.Sparse.SolverStructuralRows

namespace DSPP.Sparse.EncodedTable

open Logarithmic Structural

variable {V : Type*} [Fintype V] [DecidableEq V] {n k : ℕ} {G : Instance V k}

/-- Use the same characteristic word as row insertion. The trie lookup
counts visited nodes on its actual short-circuit path. -/
def rootLookupWithWork (field : ℕ) (index : V ≃ Fin n) (trie : EncodedRowTrie)
    (s t : Fin k → V) : Run Bool :=
  let ds := mapRun field (fun j => ((j, s j, t j), 8 * field)) (List.finRange k)
  let key := keyRun field index Finset.univ ds.1
  let found := trie.lookup key.1
  (found.1, ds.2 + (4 * k + 4) * field + key.2 + found.2 * (8 * field) + 4 * field)

theorem rootLookupWithWork_result (field : ℕ) (index : V ≃ Fin n) (trie : EncodedRowTrie)
    (s t : Fin k → V) :
    (rootLookupWithWork field index trie s t).1 =
      (trie.lookup (key index Finset.univ (rootDemands s t))).1 := by
  simp [rootLookupWithWork, rootDemands]

def rootLookupBudget (field vertices roles : ℕ) : ℕ :=
  (17 * roles + 5) * field + keyBudget field vertices roles roles +
    (vertices + roles * vertices * vertices + 1) * (8 * field) + 4 * field

theorem rootLookupWithWork_le (field : ℕ) (index : V ≃ Fin n) (trie : EncodedRowTrie)
    (s t : Fin k → V) :
    (rootLookupWithWork field index trie s t).2 ≤ rootLookupBudget field n k := by
  let ds := mapRun field (fun j => ((j, s j, t j), 8 * field)) (List.finRange k)
  let encoded := keyRun field index Finset.univ ds.1
  have hD := mapRun_work field (8 * field) (fun j => ((j, s j, t j), 8 * field))
    (List.finRange k) (fun _ _ => le_rfl)
  have hLength : ds.1.length = k := by simp [ds]
  have hKey := keyRun_work field index Finset.univ ds.1 hLength.le
  have hLookup := EncodedRowTrie.lookup_work trie encoded.1
  have hBits : encoded.1.length = n + k * n * n := by
    simp [encoded, key]
  rw [hBits] at hLookup
  have hFind := Nat.mul_le_mul_right (8 * field) hLookup
  rw [List.length_finRange] at hD
  change ds.2 ≤ _ at hD
  change encoded.2 ≤ _ at hKey
  unfold rootLookupWithWork rootLookupBudget
  change ds.2 + (4 * k + 4) * field + encoded.2 + (trie.lookup encoded.1).2 * (8 * field) + 4 * field ≤ _
  calc
    _ ≤ (k * (8 * field + 5 * field) + field) + (4 * k + 4) * field + keyBudget field n k k +
        (n + k * n * n + 1) * (8 * field) + 4 * field := by omega
    _ = _ := by ring

end DSPP.Sparse.EncodedTable

