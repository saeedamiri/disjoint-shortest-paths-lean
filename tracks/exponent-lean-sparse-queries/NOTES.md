# Encoded sparse join queries

## Checked

- `cdf8796` merges the exact counting transfer `203bc6e` while retaining the
  endpoint-table base `ff50e77`.
- `9d2e3e2` adds the binary row trie, fixed-width arc words and finite child
  records. Lean 4.36 elaborated `EncodedRowTrie`, `EncodedArcWord`,
  `EncodedFactors` and `EncodedSlots` with both auto-implicit flags disabled.
  The trie proves that one lookup visits at most the key length plus one nodes
  regardless of the number of positive rows. The word proofs cover zero-width
  slots, exact consumption and rejection of values outside the alphabet.
- `EncodedTableRows` builds with the same flags and the focused 90-second
  runner. Row word equality is equivalent to equality of masks and demand
  sets, and insertion preserves the represented set of positive keys.
- The focused runner built `EncodedEndpointQuery`, `EncodedTableFactors`,
  `EncodedSlots`, `EncodedGroupQueries`, `EncodedAssignmentCount` and
  `EncodedGroupCapacity`. It checks correspondence with ordinary child queries,
  equality of network value and accepted assignment cardinality, and the
  separator bound from endpoint incidence.
- The focused runner built `EncodedRecovery` and `EncodedLocalWork`.
  Conditioned selection agrees with exact endpoint selection, recovered
  crossing codes satisfy the ordinary replay preconditions, and the local
  charge includes characteristic key generation and bounded trie visits.

## Open

- `EncodedWireQueries` built. The first standalone `EncodedWireWork` check
  reached the diagonal interaction branch, where rewriting equality of group
  indices changed the index in the target without changing the earlier bound.
  The revised proof simplifies the conditional using that equality directly.
  No proof needs the external counting recursion.
- `EncodedPreparation` separates the row, graph and group-plan preparation
  charges from the compiled callback and retains the plan under conditioning.
  `EncodedQueryChecks` contains executable fixtures and the axiom audit.
  Both modules await Lean elaboration.

## Next steps

1. With an exclusive Lean window, run
   `python .lake/query-check.py --timeout 90 --build DSPP.Sparse.EncodedTableRows`
   through the heavy-slot wrapper with a 5 GB disk floor. The worktree-local
   helper invokes the installed Lean 4.36 binary directly because the `lake`
   shim tries a network self-update. It copies only required checked project
   objects from the sparse, logarithmic and counting worktrees into this
   worktree's object tree. Lean resolves project modules through one `DSPP`
   root, so simply adding multiple paths without copying the needed objects
   fails. Shared Mathlib remains read-only. Then check `EncodedTableFactors`
   and `EncodedGroupQueries`, followed by the count, recovery and wire modules.
2. The assignment proof encodes a global assignment at node `i` as
   `pack width ((plan.scope.get i).map z)`. Use `EncodedSlots.get_map` to recover
   the original local settings. For two legal node words, use
   `EncodedSlots.length_filterMap` and `EncodedArcWord.unpack_pack` to prove that
   equality of the pair labels is equivalent to equality of all shared slot
   values. Every crossing belongs to a node when it belongs to a child port.
   Choose one of its occurrences, use label agreement to show all occurrences
   have that value, and use `EncodedSlots.eq_map` to prove that re-encoding gives
   the original words. Apply `Finset.card_bij` to `CountingJoin.value_eq_count`.
   `EncodedGroupCapacity` rewrites the sum of separator lengths as the
   cardinality of a disjoint union inside the local scope.
3. Check `EncodedEndpointQuery`, `EncodedAssignmentCount`,
   `EncodedGroupCapacity` and `EncodedRecovery`. The recovery proof compares
   the encoded selector with `EndpointQuery.selectValues` by induction under
   conditioning and uses ordinary witness replay facts for actual patterns.
4. Check `EncodedLocalWork`, `EncodedWireQueries`, `EncodedWireWork`,
   `EncodedPreparation` and `EncodedQueryChecks`. The dispatcher answers
   malformed words and malformed indices through separate paths. Its work
   charges characteristic key generation as well as actual trie visits.
   The arithmetic circuit consuming the wire provider is external. If wiring
   it to the selector, capture `PreparedQueries` and use `fix` to preserve its
   graph, positive rows and plan; `conditioned_count_exact` transports the
   arithmetic backend's value contract.
