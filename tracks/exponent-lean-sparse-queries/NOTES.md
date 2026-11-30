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
- The wire dispatcher agrees with the counting network on all four tags and
  has a polynomial work envelope independent of the positive-row count.
  `EncodedPreparation` charges construction separately and preserves the
  group plan under conditioning. `EncodedQueryChecks` elaborates the closed
  wire fixtures, including malformed inputs, empty scopes and conditioning.
  All seven axiom probes report `propext`, `Classical.choice` and `Quot.sound`.

## Verification

To rerun the fixtures and axiom probes, use
`python -X utf8 .lake/query-check.py --timeout 90 DSPP.Sparse.EncodedQueryChecks`.
Run it in an exclusive Lean window with the project watchdog and the 5 GiB
free disk floor. The worktree-local helper uses the installed Lean 4.36 binary,
disables both auto-implicit flags and uses one thread. It stages the checked
sparse, logarithmic and counting dependencies in the local object tree and
reads Mathlib through the package junction. The `lake` shim attempts a network
self-update on this host.

## For the router

The counting circuit consuming the callback is external. Integration can
capture `PreparedQueries` and use `fix` to preserve its graph, row trie and
group plan. `conditioned_count_exact` transports an exact backend's value
contract to the selector.
