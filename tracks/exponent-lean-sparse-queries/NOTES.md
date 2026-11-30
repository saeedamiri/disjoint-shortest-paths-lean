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

## Open

- `EncodedTableRows`, `EncodedTableFactors` and `EncodedGroupQueries` are
  source checkpoints pending elaboration. The exclusive check timed out at
  40 seconds on `EncodedTableRows`. Its dependency was subsequently narrowed
  from `TableFactors` to `Demands` and its insertion proof now uses explicit
  rewrites. The run did not reach the later modules.
- `6c95590` checkpoints the source proofs for the network cardinality,
  separator capacity from endpoint incidence, and conditioned witness replay.
  `EncodedLocalWork`, `EncodedWireQueries` and `EncodedWireWork` contain the
  priced dispatcher and its value and cost proofs. These modules await Lean
  elaboration. No proof needs the external counting recursion.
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
2. Encode a global assignment at node `i` as
   `pack width ((plan.scope.get i).map z)`. Use `EncodedSlots.get_map` to recover
   the original local settings. For two legal node words, use
   `EncodedSlots.length_filterMap` and `EncodedArcWord.unpack_pack` to prove that
   equality of the pair labels is equivalent to equality of all shared slot
   values. Every crossing belongs to a node when it belongs to a child port.
   Choose one of its occurrences, use label agreement to show all occurrences
   have that value, and use `EncodedSlots.eq_map` to prove that re-encoding gives
   the original words. Apply `Finset.card_bij` to `CountingJoin.value_eq_count`.
   The one-or-two-node incidence follows from `query_port_endpoints` after
   grouping. Use it to bound the sum of separator lengths by the node length.
3. Use `endpointQuery_fix` under repeated conditioning to prove that an encoded
   selector agrees with `EndpointQuery.selectValues`. For actual patterns, use
   `encode_endpointQuery` and `CrossingPattern.accepts_iff` to recover the
   crossing code and its existing witnesses.
4. Instrument the compiled four-tag dispatcher and prove the value projection
   equals `CountingNetwork.wireAnswer`. Charge parsing, slot scans, graph array
   reads, endpoint occurrence checks, construction of the characteristic row
   key, trie traversal and bit-label equality. A row key has one bit per
   vertex plus one per role and ordered pair. Include key construction cost in
   addition to trie depth. Bound malformed words by their actual wire length
   and natural indices by their binary size. Keep graph and row preparation
   outside the query loop and account for their construction separately.
   Exercise malformed and empty inputs, row insertion, local conditions and
   all four wire tags. Print axioms for the count, witness and price theorems.
