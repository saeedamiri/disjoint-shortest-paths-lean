# Theorem 7.1 verification

Round 1, candidate `0741881a98ca2050af33808f753c2a7b958dce85`, source
`d9f44fa6648e1247b85c82b80f4796a1a6e36cbf` and tree
`55cbdae33ca1e6cba74a45b0c7ff04656b0cadeb`. Lean base
`8e040003c7649c3f0cf7bb3624ffc40484b75085` is an ancestor. The counting
adapter and proof replay enter through merge `43db34d`.

## Needs changes

**P1 — the production graph driver has no end-to-end bit-cost refinement.**
`SolverWireCertificate.lean:12` and `SolverRationalBit.lean:61` bound a
ledger of visits and allowances. The wire theorem connects `runSparseWire`
to the native decision and witness by result equality. The work inequality
bounds `sparseWireWork` independently. `SolverTraversal.lean:36,107,249`
and `SolverReplayCharge.lean:166` establish which results the search and
replay return. The refinement still needs to bound production transitions
or a bit implementation of those transitions by the ledger.

The direct branch provides a concrete failed premise for the proposed tape
pricing. `SolverJoin.lean:266` calls `EndpointQuery.exactValue`, which
constructs the full assignment product via `Finset.univ` before filtering.
The pinned Mathlib `Fintype.piFinset` uses `Finset.pi`, backed by
`Multiset.pi`, a strict Cartesian product implemented through binds and
maps. `SolverBitTrials.lean:36` observes a prefix traversal with a
polynomial retained-record and scratch allowance. The equality proved in
`SolverDirectEnumeration.lean:38` equates the counts. Space for the
production enumeration falls outside that equality. `Verify.lean` checks a
syntactically valid binary pattern from the rational normalized table,
unfolds the actual direct dispatch to the product filter, and compares its product cardinality
to the complete local retained-record and scratch argument. The charged
footprint is 13,318,780,771 bits and the product contains 78,364,164,096
assignments. The guard asserting that the product fits fails as expected.
The refuted inequality concerns this local simulation premise. The final numerical
exponent could absorb a polynomial overhead in a suitably priced direct
enumeration.

The remaining outer costs belong to the same refinement obligation.
`sparseBitPreparation` covers a visit formula times a word-size allowance.
It has useful precision and distance-round bounds but lacks a bit-price
derivation for the actual validation, dense array allocation and copying,
cache and vertex sorting, and original arc-label extraction. On the
reachable branch, harmonic, width, crossing and level selection need a
parameter-only charge. `structuralSlots` and `retainedTraversalScale`
provide polynomial allowances for eager cell/split deduplication and order,
row insertion, and copying. The decision and replay visit lemmas connect
short-circuit searches to the production selections and explicitly include
the eager crossing-pattern words. The structural allowances still need a
derivation from production allocation, ordered split and row generation,
root lookup, replay child keys and path assembly.

`conditionedPreparedTape` starts with the encoded provider record and
grouping input already laid out on the tape. `preparedSetup_covers` bounds
named setup formulas. A caller refinement must account for building and
serializing the record, grouping metadata, executing the proved grouped
subroutine, and decoding its answer, on both initial and conditioned
requests. It may use the checked grouped tape through value agreement, or
price the native grouping interpreter in the same bit model. A separate
outer finite-tape theorem is optional. A justified bit-cost model and
end-to-end refinement suffice.

## Checked claims

- `exists_rational_wire_driver` fixes the counting constants and grouped
  tape before the graph. The executable graph functions validate the wire,
  use exact integer-normalized rational preprocessing, decide the original
  vertex-disjoint shortest-path predicate, and return original arc labels
  with each step target. The input supplies each path source. The codec
  proof covers all indexed inputs with positive numerators and denominators.
- The grouped subroutine is a concrete deterministic grouping machine and
  finite provider, including conditioned constraints. Its guarantee starts
  from a serialized prepared request and provides exact signed output and
  a `Within` bound. The fixed natural constants remain existential. There
  graph runner requires a supplied choice of constants to run standalone.
- The ledger inequality has polynomial input term and the manuscript
  vertex exponent, with a computable parameter coefficient and padding for
  zero and one demands. Recovery uses table replay with conditioned counts
  and proves the same original graph witness predicate as the manuscript's
  labelled-arc deletion method.

## Replay

```powershell
python -B -X utf8 .counting/test_build.py -q
$slot = "$env:USERPROFILE/agent-skills/cycle-router/heavy_slot.py"
python -X utf8 $slot run --floor-gb 4 --need-gb 5 --name sparse-verification --log .heavy/sparse-verification-focus.log -- python -B -X utf8 tracks/exponent-lean-sparse-solver/verify_sparse.py --focused
python -X utf8 $slot run --floor-gb 4 --need-gb 5 --name sparse-verification --log .heavy/sparse-verification-resume.log -- python -B -X utf8 tracks/exponent-lean-sparse-solver/verify_sparse.py --focused --from-module DSPP.Sparse.SolverWireCertificate
python -X utf8 $slot run --floor-gb 4 --need-gb 5 --name sparse-verification --log .heavy/sparse-verification-probe.log -- python -B -X utf8 tracks/exponent-lean-sparse-solver/verify_sparse.py --focused --probe-only
```

Six replay tests passed. The driver verified all 1,047 pinned Lean sources,
the license and notice, the pinned toolchain and package revisions, and
all 633 read-only cache keys. The aggregate key was
`df038d173a48d241e833fb182ad0989de087eb05671f6fee144c2a6fc342d855`.
The five upstream and 24 production audits each reported `propext`,
`Classical.choice` and `Quot.sound`.

The fresh 171-module replay was stopped after 14 completed modules in
favor of the focused replay. The focused run copied the candidate library
into a private output and freshly compiled seven solver modules before a
300-second `SolverWire` timeout. The `SolverWire` object in the private
output retained its original hash. The resumed focused run began at
`DSPP.Sparse.SolverWireCertificate` with `--from-module`, and compiled
that endpoint, the repository root and `DSPP.Sparse.SolverChecks`.
Untouched dependencies and `SolverWire` used candidate objects. The
review fixture also checks the wire's unreachable response, rejection of
invalid dimensions and endpoints, and recovery of the original shorter
parallel arc label. The replay logs stay in `.heavy/`.
