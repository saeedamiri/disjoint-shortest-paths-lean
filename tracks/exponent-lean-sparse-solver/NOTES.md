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

## Round 2 outer graph and traversal checkpoint

**SHAKY — source drafted, Lean checking pending.** The outer work remains on
`sparse-outer-cost-refinement`. Draft commits `4533d70`, `8df7ac5`,
`445aa22`, `8787918`, and `24be083` cover rational preparation,
graph-wire validation, setup, label extraction, root dispatch and
replay. Structural stages and the ordered builds are at `b3b94b3` and
the preceding commits on this branch. The first-round verdict and existing
regressions remain in place.

- The preparation simulation reuses the value-valued and arithmetic
  trace modules from `c62370f`. Its local dimension is
  `32 * explicitInputBits`, with coordinate widths derived from the size
  of the product of the pair and vertex bounds. This keeps the input
  contribution at degree eight. The label array has a single live
  accumulator during insertion. Relaxation rounds write fresh rows.
  The sort consumes actual rank comparisons and the cache traces charge
  each nested-vector field write, comparison and handle installation.
- The wire trace follows each short circuit and runs the same six
  vector reconstructions, including each indexed access through the
  original lists. Its input charge has degree three in `len wire + 1`.
  The setup trace computes the same harmonic floor via an unreduced
  fraction, then searches the integer square root and counting levels.
  Its coefficient is computable from the demand count and machine seed.
- The structural replay generates concrete candidate lists and retains
  them through sorting, deduplication and insertion. Its work takes a
  measured row-entry callback. Recovery does a measured child selection,
  builds child keys and retains witness paths as shared binary trees,
  discarding empty handles before concatenation. Root flattening is
  linear in actual selected path volume. Label extraction measures the
  original dense-table address arithmetic and copies the original arc
  labels and target vertices.
- `readyStageWithWork` composes a sized stage sweep, a selection callback
  and the measured recovery. `runSparseWireWithOuterWork` composes that
  ready-stage interface with the measured graph front end and output
  projection. The resulting bit bound currently has an abstract
  `readyBudget` term. `SolverOuterChecks.lean` supplies guards for valid
  and invalid wire decoding, short-circuit work, unreachable dispatch and
  original arc-label extraction.

**OPEN — next steps.** The exclusive compiler window was still pending
at this checkpoint. The focused runner in
`.lake/sparse-outer-check.py` is prepared and syntax-checked. It copies
the first-round sparse focused library into the local scratch area,
reads the pinned counting library, and runs one Lean compiler at a time.

```powershell
python -B -X utf8 C:/Users/Saeed/agent-skills/cycle-router/heavy_slot.py run --floor-gb 4 --need-gb 5 --name sparse-outer-repair --log .heavy/sparse-outer-repair.log -- python -B -X utf8 .lake/sparse-outer-check.py
```

After confirming the current watchdog and getting the exclusive window,
run the focused command, fix compilation findings in dependency order,
and verify the guards and axiom output. The runner can resume with explicit
qualified module names. The structural modules compile in the order
`Scans`, `Rows`, `Cells`, `Order`, `Splits`, `Trace` under the
`DSPP.Sparse.SolverStructural` prefix. Connect the measured join
subroutine to the two callbacks and prove the resulting ready-stage
budget at the manuscript vertex exponent. The stage budget's current
callback hypothesis ranges over arbitrary tries. The combined bound
should use the actual preceding-stage trie at each iteration, where the
known bounds on retained rows apply. Prove a common padded field width
for the actual retained arrays, lists, and trie addresses, including
record allocations, before composing the outer count with the join
subroutine. Recheck the complete first-round verifier and strengthen
the final wire certificate to price the same run whose value it states.

### Round 2 resumed checks

The focused checks compiled the arithmetic, exact normalization,
relaxation and rank-sort modules at the linear preparation dimension.
The front-end passes also checked the wire decoding value and cost,
cached table preparation, parameter setup, original-label projection
and reachable front dispatch. A label write pays for copying the full
buffer if shared. The preparation field fits both its address and its
payload. The graph-driver checks in `SolverOuterChecks.lean` cover the
positive label, copy, validation and unreachable branches.

`SolverOuterDriver.lean` compiled in `sparse-outer-front10.log`.
`runSparseWireWithOuterWork_result` and `runSparseWireWithOuterWork_le`
show that the same measured wire run returns the native answer and pays
at most the polynomial input charge plus parameter setup and the cost of
the supplied ready evaluator. The six wire and front theorems printed
only `propext`, `Classical.choice`, and `Quot.sound`.

`SolverStructuralTrace.lean` checks the ordered sweep, including the
entry callback on the actual preceding trie. `SolverStructuralPower.lean`
checks that the ordered cells, eager split generation and deduplication,
ordered rows, and persistent trie insertion are bounded by the structural
exponent with a coefficient depending only on the parameters. The
`sparse-outer-structure6.log` pass checked both budget projections after
reducing the coefficient and degree of the expanded composition.

`SolverOuterWitness.lean` compiled in `sparse-outer-front9.log` with the
measured join artifacts in the local library. Its equalities compare
child-key construction and rope assembly against native replay. The
rope work proof counts the root flatten's actual copied vertices.

`sparse-outer-front11.log` checked all graph guards and the replay
selector, including actual membership, row comparison and short-circuit
split costs. The final focused replay batch uses the checked sibling
join artifacts and leaves the sibling build untouched.
`sparse-outer-recovery12.log` checked recursive witness recovery against
native replay, including the total work bound from the selected partition
tree and the conditional reconstruction cost at each child.

The composition draft now uses the actual preceding trie for each
row, builds the ordered split and row lists once at each replay step,
and invokes the measured initial and conditioned count operations along
the selected branches. `SolverOuterPower.lean` lifts the resulting
arithmetic budgets to the existing structural exponent plus three.
`SolverOuterCertificate.lean` connects the graph wire driver's value
and work projections to the original graph and manuscript exponent.
P1 remains open. `sparse-outer-front11.log` reached the outer join and
diagnosed the eager crossing budget association, a dependent list-index
rewrite during code assembly, and the conditioned replay proof. The
source now avoids the reserved `prefix` binder and the dependent index
rewrite. Replay `SolverOuterRoot` and `SolverOuterJoin` first, then `SolverOuterComposition`,
`SolverOuterPower`, and `SolverOuterCertificate`. The root and final
certificate still need fresh elaboration. Audit the final measured wire
theorem and its ready-stage work bound when they compile.
The final root-only command reached the compiler and timed out at its
43-second limit in `sparse-outer-root13.log`. Use the default per-module
limit on the next replay and retain the other checked local artifacts.

The front-end focused logs are `.heavy/sparse-outer-front*.log`.
`replay_outer.py` is the reproducible focused checker for the complete
outer trace. It accepts `--keep-going` for batches of independent
modules, explicit module names for resuming, a batch time limit, and
overrides for the read-only base and counted-provision libraries. The
default base is the checked join build in the solver worktree at
`8bd138b`. Run it from the
worktree under the same heavy-slot command above, replacing the scratch
script with `tracks/exponent-lean-sparse-solver/replay_outer.py`.
Arithmetic spot checks agreed with the replay budget's quartic
expansion and inequality on 5,376 small integer inputs. These checks do
not substitute for the Lean proofs.

## Round 2 integrated candidate

The join changes enter through `8bd138b`. Merge `651ad9f` brings in the
outer trace through `a33c91f`. The round 1 counterexample still reports a
13,318,780,771-bit allowance and 78,364,164,096 assignments. Its
`productFitsLedger` guard still fails as expected. The exact product count
in `directUsesProduct` now follows from `directCount_exact`.
`directUsesPrefixes` checks the prefix dispatch by definitional equality.
The regression also checks the actual working-record bound on the same
fixture and exercises successful and rejected conditioned counts.

`exists_measured_rational_wire_driver` in `SolverOuterCertificate.lean`
uses the measured decision and recovery stage. Its result agrees with the
native wire driver's decision and original-label witness. Its work
inequality includes graph validation, exact preparation, cache
construction, parameter setup, table and replay operations, and output
construction. The grouped call contract covers scheduling, the prepared
provider record, unary grouping metadata, the tape run and signed answer
decoding. The budget proof uses the same manuscript exponent for the
original vertex count.

The combined audit imports this certificate alongside `DSPP`. The
focused runs use the checked counting cache and the earlier graph,
structure and recovery objects. The focused replay freshly checks the
root, join, composition and power proofs, the wire certificates and the
combined audit. The probes cover the original regression, a successful
measured join and replay, and public wire validation and unreachable
dispatch.

The six harness tests passed. The integrated replay verified 1,047
pinned sources, the license and notice, the compiler and package
revisions, and all 633 cache keys. Its 45 axiom listings cover the five
upstream, six outer and 34 combined declarations. Each uses
`propext`, `Classical.choice` and `Quot.sound`.

```powershell
python -B -X utf8 .counting/test_build.py -q
$slot = "$env:USERPROFILE/agent-skills/cycle-router/heavy_slot.py"
python -X utf8 $slot run --floor-gb 4 --need-gb 5 --name sparse-join-integration --log .heavy/sparse-join-integration.log -- python -B -X utf8 tracks/exponent-lean-sparse-solver/replay_outer.py --time-limit 1200 --keep-going DSPP.Sparse.SolverPreparedTape DSPP.Sparse.SolverOuterRoot DSPP.Sparse.SolverOuterJoin DSPP.Sparse.SolverOuterComposition
python -X utf8 $slot run --floor-gb 4 --need-gb 5 --name sparse-join-integration --log .heavy/sparse-join-integrated-bounds.log -- python -B -X utf8 tracks/exponent-lean-sparse-solver/replay_outer.py --time-limit 900 DSPP.Sparse.SolverOuterPower DSPP.Sparse.SolverWireCertificate
python -B -X utf8 -c "import shutil; from pathlib import Path; shutil.copytree(Path('.lake/sparse-outer/lib'), Path('.lake/sparse-focus/lib'), dirs_exist_ok=True)"
python -X utf8 $slot run --floor-gb 4 --need-gb 5 --name sparse-join-integration --log .heavy/sparse-join-integrated-final.log -- python -B -X utf8 tracks/exponent-lean-sparse-solver/verify_sparse.py --focused --from-module DSPP.Sparse.SolverOuterCertificate --time-limit 1200
```

## Round 2 independent verification

The candidate was `c256a2851ed9c1817766cc1db25670b0200ddc2a`.
The round 1 finding and baseline were `8892097` and `8e04000`.

The direct branch of `patternCounter` now calls `directCount`.
The measured branch executes `directScan` on the same factors, including
the conditioned prefix. Both use `sumPrefixes`. An active frame owns a
cursor into a materialized alphabet list, a partial count and a closure
link. No frame retains completed assignments. Every allocation of an
alphabet cell has a corresponding child entry in the visit recurrence,
and `directScan_work` charges the frame and leaf scans. The leaf scans
visit port and condition lists, materialize templates, build the
characteristic key and traverse the actual row trie. The scoped record
allowance includes the cursor stack and local scratch.

The historical graph has 6 normalized vertices, 36 identifiers and 7
crossings. The old direct dispatch unfolded to the filtered `Finset.univ`
product. Its cardinality is 78,364,164,096, above the 13,318,780,771-bit
allowance. This comparison uses the index and cardinality without
materializing the product. The repair's depth is at most 8, the
per-depth alphabet has 36 entries, and the 80,603,140,213 prefix entries
are sequential visits. The accumulator for the cardinality needs at
most 37 bits on this fixture, within the proved general allowance.

`runSparseWireWithOuterWork` composes validation, exact binary-rational
preparation, ordered vertices and dense tests, parameter setup, the
measured sweep and replay, and original-label projection. The ready
branch uses cached Booleans for sparse comparisons. A graph field covers
the addressed preparation payload and control. The outer field uses the
address width of the charged arena with the local join scratch scoped
separately. The row sweeps allocate ordered cells, splits and demand
lists before the measured searches. Trie insertion copies its update
path. Recovery charges the selected child tree, the rope writes and the
actual flatten and label reads. The work projection records those
operations under the binary arithmetic and addressed field model in
`PreparedBitScan.lean`.

The initial and conditioned count requests in `JoinCallsRealized` use
the same scoped implementation. The grouped realization charges
scheduling, plan and provider construction, positive-key export and unary
metadata layout.
`writeRequest_eq` identifies the emitted word, the pinned tape has the
proved `Within` bound, and `readCount_word` decodes its signed answer to
the observed count. The same contract applies to each conditioned
request. The graph theorem closes the count and tape hypotheses using a
single fixed choice of the backend constants before quantifying over
graphs.

The result equality in `exists_measured_rational_wire_driver` connects the
priced value to the native decision and labelled witness for every
indexed binary input. Its upper bound has an additive eighth power of
the encoded graph length. The remaining term uses a computable parameter
coefficient and the original vertex count with exponent at most a fixed
multiple of `manuscriptExponent (pairCount k)`. The normalized pair
count agrees with `k` for `k ≥ 2`. The two smaller cases have fixed degree
in the vertex count, which is bounded by the explicit input length.

**MEASURED.** The private counting cache replay matched all 633 keys and
the aggregate digest
`df038d173a48d241e833fb182ad0989de087eb05671f6fee144c2a6fc342d855`.
It checked the source archive, 1,047 pinned Lean files, the license and
notice. Lean was 4.36.0 at revision
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. All nine package heads matched
the manifest and their tracked Lean and build sources were clean. The
five upstream declarations printed only `propext`, `Classical.choice`,
and `Quot.sound`. The six replay harness tests passed.

**PROVED and MEASURED. Accepted.** The 203-module local closure rebuilt
from empty output. All 48 axiom listings, including the five upstream
entry points and `exists_measured_rational_wire_driver`, used only the
three standard axioms above. The first run passed the historical probe
and exposed a numeral elaboration error in the new probe's padded role
index. The verifier fixture now uses `originalPair` to construct that
index. The resumed check recompiled the two audit endpoints, validated
the other objects against their transitive build keys and passed both
probe files. No local modules were skipped on the fresh replay.

The independent positive join recovered its single crossing and the
empty trie rejected the same row. The three recorded costs for
acceptance, rejection and replay were `2426155360326198298292`,
`4408483757485492457721` and `7596986579727930967640`. The real grouping
interpreter with a one-vertex clique backend returned one initially,
one under the accepted condition, and zero under the rejected
condition. The test checked the serialized input, signed output and
call budget. The graph probe traversed the measured front end and
projected the shorter parallel arc with original identifier 1. The
historical, invalid-wire and unreachable-wire guards also passed.
Full reachable graph sweeps with the production parameter widths were
outside the smoke test sizes. The general result and bound were rebuilt
from source, and the positive tests used the production join and replay
operations on small admissible rows.

P1 is closed. The review marker was removed after the source and probe
checks passed. The historical regression remains in `Verify.lean`.
The run used one Lean compiler, a live watchdog, a 4 GiB memory floor
and a 5 GiB disk floor. The worktree-local logs are
`.heavy/sparse-verification-round2.log` and
`.heavy/sparse-verification-round2-probes.log`.

```powershell
python -B -X utf8 .counting/test_build.py -q
python -X utf8 $slot run --floor-gb 4 --need-gb 5 --name sparse-verification --log .heavy/sparse-verification-round2-probes.log -- python -B -X utf8 tracks/exponent-lean-sparse-solver/verify_round2.py
```
