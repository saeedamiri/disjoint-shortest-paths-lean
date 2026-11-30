# Binary work verification for Theorem 6.1

Candidate `ca33221da4039d67db92e04ec12cab6a7435efe2`, previous review
`203fa2c`, and Lean baseline `8e04000`. The previous verdict remains open
until the build and executable checks finish.

## Source review

- `DSPP.lean` exports `IndexedBinaryInput.indexedBinaryDSPP`. Its first
  conjunct identifies the replay output with `IndexedBinaryInput.solve`. The
  next two conjuncts use the graph constructed from the input vectors and
  cover the decision and validity of every original-label witness. Its
  final inequality expands to a degree-38 setup polynomial and a degree-30
  explicit-input multiplier on `f(k) * (N + 1)^e`, where
  `e = 54540 * (k * (k + 1).log2)`.
- The measured front passes its prepared arrays, retained labels and sorted
  order to `preparedCellStageWithInput`. Arithmetic traces cover relaxation,
  denominator accumulation, fraction scaling, the three-term DAG test,
  centered sums and the potential sort key with its index tie breaker. The
  cell stage measures descriptor generation and membership and refines the
  table and recovery loops into padded field operations. The cost model is
  a random-access bit model and leaves accounting operations external.
- `IndexedBinaryInput.slots` now charges `m` before either early dispatch.
  The bit front charges four padded operations per arc range record and
  includes the conflict scan if reached. The executable checks exercise
  both early branches at 256 arcs and compare their setup charges with
  corresponding arc-free inputs.
- The source scan found no placeholders, added axioms, unsafe declarations
  or runtime implementation overrides in the changed Lean sources.

## Reproduction

Run the staged command from the Lean worktree with its pinned dependency
caches available under `.lake/packages`. Proceed on a fresh pane, then
repeat the same command after each successful checkpoint until it reports
the full closure and passes the audit. It checks all manifest revisions,
records hashes of the project sources and generated objects, and compiles
one project module at a time. Review logs go under `.heavy`.

```powershell
python verification/logarithmic_bit_build.py --plan
python C:/Users/Saeed/agent-skills/cycle-router/heavy_slot.py run --need-gb 5 --name harmonic-verification --log .heavy/harmonic-verification.log -- python verification/logarithmic_bit_build.py --stage-seconds 1200
```

The audit imports the root and probes dispatch, a rational shortest path
with parallel tied labels, and width-1 table and split traces. It also checks the
generated indexed solver C and the audited theorem axiom dependencies.

## Build checkpoint

Stage 1 generated 23 of the 99 modules from source, through `DSPP.Main`.
Compiler time was 1246.07 seconds. The command verified all nine package
revisions from the manifest and Lean compiler commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The checkpoint and first-stage
log are in `.heavy/harmonic-verification`. The pane contains no objects from
any other build.

## Focused checks

Candidate-generated `IndexedSolver.c` builds `List.finRange m` before
calling `solveRational`. The executable indexed guards at 256 arcs returned
257 slots for zero pairs and 279 for conflicting pairs. Both branches
gain 256 slots compared with their arc-free inputs, and the bit-front
guard checks the additional padded range charge. The executable arithmetic
guards observed the three DAG operations and the widened sort-key product.
The retained labels recover `[(1, 1), (3, 2)]` for the parallel-arc fixture.
Fourteen certificate declarations reported only `propext`,
`Classical.choice` and `Quot.sound` in the preliminary run against existing
objects. The staged fresh build will rerun the full audit, including the
split fixture.

Handoff: verify
