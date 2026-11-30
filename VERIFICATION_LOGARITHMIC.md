# Theorem 6.1 verification

**Needs changes.** Reviewed `945a7e7fc550ef299d5e85c703809c5b35169505`
against Lean baseline `8e040003c7649c3f0cf7bb3624ffc40484b75085` and the paper
accepted at `09d5b9d8ed7185666f0f275aaac0d52ea99c1ad2`. Theorem 6.1 and its proof
agree with the current manuscript's upper bound.

## P1 — Binary bit work

`DSPP/Logarithmic/IndexedSolver.lean:55` proves decision, witness recovery and a
slot bound. The precision statement at line 87 bounds the centered comparison
keys. `RationalSolverWork.lean:71–139` and `PreprocessBinary.lean:177` prove
individual operand bounds. The missing link is a bit-operation cost for the
indexed `solve` and a proof that this cost is bounded by its slot budget times
a fixed polynomial in the explicit input length. The proof must account for
arithmetic including the three-term DAG test, the partial centering arithmetic,
and the sort key `potential * N + index`, as well as the costs of the actual
index and record operations. A replay that returns the solver's answer and
charges these operations would suffice in a stated bit model.

The probe in `.heavy/full-referee/Audit.lean` evaluates a real comparison key of
the binary sorter on an arc-free singleton pair. The sink's key is 23 and uses
five bits; the existing potential bound on this input is four bits. This
demonstrates an intermediate outside that operand lemma's scope. The walk and
potential bounds give the required numerical estimates on paper. For example,
with `N` normalized vertices, `K` normalized pairs and scaled-weight bound
`M`, the DAG sum is at most `(2*N - 1)*M`, the partial centering arithmetic
uses magnitudes at most `2*K*(N-1)*M` and the sort key is at most
`2*N*(N-1)*M + N-1`. The slot result remains valid in its stated model.

## P2 — Indexed early-exit work

`DSPP/Logarithmic/IndexedSolver.lean:32,51` builds `List.finRange m` before
calling the rational solver. The generated C confirms that the range is built
before dispatch. The branch-based budget in `RationalSolverWork.lean:15` omits
this work when there are zero pairs or conflicting terminals. The zero-pair
test with 256 arcs reports one slot and the independent probe exits 1 with
`Indexed entry constructs 256 arc-list records before dispatch, but reports 1 slots.`
The theorem's outer polynomial allowance already has room for the work.

## Verified scope

- `realDSPP` and `indexedRationalDSPP` prove both root directions and validate
  every returned path family on the original labeled multigraph. The exact-real
  program uses the supplied exact comparison primitive. The binary program
  computes its arc labels, bounded relaxations, Boolean DAG, order and centered
  keys from the input vectors. Classical existence occurs in proofs, including
  the hierarchy and the normalization specification.
- The hierarchy proves existence of bounded witness cells, realized through the
  actual descriptor generator. The table uses cardinality stages, a point-class
  sweep, and tagged crossing chains with actual child lookups. Soundness is for
  every stored entry and completeness is for entries induced by the hierarchy.
- The slot budgets follow the actual descriptor domain, tuple generation, sweep
  states, split replay and row probes. Both graph interfaces give exponent
  `54540 * (k * (k + 1).log2)` with a coefficient depending on `k`, additive
  polynomial preprocessing, and explicit recovery charges. These bounds are in
  the slot model, with the indexed early-exit discrepancy above. Windows
  runtime was unmeasured.

## Checks

The package cache is a read-only junction. A fresh direct import build used
Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), verified all
cache package revisions against `lake-manifest.json`, and regenerated
the topological closure of `DSPP` and `SolverExamples` in a private library.
All 74 modules built in 2032.48 seconds. The fresh root import and Lean probes
passed. The baseline `DSPP.thm_main` and 17 audited continuation declarations
reported only `propext`, `Classical.choice` and `Quot.sound`. Source scans
found no proof placeholders or added axioms.

The first command's output was captured in `.heavy/verify.log` by the host
memory lock.

```powershell
python .heavy/full-referee/build.py .heavy/full-referee/Audit.lean
python .heavy/full-referee/check.py --fresh --c DSPP/Logarithmic/IndexedSolver.lean
python .heavy/full-referee/early_slots.py .heavy/verify.log
```

The independent probes execute zero-pair, unreachable and conflicting-terminal
solver branches, recover the first minimum-weight parallel label across a tie,
check loop removal, reject a common-vertex bottleneck, recover disjoint sweep
paths and check both directions of a split-table entry. A feasible singleton is
proved at both public solver interfaces. Native full-table evaluation of that
class of inputs was outside the smoke test: even the arc-free one-vertex case
has width 3024 and builds at least `50^3024` raw tuples in a demand-list call.

Handoff: verify
