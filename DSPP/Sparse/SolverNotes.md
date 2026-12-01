# Sparse rational solver

The candidate uses the counting adapter at commit `b5790a7` and the counting
replay at commit `98c67c9`. The latter checks the 633-module dependency
described in [CountingNotes.md](CountingNotes.md).

`exists_concrete_rational_solver` quantifies the integer counting constants
and a single finite prepared-query tape before any input. The graph decision
and witness use the instantiated native machine. `PreparedTapeAgrees`
certifies the signed count and the bit work of each encoded grouped request.
The retained tape includes the exported positive row record and the counting
state during the computation.

The rational driver caches comparisons and class and arc tests after exact
preparation. Stage and replay counts use the same ordered cells, split
candidates, and crossing patterns as the solver. Replay also checks the
conditioned counts along the chosen assignment.

The checked theorem `exists_rational_solver_bit_envelope` bounds this
per-input ledger by a polynomial in the explicit input size plus
`f(k) * (n + 2) ^ (2 * C * manuscriptExponent (pairCount k))`. The
constants and the grouped tape are quantified before the input.
`pairCount k` equals `k` for two or more demands and pads the smaller
cases to two demands.

`SolverWire` gives the graph driver a first-order encoding with vertex,
arc and demand records. Decoding validates dimensions, endpoint indices and
positive weights. The encoded length is at least the explicit input size and
at most quadratic in that size. The reconstructed input has the same decision
and arc-labelled witness as the native driver.
`exists_rational_wire_driver` includes the graph record validation and
decoding allowance in its work envelope.

The work envelope prices the rational driver and represented queries. A
finite tape theorem for the whole graph driver would also need a checked
implementation of graph preparation, table traversal and witness assembly on
the caller's tape. The finite tape supplied by the counting dependency runs
the prepared grouped subroutine. The existence theorem leaves the fixed
integer constants existential.

The outer implementation can start from `GraphWire` and use the replay
selection in `observeReplayLocal_result` with `conditionedPreparedTape` for
the grouped calls. Its finite-tape cost needs a simulation proof for the
cached graph and table state.

## Replay

Build the counting dependency as described in [CountingNotes.md](CountingNotes.md).
The solver replay checks the toolchain and package revisions, uses the counting
library read-only, and compiles the solver closure in `.lake/sparse-replay/lib`.
Continue an interrupted replay with the same command and a fresh exclusive
window. The build keys include transitive local imports and all 633 counting
build keys.

```powershell
$Slot = "$env:USERPROFILE/agent-skills/cycle-router/heavy_slot.py"
python -X utf8 $Slot run --floor-gb 4 --need-gb 5 --name sparse-solver --log .heavy/sparse-solver.log -- python -X utf8 .counting/replay_solver.py --time-limit 5400
```

The default endpoint is `DSPP.Sparse.SolverChecks`. To replay against the
same pinned counting closure in a sibling worktree, pass
`--counting-lib ../exponent-lean-counting/.counting/lib`. For a focused replay,
pass `--only` followed by the required Lean module names.

The focused replay with the pinned counting overlay checked the solver
modules, the repository root, and `DSPP.Sparse.SolverChecks` on Lean 4.36.
The audited theorems use `propext`, `Classical.choice`, and `Quot.sound`.
