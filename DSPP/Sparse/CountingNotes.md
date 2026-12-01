# Sparse join counting

`CountingNetwork` gives the finite sum, its factorization contract, and an
executable query dispatcher. `CountingQuery.Wire` uses natural node indices
and the four nested sum tags of `Printed.NetQuery`. `wireAnswer` checks the
indices before dispatch, and `wireAnswer_encode` verifies the typed round trip.
`CountingJoin` turns the child acceptance bits and shared label comparisons
into a valid integer network with bit budget one.
Its value is the cardinality of the accepted setting tuples, including for
empty groups and zero-capacity pairs.

`CountingLevels` computes a level from a bounded integer cutoff. Its logarithmic
check avoids constructing a level beyond the cutoff. The level selected from
the floor of the rational height satisfies the window with exponents 32 and 320.
`CountingBounds` absorbs the five logarithmic terms of the grouping and clique
costs and converts the harmonic-height ratio to the log-log expression.

## Published dependency and integration

The counting routine in Troy Nguyen's *A Sublinear Treewidth Exponent for
Binary Constraint Satisfaction*, Proposition 3.1, points to revision
`16a5ce41304fcdaea4e0be7c132e1c361dc26da5` in Appendix A.
This revision targets Lean 4.33.1 and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.
The entry points live in its `eth/proof` directory.

| File | Endpoint |
| --- | --- |
| `variables/CountedInstance/Main.lean` | `CountedInstance.theRecursionMeetsTheHypothesis` |
| `rates/CountedRecursion/Main.lean` | `ExplicitCost.recursionSolves` |
| `rates/ExplicitCost/GroupingLemma.lean` | `ExplicitCost.groupingExplicit` |
| `rates/ExplicitCost/GroupingPoly.lean` | `ExplicitCost.groupingPoly` |
| `rates/GeneralPieces/Num/PartA.lean` | `GeneralPieces.PartA.K_lt_le` |

The textual transitive import closure of these entry points has 633 files and
141 distinct imports outside the pinned project. The scan includes `import all`
edges. The Lean 4.36 overlays for `ClauseBound.Part.Lower` and
`ToTuring.Lib.Nat1b` explicitly import `Mathlib.Analysis.PSeries` and
`Mathlib.Data.Nat.Bitwise`, bringing the replay's external import count to 143.
The source link in Nguyen's
reference [8] identifies the repository. Save the pinned source archive as
`.counting/source.tar.gz`. Its SHA-256 is
`1da67a2aff7f59a1b1489d1b18ff1079671dc70c11d9dfa93c39988fafa421ac`.
Extract its `eth` subtree once, including `LICENSE` and `NOTICE`.

```powershell
$Rev = '16a5ce41304fcdaea4e0be7c132e1c361dc26da5'
$Archive = (Resolve-Path .counting/source.tar.gz).Path
(Get-FileHash $Archive -Algorithm SHA256).Hash.ToLower()
New-Item .upstream-counting -ItemType Directory -Force | Out-Null
tar -xf $Archive -C .upstream-counting --strip-components 1 "formal-math-$Rev/eth"
```

The runner checks the archive digest and the extracted Lean sources, license
and notice against the archive. It adapts uses of `MvPowerSeries.pderiv` in
`GeneralPieces.GenF` to the Lean 4.36 Mathlib API by supplying the ring as the
named argument `R`. The nine input files have individual digest and match
count guards. The two-hypothesis product bounds are now named
`Finset.prod_le_prod₀` and `Finset.prod_le_one₀`. The exponential rewrite
uses `Real.exp_nat_mul` at one. Multivariate polynomial coefficients now take
the polynomial before the index. The affected statements and proofs use dot
notation and specialize the zero-coefficient identity to a single index where
needed. `ToTuring.Closure.Cases` qualifies `TM.code` to resolve its name in
tactic arguments. The list proofs normalize Boolean conditionals in induction
hypotheses. The arithmetic, decoder, and certificate proofs invoke existing
polynomial-time combinators directly where tactic elaboration fails. The
layer-cardinality proofs use congruence to close the filter equalities.
`ExplicitCost.SameRuns` supplies the input and run arguments to
`Mirrors.runs` explicitly. The runner guards these edits by source digest
and match count. The modified copies go in `.counting/port`.

Use the Lean 4.36.0 Elan toolchain at
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and a precompiled
`.lake/packages` junction with Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The runner verifies package
revisions from the Lake manifest with lazy fetching disabled and reads paths
directly from the precompiled libraries. It compiles each upstream module in
its own library root and puts all outputs in `.counting/lib`. Cache keys
include the compiler and options, package revisions, source bytes and local
import keys. The closure replay ends with the five axiom checks in
`.counting/Audit.lean`.

```powershell
python .counting/build.py --check-source
python .counting/test_build.py -q
$CountingSlot = "$env:USERPROFILE/agent-skills/cycle-router/heavy_slot.py"
python -X utf8 $CountingSlot run --need-gb 8 --floor-gb 4 --max-wait-min 0 --name sparse-counting-replay --log .heavy/counting-replay.log -- python .counting/build.py --time-limit 10700
python -X utf8 $CountingSlot run --need-gb 8 --floor-gb 4 --max-wait-min 0 --name sparse-counting-replay --log .heavy/counting-replay-audit.log -- python .counting/build.py --audit --time-limit 300
```

Run the full replay in an exclusive window with one Lean process at a time.
Before launching each compiler command, the runner requires a watchdog
heartbeat under two minutes old and more than 5 GiB of free disk space.
Each module has a fifteen-minute limit. A Windows job stops descendants
when the runner exits, including when the slot wrapper terminates it.
Set `--time-limit` to fit the exclusive window. If the limit is reached,
repeat the replay in the next window to reuse the private build keys. Use
`--audit` to repeat the five checks against a complete cache, or `--only`
followed by module names for a focused replay. For bridge checks, use
`python .counting/build.py --env <Lean 4.36 executable> <file>`.

The source check verified all 1,047 Lean inputs, the license and the notice.
Six runner regressions passed. The final replay reused 562 checked modules and
compiled the remaining 71, for 633 of 633 modules and zero failures. A second
run validated all 633 build keys and repeated the audit. On both runs, each
of the five endpoints above reported exactly `propext`, `Classical.choice`,
and `Quot.sound`. The logs are `.heavy/counting-replay.log` and
`.heavy/counting-replay-audit.log` in the replay worktree.

To map `CountingNetwork` to the upstream network, take the settings from
`CountingNetwork.settings`, the sizes from its metadata, and the query answers
from `CountingNetwork.wireAnswer`. The upstream label universe agrees with
`bitWords` by extensionality, since both membership tests characterize words
of length `n`. The filters defining pairs with increasing indices also agree
by extensionality. These equalities suffice for the value, total capacity,
and validity transfer.

Instantiate the grouping at `g = 3 * K ^ 8`, `a = 1`, `b = 2 * K` and use
its case (i). The label length and output bit bound are positive since `g`,
`P`, and `B` are positive. Use the floor of the real clique bound for both
the uniform operation and state bounds in `SolvesCliques`, by monotonicity
of `Within`. The grouping input splits the level and the clique input at the
machine boundary. A uniform decoder can recover the level from unary `K`
by searching the indices through `K` using the bounded-level test in
`CliqueLevels.ComputesLevels`. The numeric recurrence in `countingLevel`
agrees with the upstream recurrence by `pow_add` and `pow_mul`.

The resulting grouping machine still needs to be instantiated on encoded
child tables, with a priced query procedure for all four query forms, and
composed with the finite-alphabet simulation. `CountingJoin.value_pos_iff`
decides feasibility of a tuple of group settings once the count is available.
Relating those settings to the crossing arc assignments and applying the
budget to the hierarchy are subsequent proof obligations.

`CountingChecks.lean` exercises level selection on each side of the cutoff,
checks the empty label and a malformed label against a capacity of zero, and
exercises every query tag along with identical and invalid node indices.
The focused Lean 4.36 run compiles `CountingNetwork`, `CountingJoin`,
`CountingLevels` and `CountingBounds` to the local Lean library, then runs
`CountingChecks` with `-DautoImplicit=false -DrelaxedAutoImplicit=false`.
Every printed local dependency report contains only `propext`,
`Classical.choice` and `Quot.sound`.

[Nguyen, Proposition 3.1 and Appendix A](https://hexagonmath.org/pdf/2611.00004v1)
