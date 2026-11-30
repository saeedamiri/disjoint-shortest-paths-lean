# Sparse join counting

`CountingNetwork` gives the finite sum, its factorization contract, and an
executable query dispatcher. `CountingJoin` turns the child acceptance bits and
shared label comparisons into a valid integer network with bit budget one.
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

The textual transitive import closure of these entry points has 627 files and
142 distinct imports outside the project. Compile that closure in its library
roots with the existing Mathlib package paths and direct Lean output in a
private build directory. Preserve the upstream checkout and its licensing.
An initial run on Lean 4.36 reached a read error on a Mathlib `.olean.private`
file that a subsequent single-file check read successfully. The sequential
closure run stopped at the 5 GB free-space floor. The full build and the axiom
audit of the five upstream theorems are pending.

To map `CountingNetwork` to the upstream network, take the settings from
`CountingNetwork.settings`, the sizes from its metadata, and the query answers
from `CountingNetwork.answer`. The upstream settings universe agrees with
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
prints the kernel's axiom dependencies for the local theorems.

The focused Lean 4.36 check compiled `CountingNetwork` and `CountingJoin`.
The final aggregate check stopped while reading a core `.olean.private` file
with the disk below the package's free-space floor. The updated level and
arithmetic proofs and the aggregate axiom output still need that final check.

[Nguyen, Proposition 3.1 and Appendix A](https://hexagonmath.org/pdf/2611.00004v1)
