# Sparse counting adapter

This worktree uses the pin and source identities in `CountingNotes.md`. The
adapter sources require the local Lean 4.36 replay of that pin. The native
runner consumes the four wire tags directly. It counts each ordinary step once,
charges at least one operation per successful query, and records the peak
state size and largest query price. The callback and each state are used once
per transition. The executable never builds a list of the questions it asked.

## From the pinned theorems to a fixed program

`CountedInstance.theRecursionMeetsTheHypothesis` packages its parameters and
machine behind a proposition. Choosing a program from it with `Classical.choice`
would leave the result unavailable to Lean's evaluator. The executable family
can instead take finite natural constants and construct the piece machine
from `halfF`, `valOf`, `algOf`, `halfShift` and `assumeAlg`. The proof that
fixed constants work starts at `GeneralPieces.exists_par_half2` with
`AppHalfPieces.pieceFacts`. `GeneralPieces.of_par_realizes` verifies the
named `halfF` and its `valOf`. `PiecesCounted.fromPadded` uses that family with
the exponent increased by one. `PiecesCounted.mayAssume` clips the capacities
to `2 * lam` and increases the exponent by two. With the resulting exponent
`c + 2` and seed `c + 18`, `ExplicitCost.recursionSolves` gives the clique
operation bound and the polynomial-step certificate. The constants for these
proofs are fixed before the network input. Their existence alone does not
provide numeral values for an extracted executable.

## Grouping and the machine boundary

The upstream grouping input needs unary `K`, unary `g`, the fraction `(1, 2*K)`,
and the network metadata. Its capacity matrix uses empty diagonal cells. The
diagonal is ignored by both the validity and value formula, and its stored
metadata may be normalized before calling the external machine. The `Net`
conversion and its finite sum are needed only to prove the adapter correct.
The executable receives encoded metadata and the priced wire callback.

`GeneralPieces.PartA.K_lt_le` supplies the exact factor-ten level gap. The
bounded decoder for `K` lets grouping call the single clique machine with the
correct unary index. `groupingExplicit` uses case (i) at `g = 3*K^8`. The
label width is the ceiling of `(K*U + g*P)/K^3`, and the output bit width is
`ceil(2*g*P/K) + g^2*B` as in `sec-sparse.tex`. The local contract uses the
unrounded real clique bound. Since the pinned operations and state limits are
natural numbers below that real, the floor supplies both `SolvesCliques`
arguments. This also establishes the manuscript's ceiling bound. The size of
`(1, 2*K)` in the pin is `(2*K).size + 3`; absorbing the extra two into a
larger fixed power supplies the local state bound.

## Replay and remaining certificates

`CountingAdapterRun` and `CountingAdapterNumbers` replayed on Lean 4.36 with
implicit insertion disabled. `CountingAdapterChecks` exercised zero price,
positive price, exhausted fuel and an unanswered membership query. The
runner's printed dependencies were `propext`, `Classical.choice` and
`Quot.sound` for `drive_within`, and `propext` for `drive_value_congr`.
The runner also certifies that a successful execution determines a trace with
the measured operation price and peak state size. The native execution does
not retain the trace.

The grouping proof draft uses one certificate with every query at unit price
to justify fuel and another with the provider's price bound to limit counted
operations. The binary fuel uses the wider integer budget from `e ≤ 1` and
`K ≥ 2`. The bit simulation must include its construction and decrement, and
also the construction of the normalized input and decoding of the exact result.

`CountingAdapterCosts` connects the solver callback to all four priced wire
forms and derives finite-alphabet bounds for queries, answers and state words.
Its fragment certificates give common polynomial bounds for the pinned
transition functions. The `CountingMachine` wrapper still needs the actual
tape composition to supply `TapeMeter`, including provider dispatch with the
encoded child records and suspended clique state. The wrapper's `Exact`
statement is independent of that meter. `Counted` remains open until the
composed simulation certifies the meter. No numeral parameters or final
runtime bound have been audited.
