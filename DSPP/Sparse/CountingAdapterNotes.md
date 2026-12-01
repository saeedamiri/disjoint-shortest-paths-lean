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
`AppHalfPieces.pieceFacts`. `ClauseBound.Gen.of_par_realizes` verifies the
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

`CountingAdapterRun` is an intermediate source until Lean replays it. The
runtime branch that halts needs an upper bound on the number of transitions,
supplied by the grouping theorem with each query priced at one. Use the same
theorem with the provider's price bound for the operation count. The fuel can
be computed from a wider integer budget using `e ≤ 1` and `K ≥ 2`. The fuel
counter is binary, and its bit length, initialization, and decrements must be
included in the simulation. The per-step encoding cost follows from
`groupingPoly`, `PolyT` and `Carried`. Its application requires proof that
answered query and answer encodings are bounded, that their provider is the
finite one used by the solver, and that retention of the encoded input and
suspended state fits the polynomial simulation budget. A size formula for
the Lean result alone does not establish a finite-tape run.
