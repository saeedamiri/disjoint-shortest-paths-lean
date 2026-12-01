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
`ceil(2*g*P/K) + g^2*B` as in `sec-sparse.tex`. The pinned operations and
state limits are natural numbers below the real clique bound, so its floor
supplies both `SolvesCliques` arguments. The solver's `Counted` contract
uses the manuscript's natural ceiling. The size of `(1, 2*K)` in the pin
is `(2*K).size + 3`. Doubling the fixed polynomial exponent absorbs the
extra two in the local state bound.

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
`K ≥ 2`. The native runner uses this fuel to stay within a total recursive
definition. The finite tape host loops until the checked halt condition and
returns the encoded signed integer. Its input consists of the exported record
and the normalized grouping metadata.

`CountingAdapterCosts` connects the solver callback to all four priced wire
forms and derives finite-alphabet bounds for queries, answers and state words.
It also turns a measured successful run into a closed stepped run when given
a stepped provider, with at most three times the measured operations and
space for the retained context, suspended state, and provider. Its fragment
certificates give common polynomial bounds for the pinned transitions.
`CountingAdapterTape` composes polynomial-time fragments into a finite host
that runs on an encoded input and returns the encoded integer.
`CountingAdapterSimulation` composes these statements, including the provider
workspace and state copying in the tape bound. Lean 4.36 replayed these three
modules. The costs replay reported a style warning on the membership proof.

The focused replay used `.lake/check_adapter.py` under the `sparse-machine-adapter`
heavy slot with one compiler and the project watchdog. It used the solver
library at `2f3d27f` copied into the private build root, the pinned replay
library, and the shared read-only Mathlib package paths. Lean resolves `DSPP`
from the first library root containing that package, so the copied solver
objects and the adapter outputs must occupy that same root. The six compiled
modules were `CountingAdapterRun`, `CountingAdapterNumbers`,
`CountingAdapterChecks`, `CountingAdapterCosts`, `CountingAdapterTape`, and
`CountingAdapterSimulation`. The pinned grouping and clique proof imports
were unavailable in this compiler window.

Replay `CountingAdapterNetwork`, `CountingAdapterGrouping`,
`CountingAdapterPieces`, and `CountingAdapter` against the completed upstream
closure. To apply the checked tape composition to the native provider, replay
the `PolyT` proof of its query function and use the pinned `stPolyPlug`
certificate for the retained context and suspended grouping state.

The provider in `CountingProviderRecord` and `CountingProvider` stores
ordinary lists, numbers, and tags. It enumerates the trie keys with a set
present bit and searches those keys on the tape. Its four answers are
compared to the first projection of `PreparedQueries.wire`, whose second
projection remains the abstract price of the existing callback. The tape
simulation includes the full retained record in each transition's polynomial
overhead. `CountingProviderMetadata` separates the row section and bounds the
other records by the fourth power of the dimension envelope. The serialized
positive keys have exponent at most `2 * (4*k + 2*width + 3)` in `n + 2`.
Collecting them also has a quadratic bound in the trie size in the native
record model, including list-spine copying.
For per-operation tape degree `degree`, the exponent becomes the operation
exponent plus `degree` times the maximum of the row and other workspace
exponents. `CountingProviderBounds` drafts these estimates and the absorption
of the row exponent using the harmonic height. `CountingProviderFuel` bounds
the binary fuel length by a fixed sixth power of the metadata size.

The focused provider replay used `.lake/check_provider.ps1` and targeted
reruns of the remaining modules via `.lake/check_adapter.py`, under the
`sparse-machine-adapter` heavy slot. Lean 4.36 with implicit insertion disabled
compiled `CountingProviderRecord`, `CountingProvider`,
`CountingProviderChecks`, `CountingProviderExact`, `CountingProviderFuel`,
and `CountingProviderMetadata`. The native guards covered all four wire tags,
bad indices and widths, an absent positive row, and zero-width slots. The
all-wire agreement theorem uses `propext`, `Classical.choice` and `Quot.sound`.
The agreement and fuel replays emitted tactic style warnings.

`CountingProviderPoly` needs the pinned list closure modules, and
`CountingProviderSimulation` needs the pinned `stPolyPlug` certificate.
`CountingProviderGrouping` uses that composition with the actual grouped
machine once its imports are built. The exponent calculation in
`CountingProviderBounds` needs a local build of `SolverBitWork` and
`SolverSlots`.

The wrapper's `Exact` statement is independent of `TapeMeter`. To obtain
`Counted`, connect the compiled run to the meter, bound the encoded context
and provider space by the solver inputs, and account for metadata conversion
and exact output decoding. A standalone evaluator also needs fixed numeral
values for the piece constants and the fuel exponents. The tape theorem
applies to the represented provider. The numerical `Counted` interface
accepts an arbitrary priced callback and does not contain its finite record.
The solver's closed tape theorem must therefore use the prepared-provider
specialization, alongside the numerical bookkeeping theorem.
