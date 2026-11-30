# Directed k Disjoint Shortest Paths in Lean 4

A Lean 4 / Mathlib formalization of the paper *Directed k Disjoint Shortest Paths Is
Polynomial for Every Fixed k* (Saeed Amiri).

The main theorem, `DSPP.thm_main` in `DSPP/Main.lean`, states two things:

- **Correctness.** The guillotine table defined in `DSPP/Table.lean` accepts at its root exactly
  when the instance has k pairwise vertex-disjoint shortest paths.
- **Size.** The work of the table, counted over its entries, splits and interfaces, is at most
  `f(k) · n^(6k²-4k-1)`. The recursion from the root visits only entries, so this covers the
  evaluation of the root.

`DSPP/Examples.lean` gives an explicit instance, showing the hypotheses are satisfiable.

Further results:

- `DSPP.thm_main_multigraph` (`DSPP/ParallelArcs.lean`): thm:main for inputs with parallel
  arcs.
- `DSPP.prop_arcdisjoint`, `DSPP.prop_arcdisjoint_acyclic`, `DSPP.prop_edgedisjoint` and
  `DSPP.cor_edgedisjoint` (`DSPP/EdgeDisjoint.lean`, `DSPP/EdgeDisjointCor.lean`): the arc- and
  edge-disjoint versions.
- `DSPP.Instance.extract_isSolution` (`DSPP/Extraction.lean`): the paths read off the table
  form a solution whenever the root entry is true.
- `DSPP.cor_edgedisjoint_solution` (`DSPP/EdgeDisjointCor.lean`): the paths read off the table
  on the reduced instance, mapped back to the input graph, are arc- or edge-disjoint shortest
  paths whenever the root entry is true.
- `DSPP.cor_waypoints` and `DSPP.cor_waypoints_route` (`DSPP/Waypoints.lean`): routes through
  prescribed vertices, decided by the table, and a route read off the table's solution.

**Status:** all of the above, with `DSPP.thm_main` and `DSPP.cor_undirected`, are fully proved:
`#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`, and the library
contains no `sorry`. Each Lean
theorem is named after its label in the paper, which its docstring also gives.
`DEVIATIONS.md` records where a Lean statement differs in form from the paper, and what is
not formalized (only a machine model for the preprocessing).

## Logarithmic exponent

The endpoint table for Theorem 6.1 of the logarithmic-exponent continuation is
in `DSPP/Logarithmic`. It retains a minimum-length arc per ordered pair for preprocessing,
generates cells from input comparisons, and materializes path witnesses in the
table.

- `DSPP.Logarithmic.ExactReal.normalizedRealDSPP` certifies the indexed normalized
  solver in the exact-real arithmetic model. It obtains the DAG and centered
  coordinates by bounded relaxation on the input weights.
- `DSPP.Logarithmic.ExactReal.realDSPP` applies to positive real lengths with
  an exact scalar comparison primitive. It covers directed multigraphs and
  returns original arc labels.
- `DSPP.Logarithmic.Preprocess.IndexedBinaryInput.indexedBinaryDSPP` certifies
  the decision, witness and bit work for explicit binary rationals. The replay
  returns the executable solver's exact answer. A positive answer is a vector
  of lists of original arc labels and vertices.

The binary replay uses the same prepared arrays, sorted vertex order, cell
and table generation, and witness recovery as the solver. Its random-access
bit model charges comparisons, additions and subtractions linearly and schoolbook
multiplication and division quadratically in the maximum signed operand or result
width. Field accesses pay for the address, payload and control widths. For explicit input
length lower bound `L`, the theorem gives `O(L^38 + L^30 f(k) (n+1)^e)`, where
`e = 54540 * (k * log2 (k + 1))`. The exact-real work bounds use arithmetic
visits and table loop slots.


## Building

Requires `elan`. Then run:

```
lake exe cache get
lake build
```

Toolchain: Lean 4.36.0, Mathlib v4.36.0.
