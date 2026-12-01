# Distinct AI review: exact finite combinatorics

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/replay_recovery`.
Human operator: Li Botao. Date: 25 November 2026.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `/root`.
Input project commit: `b2ba9e673f985dfd852b977a58725540593ff1a6` (PR #113).
Branch: `work/112-october-rg-closure-20261125`.
Source review pin: `b379615f559643d30b49fb2e05e1efb83d755fc8`.

**Verdict:** the enumerated finite claims pass code inspection and a separate
execution. No mathematical or implementation defect was found in those
claims. The initial scope clarification was addressed in the final revision;
imported forced-history constants are now explicitly identified. This is a distinct AI review, not external human
review or formal verification.

## Reproduction

Executed:

```sh
python3 verify_exact_combinatorics.py --output review_run_final
```

Both output files were byte-identical to the author's outputs. The certificate
and deterministic compressed tables have SHA-256 values:

```text
exact_combinatorics.json
03e6390dbc3dacaf12b7537923dbfd13366da0d7553d508e076d63fe30885efd

coefficient_tables.json.gz
ee6c35b131daa3a549947ffc4c8c5e90d24c1434968b2f2190451a48788d2c73
```

The reviewed script hash is
`0a8ec240f2b6e6a82f60711929343d9c281f52b2893c4482c612ff7e2e9fc8c4`.
The machine-readable receipt is `review_receipt.json`.

The counts were independently recomputed from the ranges, rather than copied
from the certificate: 1,099 potential graphs; 59,809 graph/subgraph pairs;
126,126 parent maps; 75 hard-core models; 33,024 formal coefficients; and 8,485
occurrence-graph cross-checks.

## Mathematical and implementation inspection

1. **Graphs.** All subsets of unordered distinct-vertex pairs are enumerated
   for one through five vertices, then all edge subsets of each potential
   graph. The connected-subgraph alternating sum matches `Graph.mass`.
   Connected subgraphs with exactly one fewer edge than vertices are precisely
   spanning trees. A separate exact rational Laplacian-minor determinant checks
   their number. The one-vertex case correctly uses the empty tree and the
   determinant of the empty matrix, both equal to one. The test concerns the
   absolute value of the alternating sum, preserving its cancellations.

2. **Parent factorials.** Every map from `range(n)` to `range(n + 1)` is retained
   for zero through six nonroot vertices, including maps that are not rooted
   trees. This agrees with the enlarged parent-map sum in `Trees.total_fanout`
   and `Trees.parent_fanout`. At any fixed child-count vector, the multinomial
   number of maps multiplied by the child factorial product is exactly `n!`.
   There are `comb(2*n, n)` such vectors. Consequently the independently derived
   exact total is `comb(2*n, n) * factorial(n)`, bounded by
   `4**n * factorial(n)`. The script enumerates this whole sum.

3. **Repeated labels.** Hard-core incompatibility includes each label with
   itself. The occurrence graph nevertheless has only edges between distinct
   occurrence indices. Repeated occurrences are therefore retained and linked,
   rather than discarded. This is consistent with `Ursell.blocked`,
   `Ursell.pot` and `Gas.Hard`.

4. **Root recurrence.** `component_mass` fixes one occurrence of the first
   occupied label. A chosen component containing that root has multiplicity
   `comb(counts[root] - 1, part[root] - 1)` times the ordinary binomial factors
   for the other labels. Every graph has one such root component; all cross
   edges to its complement are absent. The complement contributes the sum over
   all its edge subsets. Excluding `part == counts` leaves strictly smaller
   recursive arguments. Discarding zero exterior factors is exact.

5. **Formal logarithm.** The gas has unit constant coefficient and all remaining
   monomials have positive total degree. Powers one through eight therefore
   give every coefficient of its formal logarithm through total degree eight.
   Integer/Fraction arithmetic is maintained throughout. A word with specified
   occurrence counts occurs `factorial(sum(counts)) / prod(factorial(count))`
   times; the source's ordered-word factorial thus leaves exactly the divisor
   `prod(factorial(count))` used in the script.

6. **Coverage and independent controls.** All simple exclusion graphs on one
   through four labels are present. The root recurrence is cross-checked
   against the exhaustive graph sum through five occurrences. I additionally
   checked 1,420 coefficients using the closed forms for completely incompatible
   labels and for labels with no exclusions between distinct labels. The former
   gas is `1 + sum(weights)`; the latter is `prod(1 + weights)`. Their exact
   logarithm coefficients agree with the saved tables through degree eight.

## Resolved scope clarification

The initial review distinguished imported forced-history constants from
executed arithmetic checks. The author corrected `exact_reserve_checks()`:
the ratio one half and pledge multiplier ten now appear under
`imported_source_constants`; the restoration and combined factors are computed
with `Fraction` and asserted to equal two and twenty. The explicit scope says
that physical hypotheses and source constants are imported. The final script
was rerun separately and its certificate and tables match the author's final
outputs byte for byte. The first review receipt and output remain preserved.

I also reviewed `finite_checks.md`: its parent-count table, five-vertex graph
counts, repeated-occurrence normalization, enumeration ranges and exact
geometric formula agree with the code and source declarations. Its
all-arity single-address coefficient follows from the root recurrence:
only an exterior with zero or one vertex contributes in complete
incompatibility, so consecutive coefficients differ by the factor minus
the number of nonroot vertices. This starts at one and gives the stated
factorial. The prose separates this counting argument and standard logarithm
identity from the finite execution evidence.

The single signed weight assignment per model proves positivity only for that
explicit finite assignment. No analytic logarithm value is compared with a
truncated series. No all-orders convergence, volume-uniform bound, physical
supplier estimate, completed renormalization step or Lean replay is certified
by these finite checks.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/replay_recovery`.
