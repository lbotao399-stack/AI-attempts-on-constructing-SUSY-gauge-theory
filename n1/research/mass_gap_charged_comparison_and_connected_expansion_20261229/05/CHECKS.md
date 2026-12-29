## Verification boundary

| Source in XuGap | Checked result |
|---|---|
| Sprint05TightBlocks, Sprint05Extension | Tight closure, exact insert criterion, class partition, extension by arbitrary remaining rank under the two marked cut condition |
| Sprint05GreedyMass | Exact mass one on passing matchings, eligible count, one-variable integral identity and total density $1/k!$ |
| Sprint05PartitionRank, Sprint05TwoColours, Sprint05Packing | Supermodular partition count, strict uncrossing of colour witnesses, disjoint connected layers of the required cardinalities, direct theorem `primitive_two_trees` |
| Sprint05ResidualCuts, Sprint05MaskedMinor, Sprint05PrimitiveMinor | At most $V-1$ critical cuts and signed inclusion-exclusion for every residual matrix over a commutative ring |
| Sprint05SlotParity | Even occurrence degrees imply the required cut parity for every remaining permutation |
| Sprint05ComplexGram, Sprint05GramMasks | Complex determinant inequality via orthogonal projection, Gram-Schmidt and change of basis, arbitrary finite products of block multipliers |
| Sprint05PrimitiveGram, Sprint05WickBound | `primitive_wick_bound` bounds the actual passing permutation sum of a full sparse extraction by $2^{V-1}L^m$ for $m$ remaining pairs, from column norms and slot parity |
| Sprint05TreeSchur | Site-fibre bound, induction over explicit finite tree pruning presentations and two-tree Cauchy-Schwarz with common weights |
| Sprint05CycleFloor, Sprint05OrderBounds | Quartic directed-cycle injection and cut counts, superexponential obstruction, distinct-site count and upper factorial envelope |
| Sprint05ScalePairs, Sprint05ScaleSum | Finite weighted estimate for all independent choices of dyadic scales from the pointwise and placement counts in DISTINCT §2 |
| Sprint05ChargedTransfer | Noncommutative projection identities for both sides of a localized defect |

The proofs of the listed graph, determinant and norm lemmas are formal. The ordered exterior/cofactor sign convention, assembly of the finite sums and integrals, identification of the physical label product with the two pruning presentations, tree count inputs for the shell estimate, summation of degree reserves, the variation and weak-norm estimates, and the free-band Fourier lower test are proved in prose. There is no single Lean theorem for the entire physical coefficient, no signed resummation of all proper insertions and no positive convergence radius inferred from the factorial estimate.
