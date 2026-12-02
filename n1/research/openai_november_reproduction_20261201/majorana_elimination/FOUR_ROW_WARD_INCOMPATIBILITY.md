# Exact four-row incompatibility distance

Let \(s,c,\tau\) be real columns of undivided rows in common physical units, and \(M=[c\ \tau]\), with two original fit rows and two electric holdouts. When \(M\) has rank two,
\[
\inf_{\mu,A}\|s+\mu c+A\tau\|_\infty
=\max_{\substack{|I|=3\\\operatorname{rank} M_I=2}}\frac{|\det[c\ \tau\ s]_I|}{\sum_{j<k,\ j,k\in I}|c_j\tau_k-c_k\tau_j|}.
\]
The dual of distance to the column space in \(\ell_\infty\) maximizes \(z^Ts\) over \(M^Tz=0,\|z\|_1\le1\). If the distance is nonzero, a maximizer can be chosen at a vertex of the intersection with a fixed sign orthant, supported on at most three rows: otherwise the two constraints and active \(\ell_1\) budget admit a nonzero perturbation in both directions. A three-row support of rank two has a unique null vector up to scaling, whose entries are the alternating minors. If the rank on a support of size \(k\) is less than \(k-1\), the same perturbation proves it is not a vertex. A smaller support therefore extends to a rank-two triple by choosing independent additional rows, with the cofactor of each added row zero. Conversely every normalized alternating minor vector is feasible in the full dual. When \(M\) has rank one, use the pairwise determinant and the sum of absolute entries of a spanning column. Rank zero gives \(\|s\|_\infty\). The same rank-one rule gives the exact distance at a fixed target mass when only mixing can be eliminated.

For the [period-48 compact electric result](compact_electric_holdout.md), this criterion tests every triple with its own denominator, even near a zero of the preferred calibration determinant. The four-row distance is a negative diagnostic for *any* two-parameter fit, not permission to tune against the heldouts in a positive validation. Use one fit on the two full rows, then report both electric projections. Unrestricted expectation is required before applying a physical acceptance test; a conditioned tube result alone cannot decide the original sign.

On the affine orbit-mixture line the minors have degree at most two and the determinants degree at most three. For exact scalar rows, certify a trial floor by splitting at the real roots of the minors and comparing the cubic determinant against the signed sum of minors on each cell. The union of successful triple cells must cover the parameter interval, with separate checks on endpoints at which a chosen denominator vanishes. With archived interval inputs, an outward interval lower numerator divided by the interval upper sum of minors gives a valid lower distance for the entire cell. Maximizing over all four such bounds is safe; one need not infer a pointwise determinant from rounded centers.

## Replay at the original period-48 two-orbit intervals

The baseline replay passed the three pinned input digests and reproduced its two shared-denominator floors, \(1960\) and \(2158\), in units of \(10^{-12}\) at negative and positive mass. Using the same source rows and the same 2,000 cells, and maximizing the individual four triple bounds before taking the minimum over cells, gives the following strictly certified lower floors:

| Bare mass | Worst cell (zero-based) | Certifying triple (zero-based rows) | Lower floor in \(10^{-12}\) units |
|---|---:|---:|---:|
| \(-1/2592\) | 118 | \((0,1,3)\) | \(2760\) |
| \(+1/2592\) | 122 | \((0,1,2)\) | \(2689\) |

The cell enclosures cover the endpoints including both possible singular fit locations. Positive-Pfaffian orbit-tube continuity preserves any strict lower threshold below the certified exact minima for sufficiently small tubes. These stronger bounds concern the same conditioned family; no unrestricted determinant, heavy mass \(m=-1/2\) sign, or reviewed score increase follows. Reproduce with `python3 -IB check_all_triples.py --source-dir DIR`, where `DIR` contains the three pinned archive inputs from the baseline verifier. [Exact four-triple replay](check_all_triples.py).
