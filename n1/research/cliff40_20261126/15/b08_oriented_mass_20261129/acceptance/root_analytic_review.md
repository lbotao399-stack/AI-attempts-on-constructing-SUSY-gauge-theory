# Coordinating independent analytic review of the bounded results

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`; human operator Li Botao.
29 November 2026. This is an internal AI analytic review of proofs
authored by `/root/coarse_mass_35` and `/root/oriented_center_35`,
and of the separate current-relative comparison authored by
`/root/oriented_acceptance_35`. It is not external human refereeing
or formal proof-system verification. Root also wrote the packet
summary and does not count this as an independent review of that summary.

## Frozen proofs

- Temporal comparison: SHA-256
  `a8ec683abd738ed69247756d718e875d06da62c22a2a6f3b2b8262ca2886d3e2`.
- Parity calculation: SHA-256
  `e08c402a7f53276d780c72ac90ac82fcc927ab5bd22be13c339314b694b58487`.
- Available-anchor comparison: SHA-256
  `8b266b97778ccdbee10f2e7b39510224d61a03b9d942765e8064646784bdcbb5`.

All original sources were checked against the fresh, untruncated input
tree `352b70b2cac5afa684992af3afd65d48dc84ab47` at commit
`c8b274878f901690f7f3a9e6861bcdaba3c1fdf3`. The five temporal-comparison
and three parity source copies have their exact input Git blobs and
SHA-256 identities. A stale guessed path for the inherited rough
transport supplier was corrected to its actual input path before freeze;
its copied bytes were already exact.

## Temporal comparison

I rederived the spatial-block accretivity bound `(1+m)I`, unitarity of
the full temporal hopping and the exact inverse series. All original
spinor coordinates, spatial hops and seam signs remain. A closed walk
with odd temporal winding needs at least `N` hops, whereas a path
between source supports on an arc of length `L` needs at least `N-L`.
The latter statement extends to arbitrary unit rows on that arc by
vanishing of every smaller-order entry and the full tail operator norm.
It does not restrict the physical inverse.

The trace dimension `12N^4`, factor two between the two spin structures,
and Pfaffian factor one half give the exact log-Pfaffian bound
`12N^3/[m(1+m)^(N-1)]`. Positivity of the normalized oriented Pfaffian
at positive mass follows from the complete accretive matrix and
continuation from the positive leading mass coefficient. No modulus
replaces the signed physical Pfaffian. Both positive-mass partition
functions are included before taking their normalized-density ratio.

I independently summed the mass-differentiated series. Each temporal
term has `k+1` positions for its extra inverse spatial block. This gives
equation (15), while the complete diagonal trace gives equation (16).
In the connected mass estimate (18), changing the source coefficient,
changing its full Pfaffian score and changing the normalized measure
give respectively the coefficients `24rN^4`, `24N^4`, and `18N^4`;
the conditional derivative supplies the remaining `r` normalization
coefficient. The coupling covariance has constants `48rN^4` and
`36N^4`, with the explicit `-1/beta^2` derivative of the original
cubic source retained separately.

The original complete rows give `576`, `288` and
`331776=2*576*288` in the actual two-history bounds. After the exact
electric/electric cancellation, the two direct numerator errors have
exponent `N-2`; the determinant errors have exponent `N-1`. The
unaffected propagation factors leave `2t-2` and `2t-1` in the density
terms. Product measures supply the exponent `48N^3/[m(1+m)^(N-1)]`.
These are bounds for the original normalized integrated quantities,
not products evaluated on one shared gauge field.

The final text explicitly retains the extra `c_2` and `c_2^2`
normalization derivatives. Its cubic-source extension keeps the full
coefficient sum symbolic; it does not claim an evaluated numerical
bound for that sum. Its fixed-degree asymptotic assertion is at each
fixed positive mass and permits polynomial source-coefficient growth.
It does not extend through zero or to a negative tuned family.

## Parity and the remaining relative comparison

I rederived `(i gamma_0)^T C(i gamma_0)=C`, the complete-site Berezin
determinant one, and both unchanged scalar trace functionals. Full
clover reflection changes the electric curvature sign, while the
Clifford bivector sign restores the same `i gamma_0` transformation
for both complete current spinors. The mixed readouts are even. The
full defect argument transports both endpoint derivatives, the spatial
divergence and all normalization contacts. It yields no center value.

For the separate anchor comparison, the original full rows and trace
norm give `1152N^(3/2)`. Dividing that direct upper budget by the stated
input lower anchor and using the exact mass cap gives the displayed
lower bound on the resulting budget,
`2985984N^(9/2) exp(2051N^4)`. This is not a lower bound on the actual
error. It identifies a failed use of those particular estimates, not
an obstruction to every possible correlated calculation.

## Verification and acceptance scope

Root ran the final optimized temporal verifier successfully: five
exact method groups and five separately counted source pins. Root
also replayed the six parity groups and three anchor-arithmetic groups.
All passed. The auxiliary lattice is `3 x 1 x 1 x 1`, with all 36
fermion coordinates and mass `1/2`; it is outside the original mass
cap and is not a physical endpoint check. The full proof, not this
fixture, establishes the stated all-volume positive-mass bounds.

No actual mixed signed center, physical response determinant exclusion
at a small-residual mass, original `N=36` integral, or admissible tuned
family has been supplied. The fixed-coupling regularity theorem and
PR 218 joint enclosure are inherited inputs and earn no repeated
credit. The remaining acceptable routes include any valid original
controlled-residual or existence proof; separately oriented centers
are not made mandatory. Supported new completion credit: **zero**.

Signed: ChatGPT, GPT-6 Astra Pro, `/root`.
