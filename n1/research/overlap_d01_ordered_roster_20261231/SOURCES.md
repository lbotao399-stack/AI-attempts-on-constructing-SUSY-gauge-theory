# Physical inputs and scope

## What was read

The motivating question is the [six-slot calculation in packet 152](../native_referee_source_packet152_20261231/U13-actual-minimal-even-six-slot-internal-high-matching-reduction-dec31.md), read on commit `1e91991171528ed8314cb10e78b91bf861116464`. The parent source and verification chain is the [four-slot package](../overlap_d01_four_measurements_20261231/SOURCES.md) on that commit. [Sharp positive sources](../overlap_adjoint_20261205/SharpResonance/positive.md) and the [positive sea start](../mass_gap_d01_vanishing_sea_mass_20261229/start.md) use different scales. The [analytic estimates](../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md) require their original hypotheses.

The packet uses two complete old lines and two external slots. Start after its accepted undivided row replacement. The old and external roster is fixed. The mass is $t=a\rho$ with $\rho=L^{-\lceil\sqrt u\rceil}$. The high cut in our notation is $b=aB$. When both external heights are low, a surviving high contraction must join two old slots. Thus at degree six the positive-mass estimate includes exactly the internal-high case there, as well as terms with a high external end when these are retained. The packet does not assume a general high-degree bound. The general bound here increases the number of required high contractions with the degree.

## Checked implication

Use the [signed identity](../overlap_d01_retained_pairs_20261231/SeaChiral/Signed.lean) with its charge convention. The required hypotheses for each fixed frame row $i$ are the Weyl property almost everywhere, integrability of the signed reading and the estimate of its integral by $t T_i Z_t$. The sum of $T_i$ is at most $P$. This follows in the packet application from its claimed signed sharp transfer estimate after matching constants. The mismatch of charge $\pm2$ with the index in $4\mathbb Z$ is part of that physical argument. [Receipts](SeaRoster/Singleton.lean) exposes the estimate itself. It does not derive the signed transfer, physical chirality registration, auxiliary marginal or uniformity in a new roster.

The matching calculation takes a sum of absolute values *within the one original integral*. It allows a bounded multiplier on each tuple. At positive mass the majorant also allows a pointwise subcollection of matching terms, since all summands in the majorant are nonnegative. Measurability of selected sums remains an explicit requirement. Reassembling a compressed observable uses the actual adjugate and all prescribed normalization factors. Cutting out some of its terms creates no separate covariance.

For $X=x^\eta$, write the combined row bound as $D_*=LaX/\beta$, with $L$ here a fixed roster constant, and the combined singleton bound as $P=K\beta/a$. Then

$$
N_s (D_*/b)^s D_* P = N_s \left(\frac{LX}{\beta B}\right)^s LK X .
$$

At $s=1$ this is $45L^2K X^2/(\beta B)$. For $\beta$ comparable to $x\to\infty$, $B=x^{-\lambda}$ and $\lambda<1-2\eta$ with $\eta\ge0$, both the six-slot bound and the price of each extra high pair tend to zero. The Lean [rate interface](SeaRoster/Rates.lean) takes the corresponding smallness and eventual comparison as inputs. The mere inverse bound $1/t$ would introduce $1/\rho$ in place of $1/B$.

## Closed-interval estimates

The literal overlap field covariance includes a contact. The closed-interval proof uses the [original field identity](SeaRoster/Expansion.lean), the [oriented vacuum factorization](SeaRoster/Factor.lean) and the [continuous normalized line](../overlap_d01_four_measurements_20261231/SeaFour/Path.lean). The [physical vacuum comparison](SeaRoster/Vacuum.lean) for a moving denominator additionally requires the stated scalar budget. Such a comparison is unnecessary for the positive-mass estimate. The thin-column criterion is proved for the whole ordered word, with common slot choices across its matching terms. It cannot be applied after splitting that word into individual matchings.

The uncovered low-height projection, interacting estimates on that projection and the passage through subsequent physical layers remain separate obligations. This calculation changes neither the accepted positive sea trajectory nor the status of the strict zero-sea problem.
