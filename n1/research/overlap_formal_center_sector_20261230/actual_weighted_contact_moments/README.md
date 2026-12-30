# Joint contact moments and Majorana saturations

[Issue #1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655) · `overlap-formal-center-sector-20261230` · D11/A09 · `adjoint_overlap`
Renko6626, human operator. OpenAI Codex with same-family AI review, 30 December 2026. Local supplier in `n1/research/overlap_formal_center_sector_20261230/actual_weighted_contact_moments/` from main `2132234d97c878a75827fbc268fe8642d228f42d`. The maintainer retains [#1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639).

[Proof for ordinary and mixed rows](Saturation.md) · [Tile comparisons](Tail.md) · [Sharpness and recovery](Witness.md) · [Build and review](Build.md) · [Pins](pins.json) · [Replay](replay.txt)

## What the estimates give

The previous `actual_contact_integral` at `7ffe0f82ca6d2f6b31e2874357b1a18f927b5274`
left open joint moment control along the fitted family. The finite result
here combines its literal Haar insertion with the spectral nonnegativity
theorem at `863ebcae41a0d6cfca0b2ce6a9da2fa39205e1bf`. The quantitative
paper argument uses specified analytic inputs from
[#907 F](../../overlap_d11_nonexact_center_flux_20261226/sources.md).
F already gives delayed balanced estimates and a reduction to low lists.
The steps below quantify the coupled error, retain the low lists themselves
in a finite set of scalar budgets, and combine locality with the projection
estimate for a compact saturated pair.

Put $c_j=[m^j]p_m$, $z_j=\int c_j\,d\mu_B$, $Z=Z_{0,0}$ the
**untwisted** massless integral using the same coupling, $d=aN$,
$\delta=\beta^{-1/60}$ and $\epsilon=\exp(-c n^4\delta^4)$
with $n\asymp a^{-1}$ the side of the observation tile. Constants and
$c>0$ may change with the fixed orders and compact region.
In the table $R$ denotes a fixed product of absolute mixed minors
and absolute differences from their prescribed values, with $r$ the
total power of the differences. All factors depend on the same links.

| Quantity | Undivided bound on the specified fitted selection | Proof |
|---|---|---|
| $\int R c_j\,d\mu_B$ at any fixed power | $C\delta^r z_j+\epsilon Z$ | S2–S4 |
| Discrepancy from taking the negative two-pair determinant after averaging, multiplied through by $z_h^2$ | $C\delta^2 z_h^2+\epsilon z_h Z$ | S13 |
| $\int R$ times the absolute single zero-pair saturation against $d\mu_B$ | $Ca\delta^{r+2}d^{-4}z_1+a\epsilon Z$ | S9–S11 |
| $\int R H_t\,d\mu_B$ for the full $2t$-ordinary spectral variation | $C_t\delta^{r+2t}\sum_{l=0}^t B_l+\epsilon Z$ | S5–S8 |
| Same variation restricted to nonempty kernel | $C_t\delta^{r+2t}d^{-4}\sum_{l=1}^t B_l^++\epsilon Z$ | S14 |

For $B_l$ delete the $l$ **smallest skew pairs** from the singular
product, require that those deleted have $\sigma\le a$, integrate
and multiply by $a^l$. In $B_l^+$ restrict also to one through $t$
kernel pairs. $B_0=z_0$. Writing $U_l=a^l z_l$, one has
$B_l\le(1-a^2)^{-l/2}(U_l+\sqrt{U_{l-1}U_{l+1}})$ for $l>0$.
This pays for the entire fixed-degree ordinary variation in actual
vacuum coefficient units. A half-deleted nonreal doublet explains
the adjacent degrees. An [exact example](skew_checks.py) forbids
using only the same degree in general.

The compact zero-pair estimate gains $\beta^{-1/30}$ *and* $d^{-4}$
in its leading term. The proof first localizes a kernel vector with
a smooth physical cutoff. Exponential overlap locality makes its
high spectral component small in terms of the **local** kernel norm.
Only after this estimate do we average the restricted trace by signed
translations. This avoids independence assumptions. Under odd support
parity the single zero pair gives the full two-excess ordinary reading.
The general singular-stratum argument uses one local trace irrespective
of the multiplicity.

## Actual observable and domains

Use one real-adjoint Majorana field on $12N^4$ slots, equal even
sides, periodic fundamental $SU(2)$ links, four AP fermion seams
and externally fixed binary plaquette periods. The corrected face
law is $W_\beta(G)=e^{\beta\operatorname{Tr}G/2}w(G)$ with the
[original collar](../../overlap_adjoint_20261205/gauge_weight.md)
and $G=(-1)^{B_f}U_f$ on each face. Its product multiplies positive-bond
probability Haar to give $d\mu_B$. Use $D=(1+\Gamma\,\mathrm{sign}H_W)/2$,
$D_m=m+(1-m)D$, $C=\mathrm{spinJ}^{-1}\Gamma$, $p_m=\operatorname{Pf}(CD_m)$
with positive field exponent and increasing site, spin, color orientation.
The physical coupling is the common fitted $\beta$ including its collar
shift. There is no sea mass. Algebraic evaluations at mass one and
the comparison in Tail §3 do not change the measured law.

For raw rows $v(x)=a^2 f(ax)\otimes h(x)$ take the unit compact $C^1$
family of F (14), an increasing plane, and $h$ a column of the
four-leaf $Y=F/g$ with $g=2/\sqrt\beta$ or its row polar
$(YY^T)^{-1/2}Y$ set to zero at rank loss. The polar choice is Borel.
There is no extra power of $g$ multiplying an unscaled clover row.
For stacks $V_e,V_o$ use odd sources on the left, equation rows
$A D_m$, $A=a^{-1/2}V_e$, ordinary rows $\sqrt a V_o$ and the correction
$\exp(-\xi^T A D_m C^{-1}A^T\xi/2)$. By F (16) the balanced left-source
coefficient for $k$ pairs, at degree $j$ in mass, is
$$
 (-1)^{\binom{k}{2}}\int c_j\det M\,d\mu_B,
 \qquad M=V_e C^{-1}V_o^T .
$$
Thus each entry has a site weight $a^4$. The one-pair sign is plus
and the two-pair sign is minus. Field order adds $(-1)^k$.
At $j=1$ the mass extraction includes motion of the equation and of
the negative correction. A divided propagator at a vacuum zero is
undefined. The absolute-integrand bounds allow a gauge spectator
of modulus at most one. S13 uses the original moments without a spectator.

Use the common four-AP fitted depths and periods in
[spin limits §3](../../overlap_adjoint_20261205/overlap_spin_limits_dec25.md),
with no refit by sector. Tail §2 verifies from the explicit D02.1
onsets why the estimate $M_Ts=o(\delta^4)$ holds there. A logarithmic
slope alone would not give this. The table also covers the ordered and
delayed families in that domain. On the distinct faster D11 cubes,
[Tail §3](Tail.md) gives a two-term balanced estimate at every fixed
order for all 64 labels, using a product comparison only to bound the
exceptional event. The stronger sector-relative all-order conclusion
there is proved from the stated additional lower comparison for the
23 labels with a literal unused axis. S2 and the table's ordinary
estimates are confined to their own geometry.

## Verified finite results and tests

Import `MomentEvent` and open `Moment1655` using [Build](Build.md).
The five modules jointly import the original frozen YM code and
exact local predecessors.

* [MomentHaar](MomentHaar.lean) gives a weighted integral identity, variable majorants, and vanishing of the balanced coefficient when the corresponding vacuum integral is zero.
* [MomentSpectral](MomentSpectral.lean) matches the empty program to the actual oriented polynomial by extensionality. `spectral_nonneg` and `spectral_id` discharge the real nonnegative coefficient hypotheses on the closed support at even side.
* [MomentPoint](MomentPoint.lean) proves the polar column norm bound by positivity of the complementary projection, the actual $a^4$ spin-color sum and the signed two-pair identity.
* [MomentBound](MomentBound.lean) proves `polar_one` and `polar_two` with deterministic spin envelopes and `mixed_one` and `mixed_two` with continuous joint cost inside the integral for either tag. The polar envelope $\sum_x|a^4 f^T C_{\rm spin}^{-1}g|$ is uniformly bounded on the fixed compact test family by its scaled site count. This gives a pressure-free fixed-degree normalized polar estimate when $z_j>0$.
* [MomentEvent](MomentEvent.lean) proves bounded measurability at every balanced degree, `weighted_moment` for natural powers given the event and the two pointwise costs, and `adjacent` for the actual integrated neighboring coefficients given the squared pointwise majorization. Use target $(-1)^{\binom{k}{2}}\det M^*$ in the moment theorem. Its Lean argument `k` indexes the mass coefficient. The analytic construction of the event and the skew omission lemma are paper arguments.

[Witness](Witness.md) constructs admitted constant links with a free AP
direction and $p_0>0$ attaining the deterministic clover powers for
fixed compact tests. It recovers a squared mixed error using 16
two-pair readings. A synthetic three-atom law separates second moments
from cubic control. Its probabilities are deliberately assigned. The
checks in [moments_checks.py](moments_checks.py) and
[skew_checks.py](skew_checks.py) use exact arithmetic.

## What remains open

The uniform estimates depend on F's pure tile and projection inputs,
the untwisted pressure comparisons cited in S2, and the specified
trajectory. Tail lists the separate hypotheses for faster cubes.
Flux-to-index parity is external. The earlier even and Cut results
supply finite positivity for the 36 even labels. No positive integrated
odd denominator or R8 estimate is assumed. For statements relative
to $z_h$ one needs $z_h>0$ and, when absorbing the untwisted remainder,
the quantitative lower condition S12 or a sufficient pressure bound.
Even then controlling $B_l/z_h$ for the remaining low ordinary
saturations is a separate analytic problem. The 41 remaining faster
labels lack the all-order sector-relative comparison in Tail §4.
There is no claim of a continuum or thermodynamic limit, a comparison
identifying distinct flux partitions, a supersymmetry normalization,
a result for the owner integration lane, or a milestone change.
