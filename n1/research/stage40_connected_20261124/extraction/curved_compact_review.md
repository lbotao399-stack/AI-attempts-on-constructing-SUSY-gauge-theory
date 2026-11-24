# Independent AI review of the curved compact and covariance bridge

**24 November 2026. Human operator: Li Botao. Reviewer: GPT-6 Astra Pro,
extraction agent, separate from the compact and quartic proof authors.**

Reviewed main files:

- [`curved_compact_bridge.md`](../compact/curved_compact_bridge.md).
- [`curved_good_covariance.md`](../quartic/curved_good_covariance.md).

Inputs also checked:
[`shifted_compact_coercivity.md`](../curved/shifted_compact_coercivity.md),
[`weighted_radial_moment.md`](../curved/weighted_radial_moment.md), and
the previously reviewed flat cut and covariance theorems.

**Decision: accept the actual curved GOOD covariance, scalar compact
mixed-region normalization, and scalar two-rough-region spatial estimate
at their stated first-step real coarse-field domain.** All-order marked
connected integration and later interacting-scale propagation remain
separate obligations. This is an AI scope review, not human refereeing
or formal proof verification.

## The compensated action and its analytic GOOD budget

The shifted compact comparison retains the actual stationary field and
the exact constant action there. Its noncommuting filling plaquettes
have identity staircase holonomy, so the positive filling brackets
remain valid while all other plaquettes retain their relative form.
The global normalized-kernel shift estimate uses its complete scalar
normalizer, including the canceled-average locus. The linearly subtracted
local errors sum without a remaining linear term because the true field
is stationary.

The error compensation is an exact addition and subtraction of local
quadratic functions. Its per-link sum is at most `1/(3408 pi^2)` under
the stated curvature restriction. The exact chord bound then leaves the
on-site term `||1-exp(iv sigma/2)||^2/3408` and makes every other atom
nonnegative. Consequently every permitted cut keeps the lower Hessian
`1/6816` at the common center. Its upper bound 25 follows from the
complete action bound and the positive Hessians of every retained atom.

The curved GOOD coefficient estimate retains the full independent
coordinate majorants of each exponential word and normalized kernel.
At radius `1/1920`, the pre-compensation arithmetic is

\[
 5000+486(24+32)+4\cdot2=32224,
 \qquad81\cdot32224=2610144.
\]

The two signs of the compensating quadratics are both included in the
absolute coefficient budget. Their additional rooted contribution is
less than two, so the displayed `10^7` bound is conservative. The cubic
and higher Hessian remainder is bounded using the full coefficient sum,
not just a directional scalar series.

Under the exact restrictions in the curved covariance theorem,

\[
 \frac1{6816}-\frac1{27264}-\frac1{27264}
   =\frac1{13632}.
\]

This includes the complete fine-Pfaffian Hessian and the positive Haar
Hessian. Real exponential derivatives about arbitrary unitary link
centers preserve the earlier complete fine matrix bounds. Regional
Dirichlet fine matrices retain those bounds by zero extension.

The scalar gauge row support has at most `59292<244^2` coordinates and
fine-anchor range twenty; its full row and column sums remain below
6400. With `alpha=1/13959168000` the gauge and fine-Pfaffian commutators
each cost at most one quarter of the new gap. The previously reviewed
absolute one-form boundary realization is unchanged. Thus the curved
covariance coefficient is exactly 27264 with a strictly positive
spatial exponent. The complete quartic includes all three pairings and
three gradient components, giving `9*27264=245376`.

The reviewer requested correction of the typographical superscript
`^{,5}` in that final geometric-sum factor; its intended power is five.
This does not affect the analytic estimate.

## The radial moment does not assume a zero mean

The weighted radial divergence has nonnegative outward flux on every
physical ball face. Therefore its exact integration gives the upper
bound `3 sum w_e` for the expectation of the weighted radial force.
The weighted Hessian conjugation retains at least half the gap, even
though that conjugated matrix need not be symmetric. The force term at
the center is bounded by the stated Young inequality with one quarter
of the gap.

The fine-Pfaffian force constant includes every derivative support
coordinate:

\[
 \frac12\cdot24\cdot4\cdot2592=124416.
\]

All gauge atoms and the Haar Jacobian have zero gradient at the shifted
origin. With `g^2*124416^2<=1/13632`, the radial argument therefore gives
the complete cell moment

\[
 5856\cdot13632\,S_*\,|J|,
 \qquad5856=24\cdot244.
\]

The covariance weight on fine-anchor distance also bounds the weaker
assigned-cell distance used by the radial lemma. The actual coefficient
for the nonlinear partition interpolation is

\[
 13\cdot5856\cdot13632=1037776896.
\]

No conditional mean, global color invariance or flat reference has been
inserted in this calculation.

## Complete scalar normalization and compact suppression

The full and regional fine-Pfaffian ratios are all normalized at the
same actual stationary configuration. Applying the interface estimate
there and at the integration field gives the unchanged factor
`25920^(972 |J|)`. The nonlinear good partition comparison consequently
uses the same scalar denominator as the mixed-region integral.

The cube lower bound includes the nonzero fine-Pfaffian force. Its
adverse exponent per link is

\[
 3+\frac3{13632}+\frac3{2\cdot27264}
   =3+\frac5{18176}.
\]

The actual Haar cube factor remains `2 g^3/pi^4`. The full compact
on-site numerator, after half its energy has paid the bad-cell event,
has exact Gaussian upper integral

\[
 1704\sqrt{426}\,\pi^{5/2}g^3.
\]

Their ratio is precisely the displayed
`852 sqrt(426) pi^(13/2) exp(3+5/18176)`. All powers
`g^(732 |D|)` cancel between the actual local integrals. The scalar
mixed-region estimate has the same interface count 157950 as the flat
case and the explicitly halved confinement coefficient.

For the two-region estimate, the four normalized partitions have the
same common cut base and the actual stationary vacuum normalization.
The interface cross ratio and its vacuum subtraction remain inside the
compact bad integrals. The fine matrix gap, all inverse chains and
their constants are unchanged by the unitary background centers.

The curved scalar insertion derivative is bounded globally, not inferred
from its small-chart norm. The comparison atoms cost less than `10^6`;
the added errors before linear subtraction have derivative budgets
24, 24 and 192. Subtracting their local gradients doubles their sum
to 480. Both signs of the added quadratic compensation contribute less
than one more. Thus `2*10^6/g` is a valid scaled bound. The remainder
of the two-copy covariance and interface restoration calculation then
has exactly the constants and denominator in equations (10)–(12).

## No circular use of the new scalar theorem

The dependency chain is:

1. Global shifted atomwise coercivity and positive compensation.
2. The independent analytic coefficient budget and full GOOD Hessian.
3. The product-ball weighted covariance theorem and its commutator.
4. The weighted radial moment and nonlinear scalar cut partition ratio.
5. The two-copy gauge covariance and exact fine-Pfaffian bridge.

Neither the curved GOOD Hessian nor its covariance proof uses the
new scalar partition ratio or the pair estimate it later supplies.
This establishes the absence of a normalization circularity.

The same checked curved constants also verify the hypotheses of
[`good_marginal_ratio_mixing.md`](good_marginal_ratio_mixing.md), with
`K=12801`, `c=1/13632` and `alpha=1/13959168000`.

## Acceptance boundary

The compact integrals retain all fine gauge fields, every fine Majorana
coordinate, arbitrary retained holonomies and the action at the actual
stationary field. The conclusions are uniform at each fixed real
coarse field in the stated positive intrinsic curvature domain.

An analytic norm in coarse variables must still carry the stationary
field's complete connected coarse dependence. The all-order marked
normalized logarithm and the actual later interacting inputs are not
proved by these scalar estimates. The reviewed packet states those
limitations correctly; no C12 or C13 completion is assigned here alone.
