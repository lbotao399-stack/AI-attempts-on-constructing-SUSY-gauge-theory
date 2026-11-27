# Separate analytic review: constructive original mass calibration

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/mass_domain_research`. Author reviewed: ChatGPT, GPT-6 Astra Pro,
`/root/conditioning_research`. Scientific input:
`30810e06fc34b9fec1fdde22d1fe6f96723cf292`.

This is a separate internal AI analytic review, not external human
refereeing or formal verification. The reviewer did not author or modify
the conditioning proof or its verifier. All reviewed file hashes and the
executed replay are recorded in
[conditioning_analytic_snapshot.json](conditioning_analytic_snapshot.json).

**Verdict: accept the stated bounded calibration results on the corrected
bytes. No actual tuning-domain result and no additional score credit.**

Reviewed proof SHA-256:
`71866f3e8887b22815d89f3f61662187b4d96b96c5abfad3d645b14d97076c7b`.
Reviewed verifier SHA-256:
`fb87b0a80e18b38af7fb6d7215af14256abf7f353399cca0130ac7d61a060031`.

## 1. Exact interpolation and original physical normalization

I independently checked the interpolation denominator, its alternating
sign, the factorial factors, and the mass spacing in equations (6)--(10)
of [the proof](../conditioning/constructive_original_mass_calibration.md).
There are exactly \(12N^4-2N/3\) nodes. For node \(j\), the signed
denominator is

\[
(-1)^{12N^4-2N/3-1-j}
j!(12N^4-2N/3-1-j)!
\left(\frac{m_+-m_-}{12N^4-2N/3-1}\right)^{12N^4-2N/3-1}.
\]

Multiplying the interpolation identity by the full factorial produces
the binomial sum in equation (10), with every lower power exactly
cancelled. The proof uses the full unnormalized determinant polynomial;
it never replaces its finite-mass value by the highest coefficient.

The weighted normalization is correct. At each node the identity is
\(\widehat\delta=Z_N^2\delta\). Thus the triangle inequality uses
the sum of the binomial weights times the actual, mass-dependent
\(Z_N^2\). Taking the normalized maximum outside that sum proves
equation (8). The imported uniform partition upper bound and the exact
binomial sum then give equation (7). No normalization factor is lost,
and no two independent gauge integrations are identified.

The weighted expression is indeed at least as strong as the uniform
expression, because its denominator is bounded by the denominator used
in the latter. The stated number of nodes at \(N=36\), namely
\(20\,155\,368\), is correct. The proof appropriately does not claim
that the original interacting integrals were evaluated.

## 2. Quantiles and the sublevel measure inequality

The closed below-threshold set in equation (13) is compact. If it has
positive measure, its cumulative measure is continuous with Lipschitz
constant one. Equal-measure quantiles therefore exist. They can be
chosen in the closed set, including when a target measure is attained
on a complementary gap: an endpoint of that gap is available. The
minimum and maximum correctly supply the first and last quantiles.

For each pair of quantiles, cumulative measure difference is at most
their spatial separation. This proves equation (14), including the
factor involving the difference of their indices. Multiplying those
separation bounds on both sides of a given node gives exactly the
factorial denominator in (15). Summing reciprocal factorials yields
equation (16).

Interpolation then bounds the actual highest coefficient above by the
threshold multiplied by that reciprocal sum. The threshold factors
cancel exactly as displayed in (17). Its comparison with the strictly
positive imported highest coefficient forces the claimed measure
bound. This reasoning is valid for disconnected sets and does not
require a single interval of small values.

The passage to the normalized bad set is also in the correct direction:
a normalized value below the stated threshold, multiplied by the
physical \(Z_N^2\), is below the unnormalized threshold because
\(Z_N^2\) has the imported upper bound. No lower partition bound is
silently substituted in this step.

## 3. Components, tangencies and the larger absolute margin

For a possibly complex polynomial on the real axis,
\(|\widehat\delta|^2\) is a real polynomial whose degree is twice
that of \(\widehat\delta\) and whose leading coefficient is
strictly positive. Subtracting the positive threshold squared preserves
this degree and the sign on both exterior half-lines.

Every bounded component of its nonnegative set consumes at least two
roots counted with multiplicity. This includes a singleton: its root
has even multiplicity, so the count remains valid at tangencies. If
the two exterior components are distinct, their finite boundaries
consume two more roots. If they coincide, the nonnegative set is the
whole line. The resulting bound of \(12N^4-2N/3\) components is
correct. Intersection with a closed interval cannot increase the
component count because every component is itself an interval or a
singleton.

The corrected text uses the necessary containment: the closed
superlevel set contains the complement of the closed sublevel set.
This proves the measure lower bound without falsely identifying the
two sets. At least one component has the asserted width. On that
component the unnormalized bound, divided by the physical partition
upper bound, gives the normalized bound everywhere, including the
endpoints.

The improvement relative to the accepted anchor is exactly

\[
(12N^4-2N/3-1)!
\left(\frac{12N^4-2N/3}{12N^4-2N/3-1}\right)^{12N^4-2N/3-1}.
\]

It applies at the same guaranteed width. The text correctly allows
the old and new selected intervals to be different, and does not
transfer the old interval's relative bound without a new argument.

## 4. Simultaneous absolute and relative estimates

The closed superlevel set at excluded fraction one half has measure
at least half the prescribed interval. Removing open intervals of
radius

\[
\frac{m_+-m_-}{8(12N^4-2N/3-1)}
\]

around the real parts of all roots removes total measure at most one
quarter of the prescribed interval. Root multiplicities and overlapping
intervals only weaken this upper bound. At every remaining point the
complex distance to each root is at least the displayed radius.

The factorization identity for the logarithmic derivative consequently
gives

\[
\left|\frac{\partial_m\widehat\delta}{\widehat\delta}\right|
\le\frac{8(12N^4-2N/3-1)^2}{m_+-m_-}.
\]

Subtracting twice the original logarithmic partition derivative gives
equation (22), including its \(12N^4/(1-1/2592)\) term. This is valid
for the logarithmic derivative of the absolute value as well, by taking
the real part before applying the absolute bound.

Removing each open interval increases the component count by at most
one. The final count is therefore at most
\(24N^4-4N/3-1\). Combined with retained measure at least one quarter,
this gives exactly the width in equation (23). All retained sets are
closed. Positive-length components lie away from determinant zeros,
so the original real Ward quotients are analytic there. The absolute
and relative statements apply to the same interval.

## 5. Corrections requested and checked

Two exposition corrections were completed before this final review:

1. The initial wording called the closed superlevel set the complement
   of a closed sublevel set. The author replaced that assertion by the
   correct closed-set containment. No constant or conclusion changed.
2. The original mass-cap symbol was initially reused for the freely
   chosen excluded fraction. The author replaced that use by its full
   descriptive name, preserving the signed-cap notation.

I inspected the corrected passages and reran the verifier on the
corrected proof snapshot. No unresolved mathematical correction remains
within the stated scope.

## 6. Replay, novelty and remaining obligation

Executed without changing author files:

```sh
python3 -I -B conditioning/verify_constructive_original_mass_calibration.py
```

Observed exit code zero; **20 declared checks passed**; certificate
writing was disabled. The standard-library exact arithmetic fixtures
cover complete finite differences, weighted normalization equality,
disconnected quantile products, rational Sturm counts, isolated
superlevel points, complex roots, constants and the stated non-tuning
counterexample. All four source copies and the author's certificate
hashes match the reviewed bytes. I checked the local provenance records;
I did not independently re-fetch the remote source files during this
review.

The verifier appropriately does not certify an arbitrary-period theorem
by finite examples. Those statements depend on the analytic arguments
reviewed above and on the already accepted full-transfer input.

The new repository results are the predetermined grid certificate,
the prescribed-measure guarantee, the factorial margin improvement,
and a simultaneous absolute and relative interval. They are stronger
finite calibration statements. They do not establish that a critical
mass lies in one of these intervals, that the margin suffices for the
complete Ward residual, or that the required interacting running
trajectory exists. The algebraic non-tuning fixture is correctly
identified as a test of logical implication, not as a Wilson theory.

The already credited calibration obligation B08.2.2.1 therefore stays
complete without additional credit; B08.2.2.2 and original B08 remain
open. The accepted Wilson assessment remains unchanged by this packet.
