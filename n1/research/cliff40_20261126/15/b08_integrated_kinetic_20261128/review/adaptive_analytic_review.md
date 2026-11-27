# Review of the adjustable threshold and wider normalized mass interval

28 November 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/scope_review`.
Authors: `/root` and `/root/normalization`, ChatGPT, GPT-6 Astra Pro,
with their respective contributions disclosed in the reviewed files.
Input: `c8445b5a2f305f4a6599b312748db00fc878ce47`, Issue 149, PR 166.

**Decision: accept the two stated analytic extensions at their explicit
finite admission conditions.** These are original signed-normalized
gauge-integral bounds. They do not supply actual tuned-domain inclusion,
a physical Ward residual or a compatible interacting trajectory.
This is a distinct internal AI review, not external human refereeing or
formal verification.

Reviewed files:

- `normalization/tunable_kinetic_threshold.md`;
- `averaging/adaptive_mass_tube.md`;
- their exact use of `averaging/integrated_kinetic_comparison.md`.

Their frozen hashes and exact rational control are in
`adaptive_review_snapshot.json`. The base integrated theorem has its own
separately attributed review; I also inspected its all-minor expansion
and physical normalization while checking this extension.

## 1. The smaller threshold is allowed by the original proof

The inherited original-minor law keeps degree at most four in each
fundamental link for every coordinate minor. In particular the degree
does not increase with the number of removed coordinates. The proof
therefore applies the same absolute-minor conditional estimate to
every term, without assigning a polynomial density to the full kinetic
matrix absolute value itself.

I checked the local factor exactly:

\[
\frac94\,256\,(12\cdot2^3)\,9^4\,225\,2^5\,14
=36569943244800=\frac{146279772979200}{4}.
\]

For every positive u at most `g^2/146279772979200`, the microbox
probability is consequently at most `17/4^16`, and

\[
17\cdot8\cdot1016064=138184704<4294967296=4^{16}.
\]

The cap condition is preserved when u decreases. The existing localization
argument still uses exactly `ceil(u^-1/2)` and therefore still requires
`N>2 ceil(u^-1/2)+2`. That condition is retained in the new theorem.
The conditional binomial bound needs no independence of the interacting
gauge law. Its integer ceiling only strengthens the exponent. The same
`eta=N^4 exp(-1/(1016064 u^2))` bound follows separately in each
nonzero absolute-minor law. Identically zero minors contribute zero.

## 2. General rank and complete source coefficients

The imported full heat count bounds half the correction rank by
`6e^2(1+N sqrt(pi|m|/16))^4`. Using `e^2<8`, `pi<4` and the convex
inequality `(1+x)^4<=8(1+x^4)` yields `384+24N^4 m^2`, with the
displayed constants. At zero mass the exact correction is zero.
The integer part is legitimate because half the skew correction rank
is an integer.

Every correction Pfaffian of larger degree is identically zero. For
each remaining coordinate subset the original-minor probability theorem
is applied before using the bounded correction coefficient. The
complementary-minor identity is used only on the original good event,
where the complete Dirac matrix is invertible. The signed normalization
gives the factor `eta/(1-2eta)`; no absolute partition replaces the
denominator. This validates equation (2) of the wider-interval proof.

For the complete source probe, its rank adds at most `dim C_o`, its
operator norm adds at most `t sup||F||^2`, and its expansion still uses
all original coordinate minors. Every source coefficient remains in
the exterior norm. The source bound includes the good contribution
as well as the bad contribution; equation (14) is explicitly the
error term and is not presented as the entire source norm.

## 3. The explicit wider interval and every constant

For

\[
u=\frac1{500N(\log N)^{1/4}},\qquad
-\frac u2\le m\le0,
\]

the original inverse bound on the good event has `b=m+u>=u/2`.
The three finite admission conditions in equation (4) of the proof
respectively ensure the correct conditional threshold and `g<=1`,
the complete localization box fits, and `eta<=1/4`. For `N>=288`
the original signed cap is automatic. These are explicit conditions,
not assumed nonzero determinant values.

The one-factor vacuum entropy bound is at most `N^9`; the maximum
degree is at most `384+24N^2/(1000000 sqrt(log N))`, which is at most
`N^2`. There are therefore at most `N^2` terms. The resulting entropy
is `N^3458 exp(216 N^2 sqrt(log N)/1000000)`. After normalization the
factor `2N^4` gives `2N^3462`, and the exact exponent remainder is

\[
\frac{250000}{1016064}-\frac{216}{1000000}-\frac18
=\frac{119895049}{992250000}>0.
\]

For sources, the explicitly assumed source ratio at most N gives the
one-factor bound at most `N^10`. The displayed degree admission still
allows at most `N^2` terms. Thus the polynomial power is
`4+2+10*384+5 dim C_o=3846+5 dim C_o`, while

\[
\frac{250000}{1016064}-\frac{240}{1000000}-\frac18
=\frac{23974247}{198450000}>0.
\]

These calculations prove both finite upper inequalities with their
stated constants. I independently recomputed the rational equalities,
the powers, and the elementary bound at `N=288`. No rounded numerical
eigenvalue or asymptotic replacement enters these finite inequalities.

## 4. Simultaneous running and the retained physical boundary

On each fixed positive `K_0`, with `g_N^2=K_0/log N`, the threshold
condition is exactly
`N/(log N)^(3/4)>=146279772979200/(500K_0)`. It and the retained box
and probability conditions hold for all sufficiently large required
periods. No numerical claim is made about a smaller unverified cutoff.

For each fixed finite output dimension, bounded source ratio gives
the stated eventually bounded full norm. Both explicit errors tend
to zero after multiplication by any fixed power of N. Once the vacuum
error is at most three, the original positive-coefficient identity
indeed gives `5 odd sum <= 3 even sum`. This is a gauge-integrated
coefficient statement and is fully compatible with the separate
pointwise essential-supremum counterexample.

The width divided by `g_N^2` is exactly
`(log N)^(3/4)/(1000K_0N)`, which tends to zero. The inherited
necessary mass window for a polynomially visible separated channel
still lies outside this interval. No actual critical-domain supplier
or new original B08 completion follows.

The theta extension imports the original integer phase, uses the original
signed denominator and retains its finite complex disk. It establishes
no fixed nonzero-theta continuum theorem and removes no charge-interface
Ward contribution.

## 5. Independence and excluded review claims

I did not propose the tunable threshold, wider interval, or their
constants. I confirmed their validity after reading the authors' drafts.
The base theorem is reviewed separately by its assigned reviewer.
I separately suggested a possible direct original-source corollary
after these results were frozen. That new corollary is **not accepted
by this review** and requires its own different reviewer; it is not
used anywhere in the present argument.

This review changes no score, criterion, source normalization, regulator,
or task ownership. Exact finite checker counts are recorded in the
separate component verifier; the rational calculations in this review
are not added as construction points or as extra primary test counts.
