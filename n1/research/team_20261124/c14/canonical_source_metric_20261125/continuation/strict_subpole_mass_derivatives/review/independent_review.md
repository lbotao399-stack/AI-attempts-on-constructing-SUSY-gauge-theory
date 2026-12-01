# Independent review: complete signed mass derivatives

24 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, delegated agent
`/root/milestone_route_audit`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, delegated agent
`/root/quartic_reference_review`.
Task `C14-wilson`, Issue 14, PR80 bounded physical mass-interface continuation.
Issue 104 is the separately owned relative-conditioning receiving interface.

**Decision: accepted at the stated bounded scope.** The result extends the
complete strict-subpole signed source estimate to a complex mass disk and
controls all fixed-order mass derivatives, including the original coincident
and normalization contacts. It does not prove a critical mass trajectory or
complete B08, C14 or C15. No criterion, route status or score was changed.

## 1. Exact reviewed object and independent inputs

The reviewed author proof is
[complex_mass_derivatives.md](../complex_mass_derivatives.md), Git blob
`07d7ec797306bae307854795da42a09ec565ec41`, SHA-256
`6f7d853861abfe9ec69bfd1f850a108bdf4b08ffb0aede4e8abf3144470bd71a`.
The final header corrects the project date and task ownership. Reverting only
that header exactly reproduces the originally reviewed blob
`81afc39ee4b8a5eb2e79961f0b8feb3bd123af16`; every mathematical byte is unchanged.
The author source manifest reviewed
is Git blob `db7227e0e09cc5cd58b1af82c2e45a0d97bc25b1`.

I independently read the three mathematical input proofs and the complete
residual interface, rather than relying on their summaries or prior reviews:

| Input | Immutable commit | Git blob |
|---|---|---|
| PR53 original signed subpole theorem | `548321c0d44bf166c895ad11d69bf25978425a54` | `f2f17d338387bba7ef075c905fcffe116fae9151` |
| PR53 complete separated sources | `548321c0d44bf166c895ad11d69bf25978425a54` | `d062cb9aca38896c799c9aab7014fcb0ee2d4127` |
| PR93 complete local mass polynomial | `0990c20ef270141628cdc9ca697c9189cbf3075d` | `e6b20fe67c6b3eb77cd533cd5a42bbae62d88544` |
| PR101 complete Ward residual | `69a7af9016b7a02a9df451631da2b36521117231` | `8fe9fc004ccb3df0d2483dd6ba31a15496e06bea` |
| PR75 original mass condition | `437bce05fdfb2d49052d14d78b1ffa0555028145` | `9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba` |

The source paths and immutable URLs are in
[the author's source manifest](../source_manifest.json). My copies of the
three principal inputs are under `review/inputs/`; their Git blobs agree with
the independently obtained source pins. I also checked all nine author input
mirrors against the declared Git blobs and SHA-256 hashes. This is an integrity
check, separate from mathematical acceptance. The comparison-only PR80 source
proof is not an additional hypothesis of the new complex-circle argument.

## 2. Domain and the original normalization

The proof correctly retains the original spatially periodic, temporally
antiperiodic physical theory. The PR53 real comass theorem covers all sixteen
spin seams, but the PR93 normalization input used here is the physical thermal
trace. The author does not extend that input to the other seams.

The mass-independent good event and its complementary event are held fixed.
The common reduced constant satisfies `0 < c <= 1`. All conclusions inherit
the strict margin `0 < b < b_pole`, eligible mesobox tilings, and the threshold
from PR53. The additional displayed eventual conditions imply

\[
\frac12\le1+m\le1,\qquad
\frac{\beta}{c}\frac{1+m}{48V}\le\frac14.
\]

The original all-site mass polynomial has all `6V` pairs. Its coefficient
majorant gives, on the entire closed mass disk,

\[
\left|\frac{Z_{m+z}}{Z_m}-1\right|
\le \left(1+\frac1{48V}\right)^{6V}-1
\le e^{1/8}-1<\frac17.
\]

The last strict inequality follows term by term from the exponential and
geometric series. Therefore `|Z_(m+z)| >= 6 Z_m / 7` and the factor `7/6`
are valid. The nonvanishing object is the actual integrated signed partition.
No assertion of fieldwise invertibility on the exceptional event is made.
The strict inequality and finite-polynomial continuity also give the open
neighborhood needed for Cauchy's formula at the maximal closed circle.

## 3. Good-event estimate and all bad-field contacts

The eight original Wilson hops each have operator norm at most one.
With the displayed logarithmic weight, their total perturbation is exactly
bounded by `c/(4 beta)`. The complex scalar shift contributes at most another
`c/(4 beta)`. Multiplying the sum by `beta/c` gives at most `1/2`, so the
single full Neumann argument in equation (8) yields `2 beta/c`.
The periodic distance function gives the stated cross-support exponential.
Each matching of two odd clusters contains a cross pair; the complete
matching count is `(2k)!/(2^k k!)`. This leaves every spinor, color and
position degree in place.

On the good event only, the Pfaffian determinant identity has full matrix
dimension `12V`. Thus

\[
\left|\frac{P_{m+z}}{P_m}\right|
\le(1+\rho\beta/c)^{6V}
\le\exp(6V\rho\beta/c).
\]

The signed source input bounds the positive good-event Pfaffian integral by
`(1 + C exp(-c beta^2)) Z_m <= 2 Z_m`. This accounts for the otherwise
necessary normalization loss in equation (10). A positivity assertion for a
complex Pfaffian is neither needed nor used.

For the exceptional event, I checked the mass-exponential expansion before
Berezin integration. A unitary congruence of the full charge form is a norm
calculation on the entire space. The sum of decomposable forms in its degree
`2 ell` coefficient is at most `binom(6V,ell)`. Each is bounded by the original
complementary comass after adding all `2 ell` mass rows. Consequently

\[
\left|\int D\lambda\,e^{-S_f(m+z)}
 O\prod_{j=1}^{2k}{}^{\rm ordered}(F_j\lambda)\right|
\le\sum_{\ell=0}^{6V-k}\binom{6V}{\ell}|z|^\ell
 F_{k+\ell}(m,U).
\]

This is the full source numerator in the author's equation (11), without a
quotient by a background Pfaffian. The larger pair count `6V` is legitimate for arbitrary
rows; an unjustified reduction to `6V-k` in the binomial coefficient has not
been made. The source theorem's single maximum over all complementary
degrees controls the whole sum and gives equation (12). It includes exact
background kernels, saturated coefficients and coincident contacts.

An arbitrary bounded joint spacetime gauge spectator multiplies these
fieldwise estimates by at most one. The expanded spectator scope follows
from the original comass theorem; it is not inferred from a restricted
slice-source transfer statement.

## 4. Every derivative and the refining estimate

The complete source numerator is a mass polynomial; dividing it by the
zero-free original partition is analytic. Cauchy's formula supplies exactly
`r! rho^(-r)`. Equations (13)--(14) therefore have the required `7/6`
normalization factor. Keeping the denominator fixed at the real center
removes only that factor for the unnormalized marked integral.

The radius choice and its admissibility check are exact:

\[
\rho=\frac{rc}{6V\beta}\le\frac{1+m}{48V}
\quad\Longleftrightarrow\quad
\beta(1+m)\ge8rc,
\qquad
\rho^{-r}e^{6V\rho\beta/c}
=\left(\frac{6eV\beta}{rc}\right)^r.
\]

Differentiating the logarithm of the radius multiplier gives
`-r/rho + 6V beta/c`, so this is the claimed minimum whenever admissible.
The sufficient uniform condition `beta >= 16rc` follows from `1+m >= 1/2`.
I also checked all constants in equation (20): `24`, `132`, and `16` follow
respectively from `6 beta`, `33 beta`, and `beta^2` after substituting the
prescribed `beta = 4 log(N)/K`.

The unnormalized contact identity has the sign `(-1)^r` and no extra
factorial: differentiating the mass exponential inserts its full `r`-th
power. Its degree is at most `6V-k`, whereas normalized derivatives have no
such degree cutoff. The first normalized derivative correctly includes the
vacuum product. All higher normalization contacts are differentiated from
the same finite polynomial quotient.

The faster-than-every-inverse-power conclusion is for each fixed source
degree and derivative order, and polynomially bounded complete coefficient
budgets. It is not a bound uniform in an order growing with `V`. The full
unoptimized disk has a volume-dependent radius; the theorem does not claim a
fixed mass radius as the cutoff is refined.

## 5. Ward interface, limitations, and attribution

PR75's condition and original channel definitions remain attributed to
Claude Code, `claude-fable-5-2`. The residual identity is the PR101 result.
The new contribution reviewed here is the complete complex-circle extension
and its mass derivatives, authored by `/root/quartic_reference_review`.
During review I independently checked the seam restriction, complete pair
count, admissible radius and optimization; I did not edit the author's proof.

Freezing `A` and `widehat(mu)` at the differentiation center is the correct
application to the PR101 residual. Its two center amplitudes vanish, so the
vacuum normalization derivative cancels exactly for the first derivative.
The author retains the actual budgets of those fitted coefficients rather
than assuming a uniform estimate for them. The linear and cubic pieces of
the complete defect require respectively two and four original source rows;
both are covered, with their prescribed coupling factors.

The theorem proves absolute upper bounds in the strict subpole interval.
It gives no lower bound for the physical Ward determinant, no relative bound
for the complete marked residual divided by that determinant, no endpoint
bracket for the Ward mass, and no propagation at the critical endpoint.
The inherited constants are not uniform as `b` approaches `b_pole`. Thus no
new B08 point follows, even though every fixed-order contact derivative is
now controlled in the stated source-null interval.

No finite matrix calculation is represented as proof of this analytic
theorem. This review checked the displayed inequalities directly; the
accompanying integrity record records source and proof bytes only.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/milestone_route_audit`.
