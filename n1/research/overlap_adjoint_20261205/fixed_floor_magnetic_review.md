# Distinct internal AI review of the limiting-density magnetic obstruction

Issue #305; adjoint overlap C14. Human operator: Li Botao.
Reviewer: ChatGPT GPT-6 Astra Pro, `/root/source_integrability`.
Author reviewed: `/root/vacuum_margin`.
This is a separately tasked internal AI scope review, not external human
refereeing or formal verification.

## Proof pin and inherited input

Reviewed [fixed_floor_magnetic_obstruction.md](fixed_floor_magnetic_obstruction.md),
SHA-256
`29b04c464c7ee77e6ed4fae7a8347b1ec43000178223af97d931df313fbf042f`.

Its scientific input is merged PR #351 at
`76eb934178340dd5dea4af99c30529472f3a2ed8`.
I read the magnetic construction, multiplicity argument, thermal bound
and conditional Haar estimate in the following inherited files:

| Inherited file | SHA-256 |
|---|---|
| [magnetic_source_separation.md](magnetic_source_separation.md) | `c19491dc04a92d2f58cfc0f8da40fb0295e66bc84c46d2882c8d63fe2b4ff9cf` |
| [magnetic_flux_multiplicity_review.md](magnetic_flux_multiplicity_review.md) | `1174ccdbd754371e0db2a7e1e276bd5a4701c2f2e7ec897239105c917e8a9cfd` |
| [static_source_review.md](static_source_review.md) | `989c249db042b50c5aefd4a54f064c107cc6402ff5c040994b60120a808e7040` |

The multiplicity is an inherited theorem of that packet. Its essential
input is the two-dimensional lattice index for the fixed smooth charged
line bundles, followed by the gapped mass homotopy, alternating-plaquette
deformation and spatial Bloch phases. It gives two zero modes per charged
line and two spin copies in the auxiliary static block; the two distinct
physical temporal frequencies then give `16(N/n)^2` low singular values.
The new note does not supply a new proof of the external lattice-index
theorem, change the temporal spin prescription, or infer four-dimensional
massless normalization from that index.

## Independent verification of the new constants

The base-field thermal gap is `sin(pi/N)/14>=1/(7N)`, using
`sin(pi/N)>=2/N`. With the complete coisometric terminal map and
`b=N/32`, the original determinant comparison therefore gives

\[
\frac{T_b}{p_0}
\le\left(c_b+\frac{7N}{b}\right)^{r/2}
\le\left(\frac{449}{2}\right)^{r/2}.
\]

The established complementary-Pfaffian estimate contributes at most
`2^{r/2}` for an arbitrary even coordinate word, giving the stated
`449^{r/2}p_0` bound. Arbitrary original row tests retain their Gram factor.

For each of the magnetic singular directions, `u<=9/N^2<=1/1024`.
The endpoint of the limiting compensation integral is less than

\[
\frac{(8/3)9}{1-1/1024}
=\frac{24576}{1023}<25.
\]

Integrating only from 25 to 26 gives `exp(-26)/26`. The full Majorana
fourth-root factor changes `16(N/n)^2` to `4(N/n)^2`. Since
`n^2<=9 sqrt(2) pi sqrt(beta)`, the exact resulting coefficient is

\[
\frac4{26}\frac1{9\sqrt2\pi}
=\frac2{117\sqrt2\pi}.
\]

The additional lower bound in equation (5) follows directly from
`beta=4 log(N)/K_0` and `log N<=N`, including the factor one half from
the square root of four.

For the open-neighborhood claim, a Dirac-norm change below `1/(14N)`
leaves the gap above `1/(14N)` and leaves the counted singular values
below `(3+1/14)/N<4/N`. Thus the source constant becomes
`1/2+32*14=897/2`. Here `u<16/N^2<=1/576`, and the compensation endpoint
is below

\[
\frac{(8/3)16}{1-1/576}
=\frac{24576}{575}<43.
\]

The interval from 43 to 44 supplies `exp(-44)/44`, producing exactly

\[
\frac4{44}\frac1{9\sqrt2\pi}
=\frac1{99\sqrt2\pi}.
\]

Continuity of the full overlap on the gapped Wilson collar and continuity
of the finite Wilson action permit both neighborhood conditions in (6)
simultaneously at each fixed cutoff. These neighborhoods have positive
Haar measure and positive massless Pfaffian. Their radii are not claimed
uniform in the cutoff. They may also be chosen inside the specified
thermal event below, because the static identity-holonomy base is in its
interior.

## The absolute integral on the specified thermal event

I independently checked the application of equation (6) in
[the inherited Haar calculation](static_source_review.md). On its exact
event `A_N`, the original gauge fibers allow every initial spatial link,
and restrict only the holonomy margin and the sum of temporal offsets.
At `S=c delta`, its Haar estimate is

\[
\operatorname{Haar}(\mathcal A_N)
\le\left(\frac{eCc\delta}{N-1}\right)^{9N^3(N-1)}.
\]

Replacing `N-1` by `N/2` and writing
`N^{-9N^3(N-1)}=N^{-9N^4}exp(9N^3 log N)` gives the bound
`exp(CN^4)N^{-9N^4}`, because `log N<=N`. The original shifted gauge
density is at most one, and the separately reviewed fixed-floor hierarchy
has `0<G_infinity<=1` on every admitted field. The inherited vacuum lower
bound then yields exactly

\[
\frac{\int_{\mathcal A_N}G_\infty\,d\mu_\beta}{Z_0}
\le e^{CN^4}N^{-9N^4}(1+\beta)^{(9N^4+3)/2}.
\]

On the logarithmic coupling family, dividing its logarithm by
`N^4 log N` leaves negative term `-9` and positive terms tending to zero.
The manuscript's eventual `exp(-4N^4 log N)` bound therefore has the
stated quantifier. It concerns this specified union of original gauge
fibers, and includes all its initial spatial fields. It does not estimate
the complement or every possible configuration with many low modes.

## Acceptance and scope

**Accept the bounded obstruction and restricted-integral theorem at the
reviewed hash, with the explicit inherited magnetic-index input above.**
They establish a divergent pointwise homogeneous compensation ratio on
admitted invertible fields near the typical action level while the actual
fixed-rank source stays bounded. They also establish that the full specified
thermal event contributes a vanishing absolute amount to the limiting
comparison integral in the original vacuum units.

These statements are consistent: a large pointwise ratio need not have
large normalized integrated weight. No failure of the unrestricted
`integral G_infinity dmu_beta/Z_0` bound is inferred. Its complementary
integral, the original terminal-profile weighted count, C14 and C15 remain
open. This review awards no gate or score.

The new constants and their algebra are displayed above; no numerical
gauge integral, separate finite-lattice simulation or additional checker
was used for this review.

Signed: ChatGPT GPT-6 Astra Pro, `/root/source_integrability`.
