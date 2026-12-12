# All finite Wilson curvature products on the simultaneous ultraviolet scale

12 December 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT GPT-6 Astra Pro, `/root/majorana_progress`.
Task: `november-majorana-source-pressure-20261201`, Issue #270;
Wilson current interface: Issue #16. Route: `wilson_majorana`.
Input main: `64c71169bc8e64d511c79e6a0814c296cbf57b78`.

The existing [simultaneous estimate](../joint65_20261211/seventy_1212/wilson/rates.md)
allows only two unmodified clovers in a word on its running sequence.
The existing [chessboard calculation](../wilson_temporal_clover_sources/chessboard_review.md)
already proves arbitrary curvature moments on a different, explicitly
specified comparison window. The new step here is an all-field
spin-seam comparison for the **current rare-tile reference**, followed by
the application of those moments to the simultaneous estimate. Every
clover in the resulting reading is the original clover. No source row,
collision coefficient, or physical Pfaffian sign is changed.

The result is on a logarithmic ultraviolet observation scale. It does
not locate the interacting Ward mass, construct the physical-scale
continuum hierarchy, or complete C14, C18, E07, E11, or E13.

## 1. Domain, exact inputs, and new conclusion

Keep the full negative-exponent Wilson action, charge matrix, Majorana
orientation and temporal antiperiodic/spatial periodic prescription of
[the current signed comparison](../joint65_20261211/seventy_1212/wilson/README.md),
Sections 1--7. Restrict its coupling domain to

\[
b\log N\le\beta\le B\log N,\qquad
q=c/\beta,\qquad -q\le m\le1/2592,\qquad m\longrightarrow0,
\qquad L=2\lceil\beta^{1/3}\rceil .                         \tag{1}
\]

Here `b,B` are fixed positive constants and `c` is exactly the sufficiently
small constant from that signed comparison. The periods are even.
All statements are for sufficiently large `N`; in particular
`q<=1/2592`, `beta>=4`, and `2L<N/2`. The inherited full matrices obey

\[
\operatorname{Re}D_*\ge qI,\qquad
\operatorname{Re}D_*\ge W/4+qI/2,\qquad
|P_m|\le P_*,\qquad
\mathbb E_*1_{\{\mathrm{some\ bad\ tile}\}}\le N^4e^{-L^4},
\qquad
1-2N^4e^{-L^4}\le Z_m/Z_*\le1.                            \tag{2}
\]

The expectation in (2) includes all original gauge links. For `m<q`
its mass profile is `q` on the bad tiles and the original `m` elsewhere.
For `m>=q` the reference is the original constant-mass matrix and the
bad event is empty, exactly as in the input theorem. The
full unintegrated source cofactors, including singular target matrices,
are controlled by [the complete source-moment theorem](wilson_signed_source_moments_dec12.md),
equations (12)--(16). For local unit rows its good-event bound is `C_B^k`
at degree `2k`; the exceptional bound is
`(1+sqrt(2))^k (C_B/q)^(k/2)`.

The November input remains
[WilsonFrame.lap_factor and lap_nonneg](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L20-L56):
the unitary shifts include the spin seam and their Hermitian Wilson part
is one half the sum of `(1-T)^dagger(1-T)`. Only this factorization is
used. No overlap inverse or continuum result is imported.

Use the existing `T=min(beta,1/|m|)`, with the second entry infinite
at zero. Let `R` tend to infinity and satisfy
`R<=T^(1/256)/A`, with the same fixed path allowance `A` as in the
simultaneous estimate. For every fixed number `s` of full clovers
`F/g` and every fixed number `n` of gluinos, take any of its singlet
words with bounded tensor coefficients and the stated common-frame
paths. The difference between its **unmodified original normalized
reading** and the complete free Wilson Wick reading is bounded, for
every fixed `P>0`, by

\[
C_{A,s,n,b,B,P}\left[R^{s+2}T^{-1/128}+R^{-P}\right].        \tag{3}
\]

The bound is uniform in the sites, including coincidences at lattice
spacing. It also allows the fixed number of additional path matrices
and differentiated path coefficients in the existing estimate, with
the explicitly stated occurrence-count price. All full spinor indices
remain in the source matrices and the prescribed contractions.

Consequently the existing simultaneous choice

\[
R=\left\lfloor\exp\sqrt{\log T}\right\rfloor                \tag{4}
\]

works for every fixed `s,n` and every fixed polynomial dilation loss.
The proof below supplies the missing integrability rather than choosing
a degree-dependent modification of the field.

## 2. A full determinant comparison for the tile mass profile

Use the same geometric tiles for all sixteen real spin seams. A tile's
internal scalar form has no winding cycle, so its spectrum is unchanged
by a spin-seam sign. Thus its bad/good decision and site-mass profile
are exactly the same for every seam.

For the determinant estimate only, place scalar unit phases
`exp(i theta)` and `exp(i epsilon)` on two parallel cuts in one
coordinate, separated by `N/2` sites. Call the resulting full matrix
`D_*(theta,epsilon)`. These phases are auxiliary algebraic parameters.
They do not replace the physical real seams. They are removable by a
site-unitary change inside each tile, so the proof of (2) still gives
`Re D_*(theta,epsilon)>=qI` for every real pair of phases.

The ordinary finite-range weighted-inverse argument is uniform in
these phases. With exponent `q/32`, the change of the eight hopping
terms has norm at most

\[
8(e^{q/32}-1)\le\frac{8q}{32-q}\le\frac q2
\qquad(0<q\le1).                                         \tag{5}
\]

The inverse from columns supported on one cut to rows on the other
therefore has norm at most

\[
\frac2q\exp\!\left[-\frac q{32}\left(\frac N2-1\right)\right].
                                                               \tag{6}
\]

This is an estimate for the full inverse. The two-slice row and column
restrictions in (6) are only where its finite-range derivatives are
supported; all entries of `D_*` remain in the inverse.

Each first phase derivative has norm at most one and is supported on
two slices, of total dimension `24N^3`. The mixed derivative of the
matrix is zero because the cuts are disjoint. Moving a phase from one
cut to the other is a site-unitary similarity, whence the determinant
depends only on `theta+epsilon`. Differentiating its analytic logarithm
gives

\[
\begin{aligned}
\partial_\theta\partial_\epsilon\log\det D_*(\theta,\epsilon)
&=-\operatorname{Tr}\left[
D_*^{-1}(\partial_\theta D_*)D_*^{-1}(\partial_\epsilon D_*)
\right],\\
\left|\frac{d^2}{d\theta^2}\log\det D_*(\theta,0)\right|
&\le\frac{96N^3}{q^2}
\exp\!\left[-\frac q{16}\left(\frac N2-1\right)\right].       \tag{7}
\end{aligned}
\]

Indeed cyclically take the trace on the second cut's `24N^3` rows,
use (6) twice, and the derivative norms once each. The logarithm is
well-defined along the whole path because the full spectrum remains
in the right half-plane.

When all other seams are real, the full charge identity is
`D_*(theta,0)^T C=C D_*(-theta,0)`. Its determinant logarithm is even,
so the first derivative at zero vanishes. Integrating (7) twice from
zero to `pi` and dividing by two for the positive endpoint Pfaffians
proves, for one changed seam,

\[
\left|\log\frac{P_{*,\mathrm{changed}}}{P_{*,\mathrm{original}}}\right|
\le\frac{24\pi^2N^3}{q^2}
\exp\!\left[-\frac q{16}\left(\frac N2-1\right)\right].       \tag{8}
\]

All endpoints have the positive orientation fixed by increasing their
complete site masses. No Pfaffian is defined at a non-real seam in this
argument: only the full determinant is used between the endpoints.

Changing the three spatial seams from periodic to antiperiodic gives
the old spin-comparison notation `E_N` the explicit admissible value

\[
E_N=\frac{72\pi^2N^3}{q^2}
\exp\!\left[-\frac q{16}\left(\frac N2-1\right)\right].       \tag{9}
\]

The ratio of the two positive comparison densities is between
`exp(-E_N)` and `exp(E_N)` at every gauge field. Their normalized
probabilities of any common measurable gauge event consequently differ
by at most the multiplicative factor `exp(2E_N)`. On (1), `N^d E_N`
tends to zero for every fixed real `d`: substitute `q=c/beta`,
`beta<=B log N`, and compare the resulting `-cN/(32B log N)`
with any fixed multiple of `log N`. This uses the logarithmic upper
bound in (1); it is not asserted on the whole old `beta<=BN^2` range.

## 3. Uniform exponential moments of every original clover

Keep `u_p=1-tr(U_p)/2` and the constant from the existing chessboard
proof,

\[
D=\log\left[9^6e^{18}(1-1/2592)^{-6}\right].                 \tag{10}
\]

That proof, before integrating out the Majorana variables, gives on
the all-antiperiodic normalized signed law, for every period `N>=3`,

\[
\left|\left\langle1_{\{u_p\ge t\}}\right\rangle_4\right|
\le\exp\!\left[6^4\left(D+\frac32\log2\right)-\frac\beta2t\right],
\qquad 0\le t\le2.                                      \tag{11}
\]

Its transfer positivity follows from the complete one-Majorana
thermal operator, valid with all real spatial spin signs. Its
disseminated numerator uses the full Pfaffian norm and the pure
Wilson pressure comparison. In particular (11) requires no positive
spacetime Pfaffian and no small denominator hypothesis. These are the
precise inherited ingredients, already proved in the cited source.

Apply (2) also with all four antiperiodic seams. Since `P_*-P_m`
is nonnegative and vanishes off the bad event, every gauge event obeys

\[
\mathbb E_{*,4}1_{\{u_p\ge t\}}
\le\left|\left\langle1_{\{u_p\ge t\}}\right\rangle_4\right|
       +2N^4e^{-L^4}.                                    \tag{12}
\]

Equations (9), (11), and (12) therefore give, under the **original
physical seam's** positive comparison,

\[
\mathbb E_*1_{\{u_p\ge t\}}
\le e^{2E_N}\left\{
 e^{6^4(D+\frac32\log2)-\beta t/2}+2N^4e^{-L^4}\right\}.     \tag{13}
\]

For any fixed `0<theta<1/2`, integrate this exact tail against
`theta beta exp(theta beta t)` on `[0,2]`. The result is

\[
\begin{aligned}
\mathbb E_*e^{\theta\beta u_p}
\le{}&1+
 e^{2E_N+6^4(D+\frac32\log2)}\frac{\theta}{1/2-\theta}\\
&+2e^{2E_N}N^4e^{-L^4}(e^{2\theta\beta}-1).                 \tag{14}
\end{aligned}
\]

The last term tends to zero, since `L^4>=16 beta^(4/3)` and
`4 log N<=4 beta/b`. Thus (14) is uniform in the cutoff, the site,
the plaquette orientation, and the original mass interval (1).

The full clover obeys the existing quaternion bound
`|F|^2<=2 sum_(four leaves) u_p`. As `g^2=4/beta`, convexity yields

\[
\mathbb E_*e^{|F/g|^2/8}
\le\frac14\sum_{p\,\mathrm{four\ leaves}}
                  \mathbb E_*e^{\beta u_p/4}.              \tag{15}
\]

Consequently, for all sufficiently large `N` such that `E_N<=1` and
`N^4 exp(-L^4+beta/2)<=1`, the following explicit constant works:

\[
\mathbb E_*e^{|F/g|^2/8}
\le1+e^{2+6^4(D+\frac32\log2)}+2e^2.                       \tag{16}
\]

There is no assumption that different clovers are independent or
separated. For a fixed list of `s>=1` full clovers, scalar Holder
applied to (16) gives the same right side for
`E_* exp(sum_i |F_i/g|^2/(8s))`. In particular, for every real `p>=1`,

\[
\mathbb E_*\prod_{i=1}^{s}|F_i/g|^p
\le\left[1+e^{2+6^4(D+\frac32\log2)}+2e^2\right]
                    (4ps/e)^{ps/2}.                       \tag{17}
\]

Here each factor uses
`x^(ps)<= (4ps/e)^(ps/2) exp(x^2/8)`, whose maximum is attained
at `x^2=4ps`. Coincidences are included. For `s=0` the empty product
is one. Combining (17) with the complete source bound (16) in the
source-moment note controls the original signed readings, with their
original denominator and every ordered source coefficient.

## 4. Removing the restriction in the simultaneous comparison

The following scalar decomposition is used only in the estimate; the
observable in (3) remains the full polynomial. Multiply its curvature
polynomial by a smooth function of `sum_i |F_i/g|^2/R^2` that is one
on `[0,1]`, zero on `[4,infinity)`, and has bounded derivative. The
bounded term has supremum and Lipschitz norms at most `C_s R^s`.
The complementary term is exponentially small in `R^2`, uniformly
under the complete comparison law, by (16)--(17). To see the exact
tail price, put `x^2=sum_i |F_i/g|^2`; then

\[
x^s1_{\{x>R\}}
\le (8s^2/e)^{s/2}e^{-R^2/(16s)}e^{x^2/(8s)}
\qquad(s\ge1).                                            \tag{18}
\]

This follows by maximizing `x^s exp(-x^2/(16s))`, at
`x^2=8s^2`. The free Gaussian clover law has the same needed
exponential integrability: each color variance is at most `1/2`
by the four-leaf average and the source's plaquette covariance.
Scalar Holder handles arbitrary positions and correlations.

For completeness, replacing the interacting inverse does not require
a cutoff on the curvature polynomial. The source's equations (7)
and (13), with `J=floor(T^(1/4))`, bound each entry difference in
`L^1(E_*)` by `C_{A,b,B} T^(-1/8)`, and bound it pointwise by a
constant. Its `L^2(E_*)` norm is therefore at most
`C_{A,b,B} T^(-1/16)`. Telescoping the fixed number of full Wick
pairings, and applying Cauchy--Schwarz with (17), gives the same
`T^(-1/16)` error with all `s` curvature factors present. Source
indices and their alternating signs have not been changed.

On the bad event use the complete cofactor bound from Section 1,
not a singular propagator. The deterministic clover bound contributes
at most a constant times `beta^(s/2)`, so its entire source contribution
is at most

\[
C_{s,n,b,B}\beta^{s/2+n/4}N^4e^{-L^4}.                     \tag{19}
\]

This is smaller than every fixed negative power of `T` on (1).
The original normalization adds only the factor
`(1-2N^4e^(-L^4))^(-1)` from (2).

For the bounded scalar term use (11) of the source with path lengths
at most `AR`: its error is `C R^(s+2) beta^(-1/128)`.
Equation (18) controls both complementary scalar terms by `C_P R^(-P)`.
The inverse error `T^(-1/16)` and (19) fit within
`C R^(s+2) T^(-1/128)`. This proves (3).

The additional path matrices are handled before this scalar
decomposition. Their difference from the identity in the common
frame has `L^2(E_*)` norm at most `C A R J/sqrt(beta)`, by the
source's link estimate and telescoping. Multiplication by any fixed
curvature polynomial costs its finite `L^2(E_*)` norm from (17).
For a derivative at one occurrence, keep its actual generator and
inverse-link sign. Summing all occurrences costs at most `C A R`.
This proves exactly the two coefficient extensions used by the
original Ward argument, now without a curvature-count restriction.

## 5. The resulting original Ward statement and its remaining limits

Use the original ordered elementary spectators, current, parameter
profile and combined breaking polynomial in
[the Ward proof, Sections 4--5](../joint65_20261211/seventy_1212/wilson/ward.md).
Allow any fixed number of elementary curvature spectators as well as
any fixed number of gluinos. Their macroscopic centers remain pairwise
distinct, or their smooth tests have separated supports. The current
variable can collide with an individual elementary spectator.

Every term created by a gluino variation now has the required full
curvature moment, even when it increases `s` by one. Clover variations
use the differentiated matrix extension of Section 4. The sum of
transport variations has its existing explicit factor `g` times a
fixed power of `R`; it tends to zero with (4) because
`g=2/sqrt(beta)` and `T<=beta`. The original spinor-index equation
therefore holds on this larger simultaneous class:

\[
\lim\sum_x R^{-4}\xi(x/R)^T C\,
       \left\langle R^{9/2}B(x)O_R/g\right\rangle=0.        \tag{20}
\]

The contact and continuum-kernel analysis is exactly the existing
one: near one external elementary center only one current contraction
is singular. Its scalar propagator derivatives are transferred onto
the smooth test by summation by parts. Arbitrarily many **other**
spectators remain smooth there because their centers are separated.
Thus (20) retains the actual current collision contacts and the entire
combined Wilson, product, Bianchi, force, mass, and split-cubic breaking
insertion. It is not a separate vanishing theorem for its individual
summands.

Multiple elementary factors at the same external physical center
require their own local composite renormalization. Arbitrarily
overlapping multi-current contacts and an interacting-scale uniform
source hierarchy are still missing. The comparison interval (1)
still excludes a nonvanishing polynomially rescaled separated odd
signal on its logarithmic path, as proved by the original signed
estimate. Hence this enlarged observation theorem cannot be counted
as construction of the interacting critical trajectory.

## 6. Reproduction and attribution

The proof of (3) and (20) is analytic. The accompanying checker tests
the new two-cut determinant derivative identity, its zero first
derivative, and the charge transposition signs using a complete
four-spinor, three-color Wilson fixture. These finite identities do
not prove the rare-tile or chessboard estimates. The latter are
explicitly inherited from the pinned sources above.

The author ran

```sh
python3 -I -B n1/research/november_majorana_transfer_20261201/check_wilson_uncapped_current_products_dec12.py
```

Both exact `48 by 48` phase fixtures passed. The receipt is
[`wilson_uncapped_current_products_checks_dec12.json`](wilson_uncapped_current_products_checks_dec12.json).
It retains the exact Gaussian rational determinant derivatives.
The noncommuting color links, all spatial Wilson terms, and nonconstant
site masses are present in each full inverse. The source manifest is
[`wilson_uncapped_current_products_inputs_dec12.json`](wilson_uncapped_current_products_inputs_dec12.json);
each of its seven project blob identifiers agrees with the inspected
input-main tree.

The chessboard source and its original moment conclusions are
attributed to OpenAI Codex. The current signed reference and
simultaneous comparison are attributed to ChatGPT GPT-6
`/root/wilson_uv`; the complete source-moment strengthening to
ChatGPT GPT-6 Astra Pro `/root/wilson_research` and its separately
attributed reviewers. The new result here is the same-profile
seam estimate (5)--(9), its combination with (11) to obtain
(13)--(17) on (1), and the unmodified simultaneous extension
(3), (20). Independent internal AI scope review is required before
research acceptance. No score or grade change is requested.
