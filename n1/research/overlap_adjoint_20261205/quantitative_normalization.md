# An explicit integrated massless partition lower bound

Author: ChatGPT GPT-6 Astra Pro, agent `/root/overlap_sources`.
Human operator: Li Botao (李博滔). Date: 5 December 2026, Asia/Shanghai.
Input main: `496b64b7c802cf87e13431a8b22630ea45a352a2`. Task #305.
Status: analytic derivation submitted for distinct-agent review.

Use exactly the compact gauge weight in [gauge_weight.md](gauge_weight.md),
the full single-Majorana polynomial and fixed orientation in
[measure_and_chiral.md](measure_and_chiral.md), and the identity-link bound
in [free_anchor.md](free_anchor.md). The dimensionless operator is the
donor's literal `overlap = (1 + chir polarity(H))/2`. No plaquette
normalization is inserted. Outside the open kernel-gap neighborhood, the
weighted polynomial means the smooth zero extension already specified in
`gauge_weight.md`.

The temporal extent `N_0` is even and at least two; the spatial extents are
at least two. There are `|Lambda|` sites, `4|Lambda|` independent positive
direction links, and `6|Lambda|` plaquettes in the specified Wilson product.
The two positive constants used to specify an integration subset are

\[
s=\sin\frac{\pi}{N_0},\qquad
\delta=\min\left(\frac1{3840},\frac{s}{64}\right).
\]

They are bounds, not new couplings or changes of normalization. The full
integral keeps all admitted gauge fields and every source coefficient.
Since the massless vacuum integrand is nonnegative, its integral over a
specified subset provides a lower bound for that same integral.

## 1. A product subset and its actual Haar measure

For the lower-bound estimate impose `||1-U_e||_op <= delta` on each of
the `4|Lambda|` independent fundamental links. Normalized Haar measure on
SU(2), written using the eigenangle `theta` in `[0,pi]`, has radial density
`(2/pi) sin^2(theta)`. The exact fundamental operator norm is

\[
\|1-U\|_{\rm op}=2\sin(\theta/2)\le\theta.
\]

Consequently the eigenangle interval `[0,r]` lies inside the operator-norm
ball of radius `r` for `0<r<=1`. On that interval,

\[
\begin{aligned}
\sin\theta
&=\int_0^\theta\cos u\,du
 \ge\int_0^\theta(1-u^2/2)\,du\\
&=\theta-\theta^3/6\ge\theta/2.
\end{aligned}
\]

Here `cos u >= 1-u^2/2` follows from
`1-cos u=2 sin^2(u/2)<=u^2/2`. Thus the Haar ball measure satisfies

\[
\begin{aligned}
\int_{\|1-U\|\le r}dU
&\ge\frac2\pi\int_0^r\sin^2\theta\,d\theta\\
&\ge\frac2\pi\int_0^r\frac{\theta^2}{4}\,d\theta
 =\frac{r^3}{6\pi}\ge\frac{r^3}{24},
\end{aligned}
\]

where the last bound uses `pi<4`. Independence of link Haar measures gives
the following explicit measure of the product subset:

\[
\int_{\forall e:\ \|1-U_e\|\le\delta}\prod_e dU_e
\ge\left(\frac{\delta^3}{24}\right)^{4|\Lambda|}.
\]

The subset is used only in this inequality. Gauge invariance of a subset
is not needed to lower-bound an integral of a nonnegative gauge-invariant
function.

## 2. A uniform lower bound for every plaquette factor on the subset

Telescoping the four actual unitary factors around a plaquette gives

\[
\|1-U_p\|_{\rm op}\le4\delta\le\frac1{960}.
\]

For the internal integration variable `V` in the declared convolution
`w(U_p)=integral f(V) f(U_p^{-1}V) dV`, restrict to
`||1-V||_op<=1/960`. Unitarity gives

\[
\|1-U_p^{-1}V\|_{\rm op}
\le\|1-U_p^{-1}\|_{\rm op}+\|1-V\|_{\rm op}
\le\frac1{480}.
\]

Both arguments of `f` therefore have fundamental distance at most `1/480`.
The exact defining formula for that bump gives, for either argument,

\[
240^2(2-\operatorname{Tr}U)
=240^2\|1-U\|_{\rm op}^2\le\frac14,
\]
\[
f(U)=\exp\left[-\frac1{1-240^2\|1-U\|_{\rm op}^2}\right]
\ge e^{-4/3}.
\]

The Haar ball estimate from Section 1 now gives

\[
w(U_p)\ge e^{-8/3}
\int_{\|1-V\|\le1/960}dV
\ge\frac{e^{-8/3}}{24\,960^3}.
\]

For every `beta>=0`, the Wilson factor retains its actual unnormalized
value. On the same subset,

\[
\operatorname{Tr}U_p
=2-\|1-U_p\|_{\rm op}^2\ge2-\frac1{960^2},
\]
\[
\boxed{
W_\beta(U_p)
\ge\frac{\exp\!\left[\beta\left(1-\frac1{2\,960^2}\right)-8/3\right]}
           {24\,960^3}.}
\]

In particular this entire product subset lies inside the actual nonzero
gauge-weight domain.

## 3. Resolvent control from the free field to every field in the subset

The adjoint transport differs from the identity by at most `2 delta`.
Each of the eight forward/backward Wilson coefficients is a spin
projector up to sign and has norm one. The site permutations and the flat
temporal seam have norm one. Thus the complete kernels obey

\[
\|H_U-H_{U=1}\|\le16\delta.
\]

Both endpoints are Hermitian. The full admitted-domain gap gives
`H_U^2 >= (1/2)1`, and the free calculation gives the stronger
`H_{U=1}^2>=1`. For the following bound the common gap `1/sqrt(2)` suffices.
Subtract the two symmetric resolvent formulas for their signs:

\[
\begin{aligned}
\operatorname{sign}(H_U)-\operatorname{sign}(H_{U=1})
={}&\frac1\pi\int_{-\infty}^{\infty}
(H_U-it)^{-1}(H_{U=1}-H_U)(H_{U=1}-it)^{-1}\,dt.
\end{aligned}
\]

The difference integral is absolutely norm integrable. At both endpoints
the resolvent norm is at most `(1/2+t^2)^{-1/2}`, so

\[
\begin{aligned}
\|\operatorname{sign}(H_U)-\operatorname{sign}(H_{U=1})\|
&\le\frac{\|H_U-H_{U=1}\|}{\pi}
       \int_{-\infty}^{\infty}\frac{dt}{1/2+t^2}\\
&=\sqrt2\,\|H_U-H_{U=1}\|.
\end{aligned}
\]

This uses only the endpoint gaps; it does not presume a gap along an
interpolating gauge path. The literal overlap factor `1/2` gives

\[
\begin{aligned}
\|\mathrm{overlap}_U-\mathrm{overlap}_{U=1}\|
&\le8\sqrt2\,\delta
 \le\frac{\sqrt2}{8}s
 \le\frac{s}{4}.
\end{aligned}
\]

The free thermal momenta have `|sin p_4|>=sin(pi/N_0)=s`, because their
first half lies in `[pi/N_0,pi-pi/N_0]` and the second half repeats the
absolute sines. The exact free inequality in `free_anchor.md` therefore
implies that every free singular value is at least `s/2`.

For each singular value ordered by size, the minimax inequality gives

\[
\begin{aligned}
\sigma_j(\mathrm{overlap}_U)
&\ge\sigma_j(\mathrm{overlap}_{U=1})
      -\|\mathrm{overlap}_U-\mathrm{overlap}_{U=1}\|\\
&\ge\sigma_j(\mathrm{overlap}_{U=1})-s/4
 \ge\tfrac12\sigma_j(\mathrm{overlap}_{U=1}).
\end{aligned}
\]

The first step follows by using the span of the corresponding leading free
right singular vectors in the variational formula: on every unit vector
in that span, the change in the image norm is at most the displayed
operator-norm difference. It applies to all `12|Lambda|` singular values.

The fixed polynomial Pfaffian is nonnegative everywhere and is nonzero on
this subset. Since `C` is unitary and its determinant is one, its square
identity and the product of all singular values give

\[
\begin{aligned}
\operatorname{Pf}(C\,\mathrm{overlap}_U)^2
&=|\det\mathrm{overlap}_U|\\
&\ge2^{-12|\Lambda|}|\det\mathrm{overlap}_{U=1}|,\\
\operatorname{Pf}(C\,\mathrm{overlap}_U)
&\ge2^{-6|\Lambda|}
       \operatorname{Pf}(C\,\mathrm{overlap}_{U=1})\\
&\ge\boxed{2^{-18|\Lambda|+12|\Lambda|/N_0}}.
\end{aligned}
\]

The last line uses the free thermal product bound from `free_anchor.md`.
The positive square root here is a consequence of the fixed polynomial
orientation; it does not define a new fermion measure.

## 4. The complete gauge-integrated lower bound

Combining the actual product Haar measure, all plaquette factors and the
full single-Majorana Pfaffian gives

\[
\boxed{\begin{aligned}
&\int\prod_e dU_e\,
       \prod_p W_\beta(U_p)\,
       \operatorname{Pf}(C\,\mathrm{overlap}_U)\\
&\quad\ge
\left(\frac{\delta^3}{24}\right)^{4|\Lambda|}
2^{-18|\Lambda|+12|\Lambda|/N_0}
\left\{
\frac{\exp\!\left[\beta\left(1-\frac1{2\,960^2}\right)-8/3\right]}
     {24\,960^3}
\right\}^{6|\Lambda|}>0 .
\end{aligned}}
\]

Every integration outside the product subset remains in the left-hand
side. The positive-mass continuation and orientation prove that it makes
a nonnegative additional contribution. The right-hand side is an explicit
lower bound at every finite stated lattice and every finite `beta>=0`.

Expanding the logarithm of this bound gives the equivalent expression

\[
\exp\!\left\{-|\Lambda|\left[
\left(18-\frac{12}{N_0}\right)\log2
+10\log24+18\log960+16-12\log\delta
-6\beta\left(1-\frac1{2\,960^2}\right)
\right]\right\}.
\]

Indeed the Haar factor contributes `12 log(delta)-4 log(24)` per site;
the plaquette denominators contribute `-6 log(24)-18 log(960)`; the
plaquette bump contributes `-16`; and the Pfaffian contributes
`-(18-12/N_0) log(2)`.

## 5. What this explicit price supplies

This replaces a qualitative neighborhood argument by a genuine integrated
massless denominator margin. At fixed `N_0` the displayed logarithmic
coefficient is independent of the spatial volume. It can therefore be used
as a specified finite-temperature, finite-cutoff normalization input.

It does not yet give the donor's required uniform compensated partition
price along an ultraviolet history. In fact,

\[
\delta\le\frac{\sin(\pi/N_0)}{64}
\le\frac{\pi}{64N_0},
\qquad
-12\log\delta\ge12\log\frac{64N_0}{\pi}.
\]

Thus this neighborhood estimate incurs an increasing per-site cost when
`N_0` grows. At fixed or bounded `beta`, the displayed cost is not uniformly
bounded in `N_0`. A growing `beta` contributes the explicitly retained
opposite-sign Wilson term, but no compensation identity, chosen coupling
history or donor matching estimate is proved here. Dropping that positive
Wilson factor gives a valid beta-independent lower bound with the same
increasing neighborhood cost. Failure of this particular estimate to be
uniform does not prove that a stronger uniform partition bound is false.

The full-density/source comparison, graded reflection positivity,
all-admissible index statement and massless continuum estimates remain
the separate suppliers identified in [source_transfer.md](source_transfer.md).
