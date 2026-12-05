# A decreasing compensation hierarchy with the original physical source constant

Issue #305; task `overlap-adjoint-20261205`; route `adjoint_overlap`; C14 supplier.
Human operator: Li Botao. Derivation: ChatGPT GPT-6 Astra Pro, internal AI agent
`/root/vacuum_margin`; ultraviolet-window estimate contributed by `/root`. Input main: `5d3cf602455d5b6c8211b55625a2f04f5bea3fd4`.
This note preserves the original thermal overlap, gauge weight, source rows,
contacts and positive-or-zero Majorana Pfaffian. It changes no score.

Use `D`, `p_m`, `c_k`, `g`, `u`, `N=32b`, `c_b=(1-b^{-1})/2`,
`r=12*32^4`, `T_b`, and `I_J` from the
[sharp compensation theorem](compensated_mass_sharp_constants.md).
The parameter `x` below is the **fixed zero-mode floor**, rather than the
squared smallest comparison mass:

\[
 x=\frac{3}{8N^2},\qquad
 c_k=\prod_{j=1}^{k}j^{(-1)^{j+1}\binom{k}{j}},\qquad
 g_k(u)=\prod_{j=1}^{k}
 \left[u+\frac{jx}{c_k}(1-u)\right]^{(-1)^{j+1}\binom{k}{j}},
 \quad 0\le u\le1.                                            \tag{1}
\]

The subscript records the existing compensation order. All factors in (1)
are strictly positive. In particular, `g_k(0)=x` and `g_k(1)=1` at every order.
For orders satisfying `kx/c_k<=1`, (1) is exactly the previous physical
positive-mass product at masses `sqrt(jx/c_k)`, with every mass in `[0,1]`.
For arbitrary orders, (1) defines an auxiliary positive scalar functional of
**the same full operator**; it does not assert an enlarged physical mass
trajectory. Order three is precisely the original product at
`1/N`, `sqrt(2)/N`, `sqrt(3)/N` because `c_3=3/8`.

The result is

\[
 \boxed{\max\{u,x\}\le g_{k+1}(u)\le g_k(u)
                  \le u+x(1-u)\le1.}                         \tag{2}
\]

The middle inequality is strict for `0<u<1`. Thus increasing the order
improves the comparison while preserving the physical zero-mode floor and
the complete original source constant. The pointwise limiting scalar is
computed below; its original gauge-integrated normalization still needs a
bound.

## 1. An integral identity for the compensation order

First use a generic nonnegative argument `v`, and write

\[
 f_k(v)=\prod_{j=1}^{k}(1+jv)^{(-1)^{j+1}\binom{k}{j}}.
\]

For `v>0`, the elementary identity
`log(1+jv)=integral_0^infinity e^{-t}(1-e^{-jvt})dt/t` gives, after the
finite binomial sum and the substitution `s=vt`,

\[
 \log f_k(v)=\int_0^\infty
        \frac{e^{-s/v}(1-e^{-s})^k}{s}\,ds.                   \tag{3}
\]

To compare the orders, let `M_k` be the maximum of `k` independent positive
variables, each with density `e^{-t}dt`. Its distribution is
`Pr(M_k<=s)=(1-e^{-s})^k`. Tonelli's theorem applied to the nonnegative
integrand in (3) gives the exact alternative

\[
 \log f_k(v)=\mathbb E\int_{M_k/v}^{\infty}\frac{e^{-t}}t\,dt,
 \qquad \mathbb E M_k=\sum_{j=1}^k\frac1j.                    \tag{4}
\]

The last identity follows by integrating `1-(1-e^{-s})^k` over positive
`s`; substituting `y=1-e^{-s}` leaves
`integral_0^1 (1-y^k)/(1-y)dy`.

Here `gamma_E` denotes Euler's constant, equivalently
`-integral_0^infinity e^{-t}log(t)dt`. Integration by parts gives

\[
 \int_z^\infty\frac{e^{-t}}t\,dt+\log z
       \longrightarrow-\gamma_{\mathrm E}\quad(z\downarrow0).
\]

The density of `M_k` is
`k e^{-t}(1-e^{-t})^{k-1}`. Expand its finite binomial polynomial and use
`integral_0^infinity e^{-jt}log(t)dt=(-gamma_E-log(j))/j`.
This gives

\[
 \boxed{c_k=\exp[-\gamma_{\mathrm E}-\mathbb E\log M_k].}      \tag{5}
\]

Thus for every `z>0`,

\[
 \log f_k(z/c_k)=
 \mathbb E\int_{
    e^{-\gamma_{\mathrm E}}\exp(\log M_k-\mathbb E\log M_k)/z
                  }^\infty \frac{e^{-t}}t\,dt .              \tag{6}
\]

No probability in (4)--(6) is the gauge probability; it is only an exact
one-variable representation of the compensation coefficients.

## 2. Monotonicity at a fixed floor

We prove the required order comparison, rather than inferring it from
separate bounds on massive partition functions. For `0<p<1`, the quantile
of `log M_k` is

\[
 \log[-\log(1-p^{1/k})].
\]

Extend its displayed distribution to real `k>=1` solely for this comparison.
If `t=-log(p)/k`, its derivative with respect to `log k` is

\[
 \frac{t}{(e^t-1)[-\log(1-e^{-t})]}.                          \tag{7}
\]

The denominator in (7) equals

\[
 (e^t-1)[-\log(1-e^{-t})]
   =1-\sum_{n=1}^{\infty}\frac{e^{-nt}}{n(n+1)}.             \tag{8}
\]

For positive `t` this is strictly increasing and strictly concave, and
it tends to zero at `t=0`. Its ratio to `t` therefore strictly decreases;
(7) strictly increases with `t`. Since `t` decreases with `p`, the
quantile difference for a larger and a smaller order is decreasing in
`p`. Subtracting its mean makes that difference have integral zero. It
is consequently positive in the lower quantile range and negative in
the upper range, with at most one crossing.

For completeness this single crossing implies the needed convex-function
inequality. Both centered quantiles are increasing. At their crossing
choose a supporting-line slope of any convex function. Below the crossing,
the change in the function is at most that slope times the quantile
change; above the crossing the same inequality holds because the quantile
change reverses sign and the convex slopes are larger. Integration cancels
the centered quantile change. Therefore a convex function has no larger
expectation at the larger order.

For a fixed positive `z`, the function of a real argument `y`

\[
 \int_{e^{-\gamma_{\mathrm E}}e^y/z}^\infty\frac{e^{-t}}t\,dt
\]

has first derivative `-exp(-e^{-gamma_E}e^y/z)` and second derivative

\[
 \frac{e^{-\gamma_{\mathrm E}}e^y}{z}
        \exp\!\left[-\frac{e^{-\gamma_{\mathrm E}}e^y}{z}\right]>0.
\]

It is strictly convex and one-Lipschitz. Apply the just-proved centered
quantile comparison in (6). This proves
`f_{k+1}(z/c_{k+1})<f_k(z/c_k)`. In (1), set
`z=x(1-u)/u` for `0<u<1`. Multiplication by `u` proves the strict middle
inequality of (2). At both endpoints there is equality.

## 3. The floor, the upper bound, and the complete source

The all-order scalar proof in
[the sharp-constant note, equations (2)--(5)](compensated_mass_sharp_constants.md)
shows that `f_k` is convex, increasing, and its derivative increases to
`c_k`. Those derivative identities hold for every `v>=0`; their proof
uses no upper bound on `kv`. It follows that

\[
 u\le g_k(u)\le u+x(1-u).
\]

The function `u f_k(x(1-u)/(c_k u))` is the perspective of a convex
function along an affine line, hence is convex in positive `u`. This can
also be checked without invoking a convexity rule: its second derivative
is the nonnegative value

\[
 \frac{(x/c_k)^2}{u^3}\,
 f_k''\!\left(\frac{x(1-u)}{c_k u}\right).
\]

Dividing the finite rational numerator and denominator gives the exact limit

\[
 \lim_{v\to\infty}[f_k(v)-c_k v]=c_k\sum_{j=1}^k\frac1j.
\]

It follows directly
that the right derivative of `g_k` at zero is

\[
 g_k'(0+)=c_k\sum_{j=1}^k\frac1j-x
   =e^{-\gamma_{\mathrm E}}
       \frac{\mathbb E M_k}{\exp(\mathbb E\log M_k)}-x
   \ge e^{-\gamma_{\mathrm E}}-x>0.                           \tag{9}
\]

The inequality is Jensen's inequality for the logarithm. The last strict
sign holds on the physical sequence `N>=96`: `gamma_E<1`, `e<3`, and
`x=3/(8N^2)<1/3`. Thus convexity and `g_k(0)=x` give `g_k(u)>=x`.
This proves all of (2).

Define `G_k` in this note to be the positive fourth root of the determinant
of `g_k(D^*D)`, including **all `12N^4` fine coordinates**:

\[
 G_k(U)=\det[g_k(D(U)^*D(U))]^{1/4}.                          \tag{10}
\]

At every allowed finite order this is the original same-field compensated
product of physical positive Pfaffians. It obeys

\[
 p_0(U)\le G_{k+1}(U)\le G_k(U)\le1.
\]

In the original full-matrix terminal calculation, multiply
`D+(bc_b)^{-1}Q_b^TQ_b` on both sides by `g_k(D^*D)^{-1/4}`.
Normality of `D` and `g_k(u)>=u` bound its first summand by one. The second
summand has rank at most the **original** terminal rank `r` and norm at
most `1/(bc_b sqrt(x))`, because `g_k(u)>=x`. The determinant singular-value
bound, with the original Pfaffian square root and contact, gives

\[
 T_b(U)\le
 \left(c_b+\frac1{b\sqrt x}\right)^{r/2}G_k(U)
 =\left(c_b+32\sqrt{\frac83}\right)^{r/2}G_k(U).              \tag{11}
\]

Apply the already proved full complementary-Pfaffian bound for the exact
original terminal density. For every even coordinate word `J`,

\[
 \boxed{|I_J(U)|\le
   \left(1+64\sqrt{\frac83}\right)^{r/2}G_k(U).}             \tag{12}
\]

For arbitrary original source rows the same square root of their Hermitian
Gram determinant multiplies (12). Dependent rows have vanishing exterior
product. Odd words vanish. The original source-contact polynomial is the
one used in deriving (11)--(12), so no contact or saturated sector is
removed. These are the **same constants** as in order three, independent
of `k`. In particular one cannot obtain (12) merely by decreasing the old
right side; the floor and full-matrix rank argument above are essential.

## 4. The limiting scalar and exact gauge-integrated comparison

The elementary bounds

\[
 \Pr(M_k>\log k+t)\le e^{-t},\qquad
 \Pr(M_k<\log k-t)\le\exp(-e^t)
 \quad(0\le t\le\log k)
\]

follow directly from the distribution in (4). They imply
`log M_k-log log k` tends to zero in mean square. An explicit bound useful
for checking this implication, valid for integers `k>=8`, is

\[
 \operatorname{Var}(\log M_k)
 \le\frac{8(1+e^{-1})}{(\log k)^2}
       +2(\log\log k)^2 e^{-\sqrt k}+\frac4{k^2}.            \tag{13}
\]

Indeed on `M_k>=log(k)/2`, the square of the log ratio is at most
`4(M_k-log k)^2/(log k)^2`; its two tails have second moments at most
`2` and `2/e`. On the remaining event with `M_k>=1`, use
`log(log(k)/M_k)<=log log k` and probability at most `e^{-sqrt k}`.
On `M_k<1`, the density is at most `k t^{k-1}`, and
`integral_0^1 k t^{k-1}(log t)^2dt=2/k^2`. The inequality
`(a+b)^2<=2a^2+2b^2` gives the last two terms in (13).

The one-Lipschitz property in Section 2 and (13) allow the limit in (6).
For `0<u<1` the result is

\[
 \boxed{g_\infty(u)=u\exp\!\left[
       \int_{e^{-\gamma_{\mathrm E}}u/[x(1-u)]}^{\infty}
                                  \frac{e^{-t}}t\,dt\right],
 \qquad g_\infty(0)=x,\quad g_\infty(1)=1.}                  \tag{14}
\]

The small-argument identity following (4) proves continuity at zero;
the integral tends to zero at the upper endpoint. By (2), the full
operator remains positive with `g_infinity(D^*D)>=x`. Its complete determinant
and every physical source in (11)--(12) thus remain defined at exact fine
zero modes. Such a field has `p_0=0` but a strictly positive comparison
factor; it is retained throughout.

There is also a finite-order error bound. The second derivative in
Section 2 is at most `1/e`. Taylor's formula about the mean zero argument,
followed by expectation, yields for every `z>0`

\[
 0\le\log f_k(z/c_k)
       -\int_{e^{-\gamma_{\mathrm E}}/z}^{\infty}\frac{e^{-t}}t\,dt
 \le\frac{\operatorname{Var}(\log M_k)}{2e}.
\]

Therefore, at every fixed physical cutoff and every admitted field,

\[
 0\le\log\frac{G_k(U)}{G_\infty(U)}
 \le\frac{3N^4}{2e}\operatorname{Var}(\log M_k),
 \qquad G_\infty=\det[g_\infty(D^*D)]^{1/4}.                \tag{15}
\]

The factor `3N^4` is the exact fine dimension divided by four. The
endpoints of (14) contribute zero to the logarithmic difference. This
error is not claimed small uniformly in `N` at fixed `k`.

### A uniform error above a shrinking physical spectral window

Formula (14) gives a sharper actual bound on the high singular values than
any fixed compensation order. For any fixed `0<=alpha<1`, summing over
**all original fine singular values** that satisfy `sigma>=N^{-alpha}` gives

\[
 \frac14\sum_{\sigma_i(D)\ge N^{-\alpha}}
       \log\frac{g_\infty(\sigma_i(D)^2)}{\sigma_i(D)^2}
 \le
 \frac{3N^4\exp[-(8e^{-\gamma_{\mathrm E}}/3)N^{2(1-\alpha)}]}
 {(8e^{-\gamma_{\mathrm E}}/3)N^{2(1-\alpha)}} .               \tag{16}
\]

Indeed the lower integration endpoint in (14) is
`(8e^{-gamma_E}/3)N^2 u/(1-u)`. At the indicated singular values it is at
least `(8e^{-gamma_E}/3)N^{2(1-alpha)}`. The direct inequality
`integral_A^infinity e^{-t}dt/t <= e^{-A}/A` and the exact count
`12N^4` prove (16), including the value zero at `u=1`.

There is a useful logarithmic window with completely numerical constants.
Since `gamma_E<1` and `e<3`, the coefficient `8e^{-gamma_E}/3` is larger
than `8/9`. Hence for every physical `N>=96`,

\[
 \boxed{
 0\le\frac14\sum_{\sigma_i(D)\ge3\sqrt{\log N}/N}
       \log\frac{g_\infty(\sigma_i(D)^2)}{\sigma_i(D)^2}
 \le\frac{3}{8N^4\log N}.}                                  \tag{17}
\]

This is uniform over the entire original admitted gauge domain. It
retains the determinant of the full operator: (16)--(17) bound specified
terms of its logarithm and introduce no new field restriction. The
remaining terms include every exact zero mode and every physical small
singular value. Their original gauge expectation is the unresolved
normalization below.

Write `dmu_beta` for the unchanged gauge weight including all Haar
integrations, and `Z_0=integral p_0 dmu_beta`. At each fixed cutoff,
dominated convergence using `0<G_k<=1` proves

\[
 \boxed{
 Z_0\le\int G_\infty\,d\mu_\beta
       =\lim_{k\to\infty}\int G_k\,d\mu_\beta
       \le\int G_3\,d\mu_\beta.}                           \tag{18}
\]

Every original bounded gauge spectator and source row in (12) is dominated
by `G_infinity` with exactly the same constant, by the pointwise limit.
The numerator in (18) is strictly improved from any finite order on the
open set of fields with a singular value strictly between zero and one;
this open set has positive original Haar weight near the thermal identity
field. All masses and limits used to establish (18) are taken **inside the
same gauge field**, before integration. No factorization into separately
integrated massive partition functions is asserted.

The remaining sufficient C14 estimate is now the uniform bound on
`integral G_infinity dmu_beta / Z_0` along the original running family,
with the original complete source norms. Equations (2), (12), and (18)
make this a smaller positive numerator than the previously used order-three
one, while its exact-zero contribution and source constant are unchanged.
The required uniform bound has not been proved here. No C14 or C15 credit
is requested.

## Exact finite checks

`python3 -I -B n1/research/overlap_adjoint_20261205/check_fixed_floor_compensation.py`
checks the rational fixed-floor scalar inequalities, the binomial and
harmonic identities used above, and the original complete twelve-coordinate
Majorana source fixtures at several compensation orders. These fixtures
verify finite algebra and all even source words on their stated full
spin-colour space; they do not evaluate the unrestricted physical gauge
integral or certify its uniform normalization.

Signed: ChatGPT GPT-6 Astra Pro, `/root/vacuum_margin`.
