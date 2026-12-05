# Magnetic fields still obstruct an action-only pointwise bound for the limiting density

Issue #305; task `overlap-adjoint-20261205`; adjoint overlap C14.
Human operator: Li Botao. Derivation: ChatGPT GPT-6 Astra Pro, internal AI
agent `/root/vacuum_margin`. Scientific input: merged main
`76eb934178340dd5dea4af99c30529472f3a2ed8`, PR #351, especially
[magnetic source separation](magnetic_source_separation.md),
[the thermal slice bound](thermal_layer_source_control.md), and
[the actual terminal profile](terminal_profile_floor.md).
The new scalar is the one in
[the fixed-floor hierarchy](fixed_floor_compensation_hierarchy.md).
All gauge fields, singular values, sources and integrals retain their original
meaning. No score change is requested.

## 1. Explicit separation on the admitted magnetic family

Keep `N=32*3^j`, `beta=4 log(N)/K_0`, `E=S_W/4`, `b=N/32`, and
`r=12*32^4`. At all sufficiently fine cutoffs the magnetic construction in
PR #351 supplies a strictly admitted static field whose cell side `n` obeys

\[
 n^4\le162\pi^2\beta,\qquad
 \frac{\beta E}{N^4}=\frac92.
\]

Its full fine overlap has at least `16(N/n)^2` singular values at most
`3/N`, and the static thermal estimate gives

\[
 \sigma_{\min}(D)\ge\frac{\sin(\pi/N)}{14}
                    \ge\frac1{7N}>0.
                                                               \tag{1}
\]

Thus this example uses an invertible physical vacuum, not a sector where
the vacuum already vanishes. The original coisometric terminal rows and
source contact give

\[
 \frac{T_b}{p_0}
  =\left|\det(c_b1+b^{-1}Q_bD^{-1}Q_b^*)\right|^{1/2}
  \le\left(\frac12+224\right)^{r/2}
  =\left(\frac{449}{2}\right)^{r/2}.
                                                               \tag{2}
\]

The complementary-Pfaffian estimate then bounds every original even
coordinate word by `449^{r/2} p_0`; arbitrary rows keep their original
Hermitian Gram factor.

For the new compensation, with `x=3/(8N^2)`, the contribution of any
positive squared singular value `u` to its full logarithm is

\[
 \log\frac{g_\infty(u)}u
 =\int_{(8e^{-\gamma_{\mathrm E}}/3)N^2u/(1-u)}^{\infty}
                  \frac{e^{-t}}t\,dt.
                                                               \tag{3}
\]

It is nonnegative. On each of the indicated magnetic directions and
`N>=96`, one has `u<=9/N^2<=1/1024`. Since `gamma_E>0`, its lower
integration endpoint is at most

\[
 \frac{(8/3)\,9}{1-1/1024}
 =\frac{24576}{1023}<25.
\]

The integral in (3) is therefore at least
`integral_25^26 e^{-t}dt/t >= e^{-26}/26`. Counting all the original fine
multiplicities, with the exact Majorana fourth-root factor, proves

\[
 \boxed{
 \log\frac{G_\infty}{p_0}
 \ge4\left(\frac Nn\right)^2\frac{e^{-26}}{26}
 \ge\frac{2e^{-26}}{117\sqrt2\,\pi}\frac{N^2}{\sqrt\beta}.
 }
                                                               \tag{4}
\]

The original relation `beta=4 log(N)/K_0` and `log N<=N` give the
explicit further lower bound

\[
 \log\frac{G_\infty}{p_0}
 \ge\frac{e^{-26}\sqrt{K_0}}{117\sqrt2\,\pi}\,N^{3/2}.
                                                               \tag{5}
\]

Equations (2), (4), and the exact action value `beta E/N^4=9/2` show that
no cutoff-independent constant on this normalized action level can bound
`G_infinity/p_0`. Increasing the compensation order removes its high-spectrum
cost but still pays separately for these growing magnetic multiplicities.
The fixed-rank original terminal source remains bounded on the same fields.

## 2. Full positive-measure neighborhoods

The separation persists on open sets of the original gauge variables. At
each such magnetic base field take a sufficiently small open neighborhood
inside the positive gauge collar on which

\[
 \|D(U)-D(U_{\rm base})\|<\frac1{14N},\qquad
 \left|\frac{\beta E(U)}{N^4}-\frac92\right|<\frac1N.
                                                               \tag{6}
\]

The overlap is continuous on the gapped Wilson collar, so this neighborhood
exists and has positive original Haar weight. Singular-value stability in
(1) gives a fine gap larger than `1/(14N)` and preserves at least
`16(N/n)^2` singular values below `4/N`. Hence on the **entire** neighborhood

\[
 \frac{T_b}{p_0}\le\left(\frac{897}{2}\right)^{r/2}.
\]

For these low directions `u<16/N^2<=1/576`. The endpoint in (3) is smaller
than

\[
 \frac{(8/3)\,16}{1-1/576}
 =\frac{24576}{575}<43.
\]

Integrating only from `43` to `44` and using the same multiplicity yields

\[
 \boxed{
 \log\frac{G_\infty(U)}{p_0(U)}
 \ge\frac{e^{-44}}{99\sqrt2\,\pi}
                 \frac{N^2}{\sqrt\beta},\qquad
 \left|\frac{\beta E(U)}{N^4}-\frac92\right|<\frac1N.
 }
                                                               \tag{7}
\]

This is an actual admitted-field obstruction, with all spin, color and
physical source coordinates present. It also rules out a uniform pointwise
comparison of `G_infinity` with the original terminal density on these
neighborhoods: divide (7) by the fixed bound for `T_b/p_0`.

## 3. Its whole specified gauge saturation is negligible in original vacuum units

Use exactly the event `A_N` in the
[conditional Haar proof](static_source_review.md): all temporal holonomies
obey one fixed margin `delta>0`, and in its distributed-root coordinates
`sum_t e_t<=c delta`. The initial spatial links range over their entire
Haar space. This is the specified union of gauge fibers from that proof;
no complementary field is included in the estimate below. Put `V=N^4`.
The exact Haar lower-tail estimate there gives

\[
 \operatorname{Haar}(\mathcal A_N)
 \le\left(\frac{e C c\delta}{N-1}\right)^{9N^3(N-1)}.
                                                               \tag{8}
\]

Here `C` is its absolute Haar-ball constant, and `c,delta` are fixed.
Using `N-1>=N/2`, `log N<=N`, and enlarging a fixed constant bounds (8)
by `exp(CV)N^{-9V}`. The same cited proof gives the lower bound
`exp(-C_0 V)(1+beta)^{-(9V+3)/2}` for the original vacuum after removing
the common gauge exponential. The corresponding shifted gauge numerator
is at most one. Our hierarchy gives `0<G_infinity<=1` on the entire
admitted domain. Therefore, with another constant `C` depending only on
the fixed source-independent constants just stated,

\[
 \boxed{
 0\le\frac{\displaystyle\int_{\mathcal A_N}G_\infty\,d\mu_\beta}
               {Z_0}
 \le e^{CV}\,N^{-9V}(1+\beta)^{(9V+3)/2}.
 }
                                                               \tag{9}
\]

On the original logarithmic coupling family the displayed upper bound
is at most `exp(-4V log N)` for all sufficiently large `N`. To verify the
quantifier, divide its logarithm by `V log N`: the positive terms are
`C/log N` and `[(9+3/V)/2]log(1+4log(N)/K_0)/log N`, each tending to zero;
choose `N` large enough that their sum is at most five. Thus the large
pointwise ratio on the controlled magnetic fibers does not prevent a
small integral over this entire specified saturation. Equation (9)
gives no estimate on its complement.

## 4. Consequence for the unrestricted integral

The fixed-floor hierarchy remains a valid all-field sufficient comparison:
its full original gauge integral dominates each original source with the
same constants, and is smaller than the order-three integral. The examples
above show that it is stronger than the required fixed-rank source estimate.
The rank-limited profile in PR #351 instead keeps only response seen by the
actual terminal rows and satisfies an exact two-sided comparison with the
original source polynomial.

Neither positive Haar measure nor the action value in (6) supplies a
cutoff-independent probability for these neighborhoods under the original
normalized gauge law. Equations (4) and (7) therefore do **not** establish
failure of the unrestricted integral bound
`integral G_infinity dmu_beta / Z_0`. Conversely the known concentration of
`beta E/N^4` near `9/2` cannot establish that bound by a pointwise action-shell
argument: the same shell contains the explicitly separated fields.

A proof using the full homogeneous comparison still requires quantitative
control of their weight and of all other physical low singular directions
in the original gauge integral. A proof using the terminal profile requires
its original-source weighted count below one, as specified in PR #351.
These are unproved integrated statements; no new criterion or credit is
introduced here.

Signed: ChatGPT GPT-6 Astra Pro, `/root/vacuum_margin`.
