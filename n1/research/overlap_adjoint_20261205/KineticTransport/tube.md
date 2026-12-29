# A complex domain containing the positive sea mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap D01.2 and C16.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input 7a86c1a741db3f520b0188c5baca552b234e377e](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/7a86c1a741db3f520b0188c5baca552b234e377e).

## 1. Complex current bound from real transport

Use [Ward §1](ward.md) with the one smooth weight of
[Weight (1)](weight.md). Write $v=m/a$ and keep
$\lambda$ free initially. Use the fixed-ratio depth
$n$ and the increasing depth $N$ of [Fit](fit.md).
We prove on each plateau and for each retained period
$d$ that on a bidisk
$$
    |\lambda|\le R,\qquad |v|\le R,\qquad
    R=\frac{c_d}{1+n}                                               \tag{1}
$$
the massless and massive normalized microscopic
readings are analytic and the six barred entries
are bounded by a common $E_N\ge1$ of the class in
Ward §1. The constant $c_d>0$ can be decreased.
The bar denotes the rescaling to physical units. Extend coefficient identities from
real parameters using the original ordered polynomials.

The first ingredient is a bound on the displaced
bare-to-reference matrix $B_n$ of
[Transport (1)](../../mass_gap_d01_vanishing_sea_mass_20261229/transport.md).
On a fixed complex disk $|\lambda|\le r$ its entries
have bound $H=\exp(C_d(1+n))$ by [Ward §1](ward.md).
On the real interval $|\lambda|\le r/2$ the bound is
$E_N$ by real transport. Use the degree-$p$ Taylor
polynomial of [Response §1](response.md) with
$p=\lceil (1+C_d)(1+n)/\log2\rceil$.
The complex tail is bounded by one on the half disk.
The cosine coefficients of the polynomial on the real
half interval are bounded by $2(E_N+1)$.

To estimate its value at complex $w=2\lambda/r$,
the polynomial of $\cos(jt)$ in $\cos t$ equals
$$
     \frac{(w+\sqrt{w^2-1})^j+(w-\sqrt{w^2-1})^j}{2}
$$
at $w$. Indeed both expressions satisfy the same
second order recurrence with initial values $1,w$.
The two bases have modulus at most
$|w|+\sqrt{1+|w|^2}\le \exp(|w|)$, by integrating
the logarithmic derivative $1/\sqrt{1+x^2}$ from
zero. For $|w|\le1/p$ each mode through $p$ thus
costs at most $e$. The entire entry is bounded by
$1+2e(p+1)(E_N+1)$. This is still in the same
class $E_N$. Decrease $c_d$ so that (1) lies in
this smaller disk. This step avoids an exponential
in the number of current matrices.

By [Fit (4)](fit.md), the ratio $b_n(\lambda)/b_n(0)$
and its reciprocal have bounded modulus on (1).
Consequently $|U|=|av/b_n(\lambda)|\le C(1+n)|v|$.
Reduce $c_d$ further to stay inside the fixed normalized
radius of Ward §1. That proof of the radius works for
complex displacements since [Division (2)](division.md)
holds with modulus, and the upper bound of
[Ball (4)](../overlap_charged_ball_dec25.md) uses the
absolute sums on the uniform complex domain of
[Refit §1](../overlap_charged_refit_dec25.md).
Both the pure mass scalar and the unmarked scalar
are removed first. On this smaller disk the absolute
lower bound for the compensated vacuum in the original
prescription is $e^{-C V_0}/4$ with $V_0$ the number
of original terminal sites. Each separated pair has
bounded normalized reference evaluation by the same
argument. Use the two complex $B_n$ bounds just
proved and the external factor $1-m$ to get (1).
This does not use positivity at a complex mass
or a complex gauge coefficient.

## 2. A common determinant margin

Increase $E_N$ in (1) to include the two inverse
determinant margins at $(0,0)$ furnished by
[Ward §6](../../mass_gap_d01_vanishing_sea_mass_20261229/ward.md) with [Weight §3](weight.md).
For each physical determinant polynomial
$\bar P,\bar\delta$ of [Ward §2](ward.md), (1)
gives a bound $2E_N^2$. Use the radius
$$
                 R_*=\frac{R}{16E_N^3}.                            \tag{2}
$$
For a point in the closed bidisk of radius $R_*$
expand on the complex line from the origin with
direction of maximum norm one. Summing the nonconstant
terms gives at most $4E_N^2 R_*/R=1/(4E_N)$.
Also $\bar P(0,\lambda)=0$ for every complex
displacement in (1), by the finite identity at
mass zero and analytic continuation. At fixed
displacement, expansion in $v$ alone therefore gives
$$
 \begin{aligned}
 |\bar\delta(m,\lambda)|&\ge 3/(4E_N),\\
 |\bar P(m,\lambda)|&\le 4 E_N^2 |v|/R,\\
 |\mathfrak m/a|&\le 8 E_N^3 |v|/R .                               \tag{3}
 \end{aligned}
$$
Here the lattice determinant has the additional
factor $a^{15}$ and the numerator $a^{16}$.

On the plateau $n-kN$ is constant and $E_N$ admits
every positive power in the exponent. By taking
$\epsilon<\theta/2$ in its bound we get
$$
      \frac{\rho+C(1+n)^2\rho^2}{R_*}\longrightarrow0.               \tag{4}
$$
Thus **the entire real interval** $0\le m/a\le\rho$
and its fitted displacements lie inside one quarter
of (2) on the retained tail. The same assertion
holds for unshifted gauge coupling by putting
$\lambda=0$. These are two applications of one
domain, not a combination of laws. No lower bound
on the difference between a zero and a nearby pole
from finite-regulator nonidentity alone is used.
Equation (4) applies also to the complex refit
for $|v|\le\rho$ by the disk argument in Fit §2
with the modulus of the largest prescribed mass
in the radii.

## 3. Complete finite responses on the actual domain

To pass to **bare** inverse coupling use
[Trajectory (6)](../overlap_occupied_trajectory_dec24.md).
At any point inside the quarter bidisk just specified,
a complex change of the bare inverse coupling of size
at most $R_*/4$ is realized by a displacement change
of size at most $R_*/2$. Indeed subtract the error
from unit response and iterate, with image bounded
by $R_*/4+R_*/(2\cdot399)$ and contraction $1/399$.
A simultaneous bare mass change of size at most
$aR_*/4$ is allowed. These disks stay within (3).
For example, on that neighborhood the mixing coefficient
obtained by solving the two rows is bounded in modulus by
$4E_N^3$, since it is a difference of products of barred
entries divided by $\bar\delta$. For any bounded analytic
coefficient on the neighborhood, derivatives of orders
$i,j$ in bare coupling and mass cost in addition
$i!j!(4/R_*)^i(4/(aR_*))^j$ by the two Cauchy formulas.

For completeness let $V_n=(d/a)^4$ be the number of
microscopic sites. With the hats of
[Fitted §2](../overlap_fitted_calibration_dec25.md),
$$
       |\widehat Z|\ge \exp(-C_d(1+n)V_n).
$$
Indeed the bound after the pure mass and unmarked
extractions was proved in §1. Restore the unmarked
scalar using [Reset (1), (7)](../overlap_occupied_reset_dec24.md):
the bare term after removing $6\beta_{\rm bare}V_n$
is $6V_n\log w(1)$ for the original collar $w$.
The later absolute costs are bounded by
$C\sum_{\substack{0\le j<n\\\mathrm{original\ levels}}}
 (1+\log x^1_{j+1})V_j\le C(1+n)V_n$.
The restored pure mass exponent costs at most
$C\sum_{\substack{0\le j<n\\\mathrm{original\ levels}}}V_j$
by [Ball (2)](../overlap_charged_ball_dec25.md).
Use $|e^w|\ge e^{-|w|}$ on each exponent.
Consequently each ordered $2k$-row coefficient in
original normalized units on the prescribed disks
is bounded by
$$
 e^{C_d(1+n)V_n}\,2^{6V_n-k}
       \|\text{multiplier}\|_\infty
       \prod_{\substack{1\le j\le 2k\\\mathrm{rows}}}
                                \|\text{row}_j\|_\infty             \tag{5}
$$
by the complementary Pfaffian bound of Fitted §2.
Here $k\le6V_n$, the row norms are counting-space
Euclidean norms uniform on the integration domain,
and $\operatorname{Re}\beta_{\rm bare}>0$, $|m|<1/2$
after the same delay. Larger exterior degrees vanish.
Use sums of the bounds for all ordered terms and
include the full contact polynomial. For varying
rows and multipliers take their bounds on the
neighborhood when analytic, or the actual product
rule where only the indicated derivatives exist.

This deliberately large finite bound controls the
domain of the finite responses. The margin and
residual (3) have their own estimates. In particular
(5) is **never** multiplied by $\rho$ to infer the
physical mass limit or used as a bound uniform in
the cutoff for the physical hierarchy. Those uses
require the compensated estimates in §§1–2 and
[Selection](selection.md).
