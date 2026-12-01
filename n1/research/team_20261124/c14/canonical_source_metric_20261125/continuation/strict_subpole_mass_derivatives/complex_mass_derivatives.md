# Complete signed mass derivatives in the strict subpole Wilson interval

24 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, delegated agent
`/root/quartic_reference_review`.
Task `C14-wilson`, Issue [14](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/14),
[PR80](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/80)
bounded physical mass-interface continuation, Wilson–Majorana route.
Issue [104](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/104)
owns the separate relative-conditioning problem and is a receiving interface.
Canonical input `510b290145227725715cff8cd36b0842652beb48`.
This proof requires a separately attributed AI review.

The new result is a complex-mass extension of the complete separated-source
bound, followed by bounds for every mass derivative. The original physical
thermal denominator is retained. The source-independent zero-free
neighborhood is imported from the already proved local mass-source theorem;
the new step controls the complete source numerator on its complex circles,
including the exceptional gauge fields.

## 1. Exact inputs and domain

Use the original compact SU(2) Wilson gauge action and its full adjoint
Majorana field. Spatial spinors are periodic and temporal spinors
antiperiodic. All original gauge links, temporal holonomies, topological
sectors and twelve Majorana generators per site remain integrated.
The canonical dimensionless bare mass varies with all other parameters
and measures fixed:

\[
D_{m+z}=D_m+zI,\qquad
S_f(m+z)-S_f(m)
=\frac z2\sum_y\lambda(y)^TC\lambda(y).
\tag{1}
\]

Here \(z\) is the complex uniform scalar mass shift. The charge matrix
\(C\) is the original local unitary skew charge form; it is not a newly
chosen fermionic sector. The distinction between this matrix and the
positive numerical constant \(C\) in the imported tail estimate is the
same as in the source proof.

The following exact inputs are used.

- [PR53 signed subpole estimate](input/critical_mass_subpole_signed_chessboard.md),
  commit `548321c0d44bf166c895ad11d69bf25978425a54`,
  blob `f2f17d338387bba7ef075c905fcffe116fae9151`, and its
  [separate review](input/critical_mass_subpole_signed_chessboard_review.md).
- [PR53 separated-source argument](input/critical_mass_subpole_separated_sources.md),
  the same commit, blob `d062cb9aca38896c799c9aab7014fcb0ee2d4127`,
  and its [separate review](input/critical_mass_subpole_separated_sources_review.md).
- [PR93 complete local mass polynomial](input/pr93_local_mass_sources.md),
  equations (13)–(16) and (21), commit
  `0990c20ef270141628cdc9ca697c9189cbf3075d`,
  blob `e6b20fe67c6b3eb77cd533cd5a42bbae62d88544`,
  and its [separate review](input/pr93_mass_source_scope_review.md).

Write \(V=N^4\) and \(\beta=4\log N/K\), with fixed \(K>0\).
The coefficient \(b_{\rm pole}\) has its exact meaning in PR53.
Fix \(0<b<b_{\rm pole}\), and consider
\(-b/\beta\le m\le0\). Restrict the periods to the source theorem's
regular tilings: \(L\) divides \(N\), \(N/L\) is even, and
\(\sqrt\beta\le L\le2\sqrt\beta\). All statements below are uniform
over that entire mass interval.

Choose the constants \(c,C>0\) from the signed subpole input, reducing
\(c\) if necessary so that \(c\le1\). Let \(G\) be its common unmarked
gauge event. It is independent of the real mass throughout the interval.
For every sufficiently large eligible \(N\), the input gives

\[
\begin{gathered}
Z_m>0,\qquad P_m(U)>0,\qquad
\|D_m(U)^{-1}\|\le\beta/c\quad(U\in G),\\
\frac1{Z_m}\int e^{-\beta E}
 \max_{0\le k\le6V}(c/\beta)^kF_k(m,U)\,dU
 \le1+Ce^{-c\beta^2},\\
\frac1{Z_m}\int_{G^c}e^{-\beta E}
 \max_{0\le k\le6V}(c/\beta)^kF_k(m,U)\,dU
 \le Ce^{-c\beta^2}.
\end{gathered}
\tag{2}
\]

Here \(P_m\) is the original oriented Pfaffian, \(Z_m\) its original
signed gauge integral, and \(F_k\) is the original undivided complementary
comass: it bounds every degree-\(2k\) source coefficient for unit
Euclidean source rows. In particular \(F_0=|P_m|\).
All norms act on the full original spinor, color and position space.

In addition to the input theorem's threshold, impose the explicit
eventual conditions

\[
\beta\ge\max\{1,2b\},\qquad
Ce^{-c\beta^2}\le1,\qquad
V\ge\frac{\beta}{12c}.
\tag{3}
\]

Thus \(1/2\le1+m\le1\). The constants \(c,C\) and the input threshold
are inherited from the strict subpole theorem. This note does not
supply new numerical values for those constants or assert any uniformity
as \(b\uparrow b_{\rm pole}\).

The zero-free input uses the original physical thermal seam. Although
the comass input (2) holds for all sixteen spin seams, the conclusions
below are stated only for this physical thermal theory.

## 2. The original zero-free mass disk

For all real \(m>-1\), the complete PR93 mass polynomial gives

\[
\sum_{\ell=0}^{6V}\rho^\ell
 \left|[z^\ell]\frac{Z_{m+z}}{Z_m}\right|
\le \left(1+\frac{\rho}{1+m}\right)^{6V}.
\tag{4}
\]

Here \(\rho\) is a nonnegative mass-circle radius. The power \(6V\)
counts all original mass pairs. It includes the fully saturated
coefficient, and is independent of \(\beta\).

For \(|z|\le(1+m)/(48V)\), subtracting the constant term in (4) yields

\[
\left|\frac{Z_{m+z}}{Z_m}-1\right|
\le\left(1+\frac1{48V}\right)^{6V}-1
\le e^{1/8}-1
<\frac17.
\tag{5}
\]

The last strict inequality follows by comparing the exponential series
with the geometric series:
\(e^{1/8}<\sum_{\ell\ge0}(1/8)^\ell=8/7\).
Consequently

\[
|Z_{m+z}|\ge\frac67 Z_m,\qquad
\left|\frac{Z_m}{Z_{m+z}}\right|\le\frac76
\quad\left(|z|\le\frac{1+m}{48V}\right).
\tag{6}
\]

Equations (4)–(6) concern the actual integrated partition. They do not
assert that every background Pfaffian is nonzero. No restriction on a
joint spacetime gauge spectator is needed here because only the vacuum
mass polynomial is imported from PR93.

## 3. Complete source numerator on a complex circle

Take two clusters containing odd numbers of original gluino rows,
\(2k\) rows in total, with \(1\le k\le6V\). Their supports have periodic
graph distance at least \(d\). The rows \(F_j\) have Euclidean norm at
most one and are independent of the mass being differentiated. They may
depend on the full gauge history with uniform support and norm bounds.
Multiply their original ordered product by any bounded measurable
joint spacetime gauge spectator \(O\), with \(|O|\le1\), also independent
of that mass. Every intracluster contact is retained.

Fix \(0<\rho\le(1+m)/(48V)\) and \(|z|\le\rho\).
On the same event \(G\), (3) gives \(|z|\le c/(4\beta)\).
For a periodic one-Lipschitz site function \(f\), the original eight
unit-norm Wilson hops satisfy

\[
\left\|e^{sf}D_me^{-sf}-D_m\right\|\le8(e^s-1),
\qquad
s=\log\left(1+\frac{c}{32\beta}\right).
\tag{7}
\]

The exponential weight is scalar in the full spinor and color space.
It changes no original physical mode. The hopping perturbation in (7)
costs \(c/(4\beta)\); the additional complex mass costs at most
\(c/(4\beta)\). Their sum, multiplied by \(\|D_m^{-1}\|\), is at most
\(1/2\). The full inverse series therefore proves

\[
\left\|e^{sf}(D_m+zI)^{-1}e^{-sf}\right\|
\le\frac{2\beta}{c}.
\tag{8}
\]

Take \(f\) to be periodic distance to the second support, truncated at
\(d\). The complete cross-cluster covariance then has norm at most
\((2\beta/c)e^{-sd}\); every covariance has norm at most \(2\beta/c\).
The local unitary charge matrix preserves these bounds.
Every Wick matching has a cross-cluster pair because both clusters have
odd cardinality. There are exactly
\((2k-1)!!=(2k)!/(2^k k!)\) full matchings.

On \(G\), the original matrix is invertible, so the determinant identity
for the Pfaffian gives

\[
\left|\frac{P_{m+z}(U)}{P_m(U)}\right|^2
=\left|\det(I+zD_m(U)^{-1})\right|
\le(1+\rho\beta/c)^{12V}.
\tag{9}
\]

This bounds its modulus by \(\exp(6V\rho\beta/c)\). It does not choose a
complex Pfaffian sign. Since (2)–(3) give
\(\int_Ge^{-\beta E}P_m\,dU/Z_m\le2\), the absolute good-event numerator,
divided by \(Z_m\), is at most

\[
2^{k+1}(2k-1)!!
 \left(\frac{\beta}{c}\right)^k
 e^{6V\rho\beta/c}
 e^{-d\log(1+c/(32\beta))}.
\tag{10}
\]

On \(G^c\), expand the complete original mass exponential before any
fermion integration. The full charge form has \(6V\) unit skew pairs.
The coefficient of its \(\ell\)-th exterior power divided by \(\ell!\)
has a sum-of-decomposable-forms norm at most \(\binom{6V}{\ell}\).
Indeed an invertible unitary congruence of the complete charge form
has \(6V\) unit skew pairs, and an exterior product uses each pair at
most once. This is a norm calculation on the full charge form; no
spinor component or fermionic degree is discarded.

The triangle inequality for the original complementary comass yields,
at every gauge field including exact Majorana kernels,

\[
\begin{aligned}
&\left|\int D\lambda\,e^{-S_f(m+z)}
          O\prod_{j=1}^{2k}{}^{\rm ordered}(F_j\lambda)\right|\\
&\hspace{8mm}\le
 \sum_{\ell=0}^{6V-k}
 \binom{6V}{\ell}|z|^\ell F_{k+\ell}(m,U).
\end{aligned}
\tag{11}
\]

The bound uses \(\binom{6V}{\ell}\), not a reduced pair count depending
on \(k\): arbitrary source rows need not align with the mass pairs.
Repeated contacts vanish or contribute according to the exact
Grassmann product. Equation (11) does not divide by \(P_m\) or
\(P_{m+z}\).

Integrating (11) on \(G^c\) and applying the single maximum in (2)
controls all mass degrees at once:

\[
\begin{aligned}
&\frac1{Z_m}\int_{G^c}e^{-\beta E}
 \left|\int D\lambda\,e^{-S_f(m+z)}
        O\prod_{j=1}^{2k}{}^{\rm ordered}(F_j\lambda)\right|dU\\
&\quad\le
\left(\frac{\beta}{c}\right)^k
 (1+\rho\beta/c)^{6V}Ce^{-c\beta^2}\\
&\quad\le
\left(\frac{\beta}{c}\right)^k
 e^{6V\rho\beta/c}Ce^{-c\beta^2}.
\end{aligned}
\tag{12}
\]

The event \(G\) is held fixed on the entire complex disk; no
complex-mass-dependent marking or differentiating of an event is used.
Equations (10) and (12) bound the complete numerator, and (6) divides
it by the actual complex partition. Thus

\[
\boxed{
\begin{aligned}
\left|\left\langle
O\prod_{j=1}^{2k}{}^{\rm ordered}(F_j\lambda)
\right\rangle_{m+z}\right|
\le{}&
\frac76\left(\frac{\beta}{c}\right)^k
e^{6V\rho\beta/c}\\
&\times\left[
2^{k+1}(2k-1)!!\,e^{-d\log(1+c/(32\beta))}
+Ce^{-c\beta^2}\right].
\end{aligned}}
\tag{13}
\]

This is the needed complex-circle estimate. A real-axis decay bound
alone would not justify the next step.

## 4. Every mass derivative, including all normalization contacts

The numerator is a polynomial in \(m+z\), and (6) makes the normalized
quantity analytic on an open neighborhood of the closed circle.
For every integer derivative order \(r\ge0\), Cauchy's formula gives

\[
\boxed{
\begin{aligned}
\left|\partial_m^r\left\langle
O\prod_{j=1}^{2k}{}^{\rm ordered}(F_j\lambda)
\right\rangle_m\right|
\le{}&
\frac{7r!}{6}\rho^{-r}
\left(\frac{\beta}{c}\right)^k
e^{6V\rho\beta/c}\\
&\times\left[
2^{k+1}(2k-1)!!\,e^{-d\log(1+c/(32\beta))}
+Ce^{-c\beta^2}\right],
\\[-1mm]
&\hspace{-2mm}0<\rho\le\frac{1+m}{48V}.
\end{aligned}}
\tag{14}
\]

At the full radius the mass-dependent multiplier in (14) is exactly
bounded by

\[
\frac{7r!}{6}
 \left(\frac{48V}{1+m}\right)^r
 \exp\left(\frac{(1+m)\beta}{8c}\right).
\tag{15}
\]

For every \(r\ge1\), a stronger fixed-order estimate follows when
\(\beta(1+m)\ge8rc\). Choose
\(\rho=rc/(6V\beta)\), which is then within the same zero-free disk.
The multiplier becomes

\[
\frac{7r!}{6}\rho^{-r}e^{6V\rho\beta/c}
=\frac{7r!}{6}
 \left(\frac{6eV\beta}{rc}\right)^r.
\tag{16}
\]

This is the minimum of \(\rho^{-r}e^{6V\rho\beta/c}\) over positive
radii whenever that unconstrained minimum lies in the permitted disk.
For a fixed derivative order, the stronger radius is available
uniformly over the real interval once \(\beta\ge16rc\).
The larger neighborhood (5) itself has no factor of \(\beta\) in its
denominator.

The corresponding **unnormalized** mass derivative divided by the
real partition \(Z_m\) satisfies (14)–(16) with the factor \(7/6\)
removed. Its exact contact identity is

\[
\begin{aligned}
&\frac1{Z_m}\partial_m^r
 \int dU\,D\lambda\,e^{-\beta E-S_f(m)}
        O\prod_{j=1}^{2k}{}^{\rm ordered}(F_j\lambda)\\
&\quad=
\frac{(-1)^r}{Z_m}
 \int dU\,D\lambda\,e^{-\beta E-S_f(m)}
        O\prod_{j=1}^{2k}{}^{\rm ordered}(F_j\lambda)
 \left(\frac12\sum_y\lambda(y)^TC\lambda(y)\right)^r .
\end{aligned}
\tag{17}
\]

The derivative on the first line acts only on the integral.
All coincident mass insertions, vacuum factors and exact saturation
are present. The unnormalized integral has degree at most \(6V-k\);
hence (17) is exactly zero for \(r>6V-k\).
The normalized quantity is a rational analytic function, and its
higher derivatives need not vanish.

For the first normalized derivative the complete identity is

\[
\begin{aligned}
\partial_m\left\langle
O\prod_{j=1}^{2k}{}^{\rm ordered}(F_j\lambda)\right\rangle_m
={}&-\left\langle
O\prod_{j=1}^{2k}{}^{\rm ordered}(F_j\lambda)
 \frac12\sum_y\lambda(y)^TC\lambda(y)\right\rangle_m\\
&+\left\langle
O\prod_{j=1}^{2k}{}^{\rm ordered}(F_j\lambda)\right\rangle_m
 \left\langle\frac12\sum_y\lambda(y)^TC\lambda(y)\right\rangle_m .
\end{aligned}
\tag{18}
\]

All further normalization contacts follow by differentiating this
same finite polynomial quotient. Equation (14) controls their complete
sum, without dropping any disconnected normalization term.
A source with explicit mass-dependent coefficients requires the
ordinary full product rule in addition to (14).

## 5. Refining-family decay and the physical Ward interface

For \(\beta\ge1\) and \(0<c\le1\),

\[
\log\left(1+\frac{c}{32\beta}\right)
\ge\frac{c}{32\beta+c}
\ge\frac{c}{33\beta}.
\tag{19}
\]

Let the cluster separation obey \(d\ge\tau N\), with fixed \(\tau>0\).
Substituting \(V=N^4\), \(\beta=4\log N/K\) into (14) and (16) gives,
for every fixed \(r\ge1\) and all the stated eventual conditions,

\[
\begin{aligned}
\left|\partial_m^r\left\langle
O\prod_{j=1}^{2k}{}^{\rm ordered}(F_j\lambda)
\right\rangle_m\right|
\le{}&
\frac{7r!}{6}
\left(\frac{24eN^4\log N}{rcK}\right)^r
\left(\frac{4\log N}{cK}\right)^k\\
&\times\left[
2^{k+1}(2k-1)!!
 \exp\left(-\frac{c\tau K N}{132\log N}\right)
+C\exp\left(-\frac{16c(\log N)^2}{K^2}\right)\right].
\end{aligned}
\tag{20}
\]

For \(r=0\), take \(\rho\downarrow0\) in (14), omitting the
\(r\)-dependent factor in (20). For each fixed \(r,k\), the right side
times any fixed power of \(N\) tends to zero. Indeed the two logarithms
have respectively a negative term \( -c\tau K N/(132\log N)\) and
\(-16c(\log N)^2/K^2\), whereas all positive terms from a fixed
polynomial source budget and (20) grow at most linearly in \(\log N\)
plus a fixed multiple of \(\log\log N\).

A finite or growing sum of original terms costs exactly the sum of
their absolute coefficient budgets times the products of their row
norms. Thus (20) also holds after all the prescribed clover sums,
compact gauge factors, original coupling factors and engineering
normalizations, when that complete budget grows at most polynomially
in \(N\) and \(\log N\). No reduction of a source's spinor content is
used.

In particular the original PR75 separated Ward amplitudes \(s_i\),
\(\tau_i\), \(c_i\), and \(b_i\) have this conclusion whenever each
is retained as its complete original polynomial. The Wilson defect
\(B_0\) includes both its linear and cubic gluino parts. Its product
with the odd probe contains respectively two and four original rows,
so the two parts use \(k=1\) and \(k=2\); the cubic part is not replaced
by a bilinear approximation. Fixed time offsets preserve a separation
of order \(N\). Every fixed mass derivative of these complete amplitudes,
and of their fixed-degree determinant combinations, therefore has the
same faster-than-every-inverse-power conclusion in this strict
subpole interval.

For the [exact PR101 residual identity](input/pr101_ward_residual_and_conditioning.md),
hold \(A\) and \(\widehat\mu\) at their values at the real
differentiation center. The complete source
\([B_0-A\partial_0^cT_0-\widehat\mu\chi]_t\chi(0)\) is then
mass-independent for applying (14) and (17). Its center expectation
is zero in each of the two original scalar channels. Therefore its
first derivative has exactly the unnormalized mark in (17), with
no vacuum term from (18). The sharper factor without \(7/6\) applies
to that full marked residual. Its bound still carries the actual
coefficient budgets of \(A\) and \(\widehat\mu\); this note supplies
no uniform upper bound for those fitted coefficients.

The identity \(\partial_m\mathfrak m=1-R/\delta\) in PR101 still needs
a relative estimate on the complete residual \(R\) and a physical
nonzero determinant \(\delta\). Equations (14) and (20) are absolute
upper bounds. They provide no lower bound for \(|\delta|\), no sign
or bracket for the Ward mass, and no bound on the quotient when
numerator and determinant both vanish. The result remains strictly
below \(b_{\rm pole}\); it does not extend to a propagating critical
endpoint.

## 6. Scope and evidence

The new proof consists of (7)–(20), using the already established
physical zero-free bound (4)–(6). It holds for the complete original
signed functional with arbitrary bounded joint spacetime gauge
spectators. The restricted mixed-source transfer statement in PR93
is not promoted to such a spectator bound; the extra scope comes
from the original undivided all-degree comass estimate (2).

All inputs are archived byte-exact with their remote Git blob hashes
in `source_manifest.json`. No finite lattice or matrix replay is
used as a proof of the analytic estimates. The finite charge-form
count, eight-hop perturbation budget, mass-disk constants and Cauchy
optimization are displayed algebraically above and must be checked
by the separately attributed reviewer.

The retained open estimate is a cutoff-controlled nonzero physical
Ward determinant and a response or root bracket in the mass domain
required by B08. No B08, C14 or C15 milestone credit is claimed.
