# Actual curved compact mixed regions and their pair separation

**24 November 2026. Author: GPT-6 Astra Pro, compact-complement agent.
Operator: Li Botao. Task: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).**

This extends the nonlinear compact scalar normalization and the actual
two-rough-region estimate to the proved intrinsic curved coarse-field
domain. The exact stationary field, all retained holonomies, complete
fine Pfaffian, and every compact fine configuration remain. It is a
first-step theorem, uniform in the fixed coarse field. It is not yet
an all-order marked logarithm or an interacting-scale induction.

## 1. Declared actual domain and the complete positive cut family

Use the stationary field \(U_*\), curvature restriction (13), and
positive compensated atoms in
[shifted_compact_coercivity.md](../curved/shifted_compact_coercivity.md).
Use the original stationary theorem's coupling conditions and all
conditions (6) of
[curved_good_covariance.md](../quartic/curved_good_covariance.md).
Explicitly, in addition to those stationary hypotheses,

\[
\begin{split}
&\sup_{\bar p}\|1-\bar U_{\bar p}\|\le\delta,\qquad
\delta\le\min\left\{\delta_*,
\frac1{1920BF},
\frac1{3408\pi^2(112000000001152BF+144)}\right\},\\
&0<g\le1/81,\qquad
28\cdot10^7\cdot1920^3g^{7/8}\le1/27264,\qquad
g^2A_2\le1/27264,\qquad
g^2(124416)^2\le1/13632 .
\end{split}                                                   \tag{1}
\]

Here \(B,F,\delta_*\) retain their stationary-theorem definitions,
and \(A_2\) is the complete fine-Pfaffian Hessian constant. These
conditions contain a positive interval of couplings and positive
curvature radius, independently of volume.

Every integration coordinate is
\[
U_e=U_{*,e}\exp(i v_e\cdot\sigma/2),\qquad
v_e=g\phi_e,\qquad |\phi_e|\le g^{-1/8}
                     \quad\hbox{on GOOD}.                    \tag{2}
\]
The complete compact coordinate domain is \(|v_e|\le2\pi\).
The action's exact value at \(U_*\) and the original kernel constants
are retained. They cancel only in ratios of the same integrals.

The centered actual gauge action is the exact positive compensated
sum. Retain its on-site term
\(\|1-\exp(i v_e\cdot\sigma/2)\|^2/3408\) at every link.
Every permitted cut and interpolation has vacuum Hessian between
\(1/6816\) and 25. The actual nonlinear good measure, with the
full regional or full fine Pfaffian and the Haar Jacobian, has

\[
c_*=\frac1{13632},\qquad \alpha_*=\frac1{13959168000}           \tag{3}
\]
as its Hessian gap and weighted covariance exponent. The coefficient
of its full covariance estimate is \(27264\).

## 2. Nonlinear cut normalization without setting the mean to zero

For any whole-cell bad set \(D\), let \(G=D^c\) and \(J\) be its
one-cell collar. Keep all good atoms and the bad on-site term, then
restore every other positive atom with one parameter \(t\in[0,1]\).
Let \(T_*\ge0\) be their complete sum. Its support is inside \(J\).
The entire fine Pfaffian remains in the common good integral at
every \(t\).

Each complete gauge atom and the Haar logarithm have zero gradient
at \(\phi=0\). For every scalar fine logarithm direction, the exact
fine-Pfaffian derivative has magnitude at most
\[
\frac12\cdot24\cdot4\cdot2592=124416.
\]
The force in the scaled potential is therefore at most
\(124416g\) in each scalar coordinate. The weighted commutator
bound follows from (3), also for weights in coarse-cell Manhattan
distance: that distance between assigned cells is no larger than
the fine-anchor Manhattan distance.

Apply [weighted_radial_moment.md](../curved/weighted_radial_moment.md)
with the same physical product balls. Define only for displaying
the geometric constant
\[
S_*=\left(\frac{1+e^{-\alpha_*}}{1-e^{-\alpha_*}}\right)^4.
\]
Under (1), its exact radial integration by parts gives
\[
\mathbb E_t\sum_{e\ {\rm in}\ J}|\phi_e|^2
       \le5856\cdot13632\,S_*\,|J|.                          \tag{4}
\]

The vacuum Hessian of \(T_*\) is positive semidefinite and bounded
above by 25. Its complete nonlinear Hessian variation is at most
\(1/27264\), by the curved coefficient budget. Thus
\[
0\le T_*(g\phi)/g^2\le13\sum_{e\ {\rm in}\ J}|\phi_e|^2.
\]
Integrate the exact derivative of the logarithm of the common good
partition. With
\[
M_*=1037776896\,S_*,
\qquad 1037776896=13\cdot5856\cdot13632,
\]
the actual nonlinear ratio obeys
\[
1\le Z_0/Z_{\rm GOOD}\le e^{M_*|J|}.                         \tag{5}
\]

No color-invariance or zero-mean assumption enters (4)–(5).
The regional fine-Pfaffian interface, now normalized at the actual
fixed \(U_*\), still lies between \(25920^{-972|J|}\) and
\(25920^{972|J|}\). Hence
\[
\boxed{
25920^{-972|J|}
\le \frac{Z_G^{\rm cut}Z_D^{\rm site}}{Z_{\rm GOOD}}
\le e^{(M_*+972\log25920)|J|}.}                              \tag{6}
\]
These are the same nonlinear integrals, including every Haar and
fine determinant factor. No exterior-volume estimate has been used.

## 3. Exact compact suppression about the actual stationary center

Let \(M_D\) be the full integral where each cell of \(D\) contains
at least one \(|v_e|>g^{7/8}\), while every other cell is good.
The fine-Pfaffian scalar factor in every integral is normalized
at \(U_*\), not at a flat reference.

The on-site denominator \(Z_D^{\rm site}\) has a useful explicit
lower bound. Integrate each \(\phi_e\) over \([-1,1]^3\).
The on-site action is at most \(|\phi_e|^2/13632\). The complete
regional log-Pfaffian changes by a linear term bounded by
\(124416g\sum_a|\phi_e^a|\) and a quadratic term bounded by
\(g^2A_2|\phi_e|^2/2\). Conditions (1) give \(124416g\le1\).
The cube's adverse total exponent per link is therefore at most
\[
3+\frac3{13632}+\frac3{2\cdot27264}
       =3+\frac5{18176}.
\]
The Haar lower bound on the cube is unchanged, so
\[
Z_D^{\rm site}\ge
\left[\frac{2g^3}{\pi^4}e^{-3-5/18176}\right]^{244|D|}.       \tag{7}
\]

For the full compact bad numerator, the retained on-site confinement
is at least \(\sum_e|v_e|^2/(3408\pi^2g^2)\). Half of it pays
at least \(g^{-1/4}/(6816\pi^2)\) per bad cell. The other half
has the exact Gaussian integral
\[
\frac1{16\pi^2}\int_{\mathbb R^3}
       e^{-|v|^2/(6816\pi^2g^2)}d^3v
=1704\sqrt{426}\,\pi^{5/2}g^3.
\]
Introduce the explicit ratio of this value to the cube constant,
\[
B_*=852\sqrt{426}\,\pi^{13/2}e^{3+5/18176}.                  \tag{8}
\]
Applying the complete fine-Pfaffian interface twice, exactly as in
the nonlinear identity-background proof, gives
\[
\boxed{
\frac{M_D}{Z_{\rm GOOD}}
\le\exp\left\{|D|\left[
-\frac{g^{-1/4}}{6816\pi^2}
+81M_*+157950\log25920+244\log B_*
\right]\right\}.}                                          \tag{9}
\]
All \(g^{732|D|}\) factors cancel. The estimate is uniform in the
curved coarse field satisfying (1), including its arbitrary
holonomies. It integrates the entire compact bad domain.

## 4. The same common-exterior pair argument on curved fields

Take the same separated \(D_1,D_2,J_1,J_2\) as in
[two_rough_region_bridge.md](two_rough_region_bridge.md).
All interfaces in that proof are now normalized at the fixed
stationary configuration. Its exact four-partition identity and
two-copy covariance identity are unchanged. Every hopping interpolation
retains the same fine gap \(2592\), so its complete interface bound
and the exponent \(\lambda=(512\cdot2592)^{-1}\) also remain unchanged.

The derivative estimate for the curved positive scalar insertion may
use \(2\cdot10^6/g\) in place of \(10^6/g\). Here is a direct
global check, rather than an inference from a small chart norm.
The original positive comparison atoms have the old all-compact
one-link derivative budget below \(10^6\); unitary background
conjugations do not alter it.
The new error atoms are the difference between the actual shifted
local action and the comparison, with each linear term subtracted.
The absolute one-link derivative sum of either full local action is
at most \(6\cdot2+8\cdot12=108\). In the split into a shifted
relative plaquette, its curvature error, and the shifted kernel
error, the three contributions before local linear subtraction
are bounded by 24, 24, and 192. Subtracting each local gradient
doubles their sum, giving at most 480.
The positive quadratic compensation and the subtracted on-site
quadratic together have one-link derivative at most
\(8\pi/(3408\pi^2)<1\) on the entire principal ball.
Consequently the total derivative budget is below
\(10^6+481<2\cdot10^6\).

Set
\[
\begin{split}
C_{*,g}&=\frac{2\cdot10^6}{g}
 +g e^{2\lambda}(48\cdot2592+6144\cdot2592^2),\\
K_{*,{\rm cov}}&=27264\cdot324^2
       \left(\frac{1+e^{-\lambda}}{1-e^{-\lambda}}\right)^8,\\
K_{*,{\rm pair}}(g)&=
 4K_{*,{\rm cov}}C_{*,g}^2\,81^2
 +8(497664\cdot2592^2)\,81 .
\end{split}                                                 \tag{10}
\]
The complete one-link derivative of each restored insertion has the
same two-inverse decay as in the flat proof and the constant
\(C_{*,g}\). Its good bound is \(25920^{972|J_i|}\), and its
bad bound is this same factor times
\[
\left[25920^{486}B_*^{244}
           e^{-g^{-1/4}/(6816\pi^2)}\right]^{|D_i|}.
\]

Substitute (3), (6), (8), and (10) into the exact four-partition
calculation. Every step of its fine-Pfaffian restoration retains
the actual bad integration variables. The resulting explicit form is
\[
\boxed{
\left|\frac{M_{D_1\cup D_2}}{Z_{\rm GOOD}}
       -\frac{M_{D_1}M_{D_2}}{Z_{\rm GOOD}^2}\right|
\le p_{*,{\rm pair}}(g)^{|D_1|+|D_2|}
 e^{-\operatorname{dist}(J_1,J_2)/27918336000},}              \tag{11}
\]
where
\[
\boxed{
p_{*,{\rm pair}}(g)=\exp\left[
-\frac{g^{-1/4}}{6816\pi^2}
+162M_*+472878\log25920+244\log B_*
+1+\frac12\log K_{*,{\rm pair}}(g)\right].}                  \tag{12}
\]
This explicit per-cell weight tends to zero as \(g\) decreases to
zero. If a particular smallness threshold is needed, (12) supplies
an additional numerical coupling condition; it is not inferred
from (1) alone.

## 5. Scope of the actual extension

Equations (9) and (11) hold after the nonlinear gauge integration on
the actual curved shifted domains. They remove the identity-coarse
restriction from the scalar mixed-region and pair estimates.
The full positive fine Pfaffian, every compact rough field, the
action at the true stationary center, and its compatible coarse
domain remain in the same normalized calculation.

The result is uniform at fixed real coarse fields. Taking analytic
coarse/source coefficients must also retain the complete connected
coarse dependence of the stationary field and the boundary reference
polynomial. The extraction packet supplies deterministic marked
boundary norms, but an all-order normalized connected integration
is still needed. The first-step comparison is not transferred to
unknown interacting outputs at later steps.
