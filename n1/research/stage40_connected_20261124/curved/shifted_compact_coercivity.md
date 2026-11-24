# Global compact coercivity about the actual curved stationary field

24 November 2026. Author: GPT-6 Astra Pro, root research agent.
Human operator: Li Botao. Wilson--Majorana route, task #27.

This proves a first-step compact estimate on an intrinsic curved coarse-field
domain. The actual normalized 81-path block, all 244 nonforest links per
cell, the entire Wilson action and arbitrary retained holonomies remain.
This note does not assert an interacting repeated-step induction.

The input conventions and constants are those of
[the averaged compact coercivity proof](../../stage40_20261124/compact/averaged_compact_coercivity.md),
[the positive decomposition](../../stage40_20261124/compact/positive_cut_decomposition.md),
and [the actual stationary mean](../../stage35_followup_20261124/kernel_normalization/curved_stationary_mean.md).
The latter's existing constants are denoted there by `B`, `F`, and
`delta_*`; its exact solution obeys
\(\|u_*\|_\infty\le2BF\delta\), where the supremum is over scalar
Pauli coordinates and every coarse plaquette is within \(\delta\) of
the identity in fundamental operator norm.

## 1. A positive centered comparison on every coarse background

Let \(E=E(\bar U)\) be the actual staircase reconstruction. For each
based fine plaquette, \(E_p\) is its ordered plaquette transport. Consider
the following complete comparison expression, with the original kernel
potential unchanged:

\[
 2\sum_p\|1-E_p^{-1}U_p\|^2+\sum_a V_{g,a}(\bar U,U).
 \tag{1}
\]

Every term is nonnegative and vanishes at \(U=E\). All plaquettes used
in the two certified noncommuting fillings have \(E_p=1\). This is
checked for every residual and averaged row in the original filling
certificate. Consequently exactly the same filling argument gives

\[
 \begin{split}
 \frac1{1704}\sum_e\|U_e-E_e\|^2
 &\le2\sum_p\|1-E_p^{-1}U_p\|^2+\sum_aV_{g,a}(\bar U,U),\\
 \frac1{1704\pi^2}\sum_e|v_e|^2
 &\le2\sum_p\|1-E_p^{-1}U_p\|^2+\sum_aV_{g,a}(\bar U,U)
 \le\frac{217}{18}\sum_e|v_e|^2,
 \quad U_e=E_e e^{iv_e^a\sigma^a/2},\quad |v_e|\le2\pi.
 \end{split} \tag{2}
\]

For the upper bound a relative plaquette is a four-factor product of
unitarily conjugated fine increments, and a relative averaged path has
three such factors after the exact forest change. The counts are therefore
the same \(12+1/18=217/18\) as on the identity fiber. No comparison of
global coarse link logarithms is made.

The full positive decomposition also transfers exactly to (1): replace
each plaquette squared distance there by \(\|1-E_p^{-1}U_p\|^2\).
Whenever a filling coefficient is nonzero its \(E_p\) is identity, so
the corresponding bracket is unchanged. All other plaquettes occur only
with their nonnegative remaining coefficient. This yields individually
nonnegative local atoms, each zero with zero first derivative at \(v=0\).

The difference from the actual Wilson action is the exact matrix identity

\[
 S_W(U)-S_W(E)-2\sum_p\|1-E_p^{-1}U_p\|^2
 =-2\sum_p\operatorname{Tr}
      [(E_p-1)(E_p^{-1}U_p-1)].
 \tag{3}
\]

In particular the curved vacuum action has not been dropped from a
normalized ratio.

## 2. Global control of the normalized kernel under a small center shift

Use the existing actual stationary field
\(U_{*,e}=E_e\exp(iu_{*,e}^a\sigma^a/2)\), and parametrize the entire
compact integral by

\[
 U_e=U_{*,e}\exp(iv_e^a\sigma^a/2),\qquad |v_e|\le2\pi.
 \tag{4}
\]

Multiplication by \(U_{*,e}\) preserves normalized Haar measure exactly.
The logarithm's principal boundary has Haar measure zero. All three real
coordinates and all original forest Haar variables remain.

For clarity in the following scalar estimate, write
\(\eta=\|u_*\|_\infty\) and \(t=\max_{e,a}|v_e^a|\) on the support
of one kernel. These are sizes of the already defined fields, not new
fields. When either size vanishes use its continuous limiting formula.
Insert two complex scalar parameters into that kernel by replacing every
fine increment by

\[
 \exp\!\left(iz\frac{u_{*,e}^a}{\eta}\frac{\sigma^a}{2}\right)
 \exp\!\left(iw\frac{v_e^a}{t}\frac{\sigma^a}{2}\right).
 \tag{5}
\]

Let \(f(z,w)\) denote this one original normalized kernel potential.
This auxiliary two-variable series retains its exact denominator. At
\(|z|,|w|\le1/960\), its complete absolute coefficient norm is at most

\[
 \frac{600}{480^2}+\frac{324000}{480^3}
       +\frac{5400}{16\cdot480^2}
 =\frac{43}{6144}<1,
 \qquad 0<g\le\frac14.
 \tag{6}
\]

Indeed every forest-gauge path in (5) has at most six increment
exponentials. Their total coefficient majorant is smaller than the
twenty-factor majorant used in the complete normalization proof; fixed
unitary coarse transports do not change it. That proof bounds the
determinant, its analytic square root, and the exact zero-free logarithm
of the Haar normalizer, not merely its numerator. Both first derivatives
of \(f\) vanish at \((0,0)\).

Subtract the value and the complete first derivative at the shifted center:

\[
 f(\eta,t)-f(\eta,0)-f(0,t)-t\,\partial_w f(\eta,0).
 \tag{7}
\]

Only coefficients with \(z\)-degree at least one and \(w\)-degree at
least two remain. Thus for \(\eta,t\le1/960\), the magnitude of (7)
is at most \(960^3\eta t^2\). This estimate uses every higher term.

For arbitrary real compact \(v\), no derivative of the normalizer near a
canceled arithmetic path average is needed. The full average changes by
at most \(3\sqrt3\eta/2\). The scalar quaternion pairing and its norm
are each Lipschitz with constant one, while
\(0\le(\log Z)'\le1\). Therefore

\[
 |f(\eta,t)-f(0,t)|\le12\sqrt3\eta.
 \tag{8}
\]

The same complete coefficient norm gives
\(|f(\eta,0)|\le960^2\eta^2\le960\eta\) and
\(|\partial_w f(\eta,0)|\le960^2\eta\). If \(t>1/960\), use
\(t\le2\pi\), \(\sqrt3<2\), and \(\pi<4\). Dividing the
resulting bound for (7) by \(t^2\) gives at most

\[
 \eta(24\cdot960^2+960^3+8\cdot960^4)
 =6795679334400\eta<7000000000000\eta.
 \tag{9}
\]

Combining both domains, the kernel's exact shifted remainder after local
linear subtraction is bounded by

\[
 7000000000000\|u_*\|_\infty
       \sum_{e\text{ in its support}}|v_e|^2.
 \tag{10}
\]

This includes \(M=0\) and its neighborhood. A global complex analyticity
radius independent of \(g\) has not been assumed there.

## 3. The complete atomwise error and stationary cancellation

For one relative plaquette, take the same scalar parameters as in (5).
Its third mixed derivative, once in \(z\) and twice in \(w\), has
magnitude at most \(96\sqrt3\): each directional generator has norm
at most \(\sqrt3/2\), the word has four links, and the Wilson trace
coefficient contributes four. Two integrations in \(w\) and one in
\(z\) bound its shifted remainder by
\(48\sqrt3\|u_*\|_\infty\sum_{e\in p}|v_e|^2\).

For the curvature expression (3), two derivatives in \(w\) have
magnitude at most \(48\delta\). Its value and first derivative
subtracted at the actual center therefore leave a remainder bounded by
\(24\delta\sum_{e\in p}|v_e|^2\). Each fine link is in six plaquettes.
Each fine scalar coordinate belongs to at most eight coarse-kernel
supports, as counted in the existing normalized-kernel derivative bound.
Consequently the sum of the local error constants at any fine link is at
most

\[
 56000000000576\|u_*\|_\infty+144\delta.
 \tag{11}
\]

The linear Taylor terms subtracted separately from these local atoms sum
to zero. The original complete action is stationary at \(U_*\); the
comparison (1) is stationary at \(E\). The differential between additive
and multiplicative exponential coordinates is invertible on the already
proved stationary chart, so this is the actual stationary equation in
(4), not a new assumed equation.

Subtracting only the exact constant action at \(U_*\), (2) and (11)
therefore prove the full compact estimate

\[
 \begin{split}
 &S_W(U)+\sum_aV_{g,a}(\bar U,U)
       -S_W(U_*)-\sum_aV_{g,a}(\bar U,U_*)\\
 &\quad\ge
 \left[\frac1{1704\pi^2}
      -56000000000576\|u_*\|_\infty-144\delta\right]
       \sum_e|v_e|^2.
 \end{split} \tag{12}
\]

In addition to the original stationary-mean hypotheses, the explicit
positive curvature restriction

\[
 \delta\le\min\left\{
 \delta_*,\ \frac1{1920BF},\
 \frac1{3408\pi^2(112000000001152BF+144)}\right\}
 \tag{13}
\]

gives \(\|u_*\|_\infty\le1/960\) and makes the bracket in (12)
at least \(1/(3408\pi^2)\). Under the same hypotheses the upper bound
is \([217/18+1/(3408\pi^2)]\sum_e|v_e|^2\). These constants do not
depend on volume, holonomy, or the particular curved coarse field.

## 4. Positive local cuts about the curved stationary field

The compact agent observed that the atomwise, linearly subtracted form of
(10)--(11) permits a positive compensation. Here is the complete identity.

For each local error atom, add its proved error constant times the sum of
\(|v_e|^2\) over its support. The resulting atom is nonnegative, zero
with zero gradient at \(v=0\). Subtract those added quadratic terms from
the original on-site term of the positive decomposition (1).

At each edge leave \(\|1-e^{iv_e^a\sigma^a/2}\|^2/3408\) intact.
The remaining on-site function is

\[
 \frac1{3408}\|1-e^{iv_e^a\sigma^a/2}\|^2
 -\left(\sum_{\text{error atoms containing }e}
                  \text{their error constant}\right)|v_e|^2\ge0.
 \tag{14}
\]

The last inequality follows from the exact chord bound and (11)--(13).
Thus the actual centered curved action is exactly a sum of nonnegative
local functions with at least half the original on-site confinement.
All added and subtracted terms cancel identically. They are comparison
functions of the full existing variables; no term is removed from the
physical action.

At a fixed coarse field, every atom's support in the integrated variables
stays in the original one-cell neighborhood. The stationary field itself
has its full connected dependence on coarse variables; this dependence is
not finite range and must be included when a coarse analytic coefficient
norm is taken. One
may retain or interpolate any of these complete atoms and preserve

\[
 \frac1{3408}\sum_e\|1-e^{iv_e^a\sigma^a/2}\|^2
 \quad\text{as a lower bound},\qquad
 \frac1{6816}\mathbf1\le H^{\rm cut}_*\le25\mathbf1.
 \tag{15}
\]

The Hessian lower bound is that of the retained on-site function. Every
other nonnegative atom has a positive semidefinite Hessian at its common
zero. The upper bound follows from (2), (11) and the full-action upper
bound, and hence also holds for every permitted cut. The squared
principal-coordinate comparison terms are analytic on the good chart;
their branch boundary is retained in the original Haar integral.

## 5. Scope

Equations (12)--(15) remove the extensive curved vacuum subtraction from
the first-step compact coercivity and cut problem. They supply positive
cuts on the actual shifted curved fiber. The complete positive fine
Pfaffian, marked source norm and relative normalization still have to be
included in a connected integration theorem; (12) alone is not that
theorem. The original kernel constant and the exact action at \(U_*\)
remain in both the actual numerator and denominator.

At later steps the reference is different and the actual residual
interaction must satisfy a proved global compact condition. This note
neither transfers first-step positivity without proof nor infers global
control from a small analytic chart norm.
