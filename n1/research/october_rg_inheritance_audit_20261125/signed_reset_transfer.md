# Signed Majorana inputs and the October coupling reset

25 November 2026. Task: october-rg-inheritance-audit, Issue #110, related
to the existing recovery in Issue #85. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, root agent.

This note proves a bounded transfer criterion and gives exact negative
controls for invalid transfers. The controls are finite auxiliary models,
not Wilson counterexamples. No interacting critical trajectory is proved.

## 1. Source notation and the exact point of transfer

The notation in this section is the upstream notation. The source is
[Reset.lean at the archive pin](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/UVNext/COUPLING_RESET/Reset.lean).
Here H is the actual unnormalized coarse density, x is the curve
parameter, V is the nonflat calibration configuration, A is the committed
output template, d is the additive coupling correction, and n is the
coarse side. In the source, sites n is the number of coarse sites.
No change of the vacuum normalization is made:

\[
\begin{aligned}
\operatorname{contrast}(H,V,x)
 &=\log H(x,1)-\log H(x,V),\\
\operatorname{scalar}(H,x)
 &=\frac{\log H(x,1)}{\operatorname{sites}n},\\
A.\operatorname{residual}(H,V,\operatorname{base},x,d)
 &=(\operatorname{base}(x)+d)A.\operatorname{leg}(V)
   +A.\operatorname{background}(V)
   +A.\operatorname{add}(V,x,d)
   -\operatorname{contrast}(H,V,x).
\end{aligned}                                                    \tag{1}
\]

The source's correct theorem requires actual positive values H(x,1) and
H(x,V), a monotone response on the admitted d interval, a paid residual,
and the full Catalog/Curve/Lives hypotheses. It then matches the density
at the two calibration configurations. The stronger advance theorem also
requires Remainder.shape, Remainder.forced, and Remainder.recipe. In
particular, Remainder.recipe includes actual next-input membership.
These are input obligations, not consequences of the two calibration
equalities.

Exact declarations:

- YM.UVNext.CouplingReset.Income, Remainder, correct, advance, in
  [Advance.lean](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/UVNext/COUPLING_RESET/Advance.lean).
- YM.UVNext.CouplingReset.Response.inverse and balance_solve, in
  [Root.lean](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/UVNext/COUPLING_RESET/Root.lean).

The existing [Issue #85 coupling digest](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/20c520299e98e1c669942e54bbc4b8cd8f663b15/n1/research/october_recovery_20261125/05_running_coupling.md)
already records these declarations. We checked their definitions and
proof bodies against the pinned source instead of treating the digest
as a Majorana theorem.

## 2. Signed push does transfer exactly

For each fixed finite lattice, expand the complete original-source
polynomial coefficient by coefficient. Each coefficient is an integrable
function of compact gauge links. A scalar signed coefficient, or the
finite-dimensional vector of all coefficients, satisfies

\[
\begin{aligned}
\int dV\,(\operatorname{push}_{\beta}F)(V)
 &=\int dV\int dU\,k_\beta(U,V)F(U)\\
 &=\int dU\,F(U)\int dV\,k_\beta(U,V)\\
 &=\int dU\,F(U),\\
\int dV\,\|(\operatorname{push}_{\beta}F)(V)\|
 &\le\int dV\int dU\,k_\beta(U,V)\|F(U)\|\\
 &=\int dU\,\|F(U)\|.
\end{aligned}                                                    \tag{2}
\]

Here k is the source's normalized nonnegative density and both measures
are the source's product probability Haar measures. Fubini is justified
by the bounded kernel and the assumed L1 integrability. The first
identity is exactly
[YM.RG.StepData.push_integral](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Push.lean).
PR #53 already supplies the Banach-valued L1 contraction in
[SignedKernel.lean](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/124467b82fc5ba98dd409255d531951a3e848a69/n1/research/october_ym_majorana_20261124/october/SignedKernel.lean).
We do not claim (2) as a new discovery.

For this finite identity one does not need a positive Pfaffian or invert
the physical Dirac operator. All complementary Pfaffians, including
saturated zero-mode coefficients, remain. Equation (2) is not a bound
on the normalized joint local analytic norm independent of the cutoff.
The number of source coefficients increases with the lattice, and
division by the signed physical vacuum is a separate operation.

## 3. A sufficient positive-calibration and reset-stability condition

Fix the curve parameter x. Use H for the pushed original signed
vacuum integrand as in (1). Write H_+ and H_- for the same push applied
to the positive and negative parts of that integrand; H_abs is the push
of its absolute value. These names denote measured quantities, not new
actions or vacuum normalizations:

\[
\begin{aligned}
H_+(V)&=\int dU\,k_\beta(U,V)\max(F(U),0),\\
H_-(V)&=\int dU\,k_\beta(U,V)\max(-F(U),0),\\
H(V)&=H_+(V)-H_-(V),\\
H_{\rm abs}(V)&=H_+(V)+H_-(V),\\
\frac{H(V)}{H_{\rm abs}(V)}
 &=1-\frac{2H_-(V)}{H_{\rm abs}(V)}
 \quad\text{when }H_{\rm abs}(V)>0.
\end{aligned}                                                    \tag{3}
\]

Suppose a number r satisfies 0 <= r < 1/2 and the following two
actual, configuration-specific estimates:

\[
\begin{gathered}
H_{\rm abs}(1)>0,\qquad H_{\rm abs}(V)>0,\\
\frac{H_-(1)}{H_{\rm abs}(1)}\le r,\qquad
\frac{H_-(V)}{H_{\rm abs}(V)}\le r.
\end{gathered}                                                    \tag{4}
\]

Then H(1) and H(V) are positive, so the real logarithms required by
Income.pos are legitimate. Their exact difference from the absolute
comparison is

\[
\begin{aligned}
\operatorname{contrast}(H,V)-\operatorname{contrast}(H_{\rm abs},V)
 &=\log\!\left(1-\frac{2H_-(1)}{H_{\rm abs}(1)}\right)
   -\log\!\left(1-\frac{2H_-(V)}{H_{\rm abs}(V)}\right),\\
\operatorname{sites}n\,
 \bigl(\operatorname{scalar}(H)-\operatorname{scalar}(H_{\rm abs})\bigr)
 &=\log\!\left(1-\frac{2H_-(1)}{H_{\rm abs}(1)}\right).
\end{aligned}                                                    \tag{5}
\]

Both logarithms in the first line belong to [log(1-2r),0]. Therefore

\[
\begin{aligned}
|\operatorname{contrast}(H,V)
       -\operatorname{contrast}(H_{\rm abs},V)|
 &\le-\log(1-2r),\\
\operatorname{sites}n\,
|\operatorname{scalar}(H)-\operatorname{scalar}(H_{\rm abs})|
 &\le-\log(1-2r).
\end{aligned}                                                    \tag{6}
\]

There is also a difference-sensitive estimate

\[
\begin{aligned}
|\operatorname{contrast}(H,V)-\operatorname{contrast}(H_{\rm abs},V)|
&=\left|\int_{H_-(V)/H_{\rm abs}(V)}^{H_-(1)/H_{\rm abs}(1)}
                   \frac{-2\,ds}{1-2s}\right|\\
&\le\frac{2}{1-2r}
\left|\frac{H_-(1)}{H_{\rm abs}(1)}
      -\frac{H_-(V)}{H_{\rm abs}(V)}\right|.
\end{aligned}                                                    \tag{7}
\]

Consider the *same* template A, base, and additive dependence in (1).
Let d and d_abs be roots for H and H_abs on the *same* admitted interval.
Their existence is an assumption here; it must be paid using
balance_solve. Suppose the source's Response gain has lower slope
mu > 0. Expanding both residuals at d_abs gives

\[
\begin{aligned}
A.\operatorname{residual}(H,V,\operatorname{base},d_{\rm abs})
&=A.\operatorname{residual}(H_{\rm abs},V,\operatorname{base},d_{\rm abs})
  +\operatorname{contrast}(H_{\rm abs},V)
  -\operatorname{contrast}(H,V)\\
&=\operatorname{contrast}(H_{\rm abs},V)
  -\operatorname{contrast}(H,V),\\
\mu|d-d_{\rm abs}|
&\le
|A.\operatorname{residual}(H,V,\operatorname{base},d)
 -A.\operatorname{residual}(H,V,\operatorname{base},d_{\rm abs})|\\
&=|\operatorname{contrast}(H,V)-\operatorname{contrast}(H_{\rm abs},V)|.
\end{aligned}                                                    \tag{8}
\]

Consequently |d-d_abs| <= -log(1-2r)/mu. For the paid response used
in Advance.lean, mu = A.leg(V)/2, giving

\[
|d-d_{\rm abs}|\le\frac{-2\log(1-2r)}{A.\operatorname{leg}(V)}.
                                                                  \tag{9}
\]

This is a conditional way to price the sign correction in Income.
It does not show that the absolute Majorana density lies in the pure
Wilson input class; the absolute comparison itself needs all the
activity hypotheses. It does not transfer a bound when A, its labels,
its kinetic term, or its additive dependence is changed between the
two problems. It supplies neither Remainder nor physical source
normalization.

To use (4) in the actual theory, prove it for the pushed body on the
same mass/coupling domain as the complete Majorana source theorem.
A positive integrated thermal partition alone does not establish it.

## 4. Exact negative controls

### 4.1 Positive total vacuum does not imply positive calibration

Use two fine points and two coarse points, each with probability 1/2.
The following is a strictly positive normalized kernel and signed
fine density:

\[
k=\begin{pmatrix}1/4&7/4\\7/4&1/4\end{pmatrix},
\qquad F=\begin{pmatrix}3\\-1\end{pmatrix}.
\]

Each row of k integrates to one. Directly,

\[
\begin{aligned}
\operatorname{push}F
 &=\frac12
   \begin{pmatrix}3/4-7/4\\21/4-1/4\end{pmatrix}
   =\begin{pmatrix}-1/2\\5/2\end{pmatrix},\\
\int F&=(3-1)/2=1,\\
\int\operatorname{push}F&=(-1/2+5/2)/2=1,\\
\int|\operatorname{push}F|&=(1/2+5/2)/2=3/2\le2=\int|F|.
\end{aligned}                                                     \tag{10}
\]

Thus even a strictly positive kernel, exact normalization, positive
total vacuum, and signed L1 contraction allow a negative calibration
value. Income.pos needs its own estimate. This example makes no
assertion that a physical Wilson calibration is negative.

### 4.2 Two positive probes do not determine the output function

On three configurations (1,V,W), take template values (1,1/2,1/2)
and actual values (1,1/2,1). The template can have leg(1)=0,
leg(V)=leg(W)=1, beta=log 2, v=0, and no additive term or gas.
Both calibration values agree, but

\[
H(W)-\operatorname{trial}(W)=1-\frac12=\frac12.
                                                                  \tag{11}
\]

At the calibration root the residual is zero. The ShapeControl
inequality at W would require 1/2 <= C*0, which is impossible for
every finite C. This demonstrates precisely why correct and advance
have different hypotheses. It is not a counterexample to advance.

### 4.3 Positive coarse values do not control the original-source norm

For v independent fine variables with the values 3 and -1 above,
let the kernel be identically one. Direct factorization gives

\[
\begin{aligned}
Z&=\left(\frac{3-1}{2}\right)^v=1,\\
Z_{\rm abs}&=\left(\frac{3+1}{2}\right)^v=2^v,\\
H(V)&=1\quad\text{for every coarse configuration},\\
\sup_{|O|\le1}\frac{|\int FO|}{Z}
 &=\frac{\int|F|}{Z}=2^v .
\end{aligned}                                                     \tag{12}
\]

The supremum is attained by O=sign(F). This is an auxiliary statement
about the bounded-observable norm, not a realization of the physical
Wilson source class. It rules out deducing a cutoff-independent
original-source estimate from the positive coarse body alone.

### 4.4 The scalar body does not retain saturated Majorana sources

For the auxiliary antisymmetric matrix with upper-right entry m, the
vacuum Pfaffian and the fully saturated complementary minor are

\[
\begin{aligned}
\operatorname{Pf}
\begin{pmatrix}0&m\\-m&0\end{pmatrix}&=m,\\
\operatorname{Pf}(\text{empty complementary matrix})&=1.
\end{aligned}                                                     \tag{13}
\]

At m=0 the vacuum vanishes while the saturated complementary minor is
one, with the usual empty-Pfaffian convention already used in source
expansions. This auxiliary matrix is not substituted for the
repository's C or its physical Pfaffian orientation. It is a negative
control for any proposed scalar-only source transfer. All physical
coefficients must remain in their original convention.

## 5. The marginal slope and the independent relevant parameter

In the inherited Wilson convention beta=4/g^2, the pinned pure
calculation uses the color metric -tr_2(XY)/2, orthonormal colors
-i sigma_j, and G.casimir=8. The two one-loop coefficients are

\[
\begin{aligned}
\frac{11\,G.\operatorname{casimir}}{24\pi^2}
 &=\frac{11\cdot8}{24\pi^2}=\frac{11}{3\pi^2},\\
\frac{11}{3\pi^2}-\frac{2}{3\pi^2}
 &=\frac{3}{\pi^2}.
\end{aligned}                                                     \tag{14}
\]

The second line is the existing adjoint Majorana matter contribution,
not an all-scale nonperturbative beta function. See the
[source-matched calculation in PR #53](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/124467b82fc5ba98dd409255d531951a3e848a69/n1/research/october_ym_majorana_20261124/october/signed_matter_polarization.md)
and its explicitly stated shrinking-annulus scope. Its hypotheses
are not proved in this audit.

The pure source's Recipe.Starter.raw fixes the bare input to the pure
Wilson density; Recipe.Relays.drift explicitly contains
G.slopeConstant. Neither field can be reused unchanged for the
massless Majorana law.

Independently, the repository already has the exact free mass map

\[
f_L(m)=\frac{Lm}{1+(L-1)m/2},\qquad
f_L^{-1}(y)=\frac{y}{L-(L-1)y/2}.
                                                                  \tag{15}
\]

The [backward mass graph](../stage45_20261124/mass/backward_mass_graph.md)
states the complete interacting assumptions needed to turn (15) into
a tuned trajectory. Its interaction-to-mass derivative need not be
small: the existing complete twelve-coordinate example gives
-1210/729. A pure one-parameter shooting theorem does not verify
those assumptions. The correct target is a jointly admitted
mass/coupling trajectory with the full interaction and source state.

## 6. Result and the next quantitative estimate

The directly inherited theorem is (2). The new bounded calculation is
(3)-(9), with finite negative controls (10)-(13). For the actual
Wilson-Majorana implementation, the next estimate must establish, on
one common critical domain:

1. positive calibration values and their paid log-ratio response;
2. the same-data full functional/source remainder and forced activity
   bounds;
3. output membership in every input norm, radius, support budget and
   physical normalization at the next scale;
4. coupled relevant/marginal tuning and summable errors through all
   requested scales.

No one of these four estimates follows from the other three's names,
from the pure theorem, or from the exact finite controls. The
canonical C12/C13 component results remain credited at their stated
scopes; this audit requests no change to C14-C17 or to the score.
