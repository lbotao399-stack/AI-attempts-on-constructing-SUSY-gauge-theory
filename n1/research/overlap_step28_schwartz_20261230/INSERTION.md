# Integrated response of a color insertion

[Wilson marginal](INTEGRATED.md) · [Clover and spin](CONDITIONAL.md) · [Tree measure](TREEHAAR.md) · [Proof of concentration](LAPLACE.md) · [Construction](CONSTRUCTION.md) · [Verification](VERIFY.md)

## Result

Fix the period, the original admissible cutoff and a twice continuously
differentiable coarse curve $P(t)$ through one with three-color tangent
$A$, as in [the scalar limit](INTEGRATED.md). Use normalized Haar measure
on the free links. Write $U(V,F)$ for `TreeHaar.fill`, $a$ for
`Force.action`, $q$ for the full cutoff product and

$$
 H_{\beta,g}(V)=
 \frac{\int g(U(V,F)) e^{-\beta a(U(V,F))}\,dF}
      {\int q(U(V,F)) e^{-\beta a(U(V,F))}\,dF}.
$$

In `Thermal.Model.normalized` the mark $g$ includes any numerator
cutoffs. This formulation also accepts the derivative of a cutoff.
There is no division by a one-face factor. The denominator is
positive for all real $\beta$ on a single neighborhood of the cold
coarse field. Only the neighborhood can depend on the period and cutoff.

Take a real $C^2$ function $g$ of the ambient fine-link matrices.
Require that the sum of its values on $U(1,F)$ simultaneously
conjugated by $1,i\sigma_1,i\sigma_2,i\sigma_3$ vanish for each $F$.
These generators have indices $0,1,2$ in Lean. Write $U_*(t)$ for
`Model.path P A`. Its prescribed free links follow the exponential
curves of the anchored linear minimizer. Its velocity is
`Forest.optimum N A`. Then `Thermal.Model.responds` proves

$$
 H_{\beta,g}(1)=0,\qquad
 \lim_{\substack{\beta\to\infty\\ t\to0,\ t\ne0}}
 \frac{H_{\beta,g}(P(t))}{t}
 =
 \frac{(d/dt)_{t=0}\,g(U_*(t))}{q(1)}
 =
 \lim_{\beta\to\infty}\frac{d}{dt}\bigg|_{0} H_{\beta,g}(P(t)).
$$

The derivative exists for **every** fixed real $\beta$.
`Model.exact_derivative` gives the integral of $g'_0-\beta g_0 l$
against the original exponential, divided by the exact partition.
Here $g_t$ is the translated numerator and $l$ is the derivative of
the translated action. `Responds.reversed` takes the limit of these
actual derivatives. The joint statement imposes no relation on
$\beta t^2$. It makes no claim about the existence of a limit of
$H_{\beta,g}(P(t))$ at each fixed nonzero $t$.

## Why the estimate survives division by the field

Use the translation in [the density calculation](INTEGRATED.md).
With $a_0(F)=a(U(1,F))$, the centered change in action is
$t(l+t b_t)$ and the exponential multiplier is $e^x$ with
$x=-\beta t(l+t b_t)$. Let $L$ integrate against $e^{-\beta a_0}$
divided by the original partition, and let $Y=L(q_t e^x)$.
The limit on the right above is $m$. Subtract $tmq_t$ from $g_t$.
This leaves $v+t u_t$ where $v=g_0$, $u$ is jointly continuous and
$u_0(1)=0$. The goal is $L((v+t u_t)e^x)=o(|t|Y)$.

* `ProbeLipschitz` gives $v^2\le C a_0$ on the entire slice.
  This follows from the fine-link bound, Lipschitz continuity on
  a compact convex ball of ambient matrices, and $v(1)=0$.
* `ProbeBalance` multiplies $v$ by a continuous ramp in $a_0$. It is
  zero below $\kappa t^2$ and one above $2\kappa t^2$. This removed
  quantity has **exactly zero** $L$ integral by the four conjugations.
* Below the upper threshold, `ProbeInner` bounds $|v+t u_t|$ by
  $\epsilon |t|q_t$ for suitable small $\kappa>0$ and small $t$.
  Isolation of the zero and compactness make the bound uniform in $F$.
* Above the lower threshold, `ProbeAbsorb` uses the variational bound
  $l^2=o(a_0)$ and $b_0(1)=0$ to reserve another fraction of the heat.
  With $\eta=\kappa/32$, the estimates
  $|t(l+t b_t)|\le a_0/4+\eta t^2$ and
  $Y\ge\exp(-2\eta\beta t^2)$ give
  $e^{|x|-\beta a_0+\beta a_0/8}\le Y e^{-\beta a_0/2}$.
  The extra exponential pays for $\beta a_0$ in the cross term.
* `ProbeOuter`, `ProbeRamp` and `ProbePoint` glue these two estimates.
  After division by $|t|Y$ the remaining error is bounded by
  $\epsilon$ plus the half-temperature integral, with the original
  partition, of
  $|u_t|+8(\kappa^{-1}+C)|b_t|+\beta|vl|$.
  `ProbeTail` proves this integral tends to zero using $vl=o(a_0)$.
  `ProbeMean` and `ProbeTransfer` finish the ratio estimate.

`ProbeTranslate` and `ProbeMarked` identify the ratio with the actual
Haar integrals. `ProbeFixed`, `ProbeResponse` and `ProbeDerivative`
prove the fixed-temperature statements. The scalar and insertion
arguments both concern a finite gauge fiber. Neither replaces a
signed fermion denominator by a positive gauge denominator or
establishes uniformity as the volume grows.
