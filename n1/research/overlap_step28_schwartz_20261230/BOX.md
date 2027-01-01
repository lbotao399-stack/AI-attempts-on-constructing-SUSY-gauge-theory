# A quantitative Laplace comparison in growing dimension

[Physical integrand](SADDLE.md) · [Application to the actual integral](RATIO.md) · [Haar normalization](HAARCOS.md) · [Gaussian determinant](DETERMINANT.md) · [Verification](VERIFY.md)

Write $m=|E|$ for the number of independent links, $t>0$ for the
square root of the inverse coupling, and

$$
 T(t)=t^{3m}\int q(x)\exp[-t^2(A(x)-A(1))]\,d\mu_E(x),\qquad
 F_E=J_E q(1)\int_{\mathbb R^{3m}}e^{-Q(u)}\,du.
$$

Here $Q(u)=D^2(A\circ\Phi)(0)[u,u]/2$ and $J_E$ is the central
[Haar factor](HAARCOS.md). Assume the [model estimates](SADDLE.md)
and the whole-fiber comparison $0<T(t)$ and $T(t/2)\le e^{Km}T(t)$
for some $K>0$. [`Saddle.comparison`](ChargeLimit/BoxCompare.lean)
gives positive constants $a,b,d,h$ independent of $E$ such that

$$
 |\log T(t)-\log F_E|
 \le a m\rho + 2\exp(bm-dt^2\rho^2)
$$

for $0<\rho\le r$, $h\rho\le1/2$, and
$\exp(bm-dt^2\rho^2)\le 1/2$. In the proof the constants are
`expense`, `volumeCost`, `damping` and `drift`. The dependence on the
model constants and on $K$ is explicit. The localized measure can be
chosen once for all $A,q$ in the comparison at a given $E,\rho$.

## The two tails

1. [Common radii](ChargeLimit/BoxGeometry.lean) give a continuous
   cutoff equal to one on an inner coordinate box of radius $p\rho$.
   Its support inside the Haar chart lies within the box of radius
   $\rho$. [The window lemma](ChargeLimit/BoxWindow.lean) constructs
   the exact law on that chart.
2. [Coercivity](ChargeLimit/BoxPhase.lean) converts the action remainder
   to a relative error $h\rho$ in $Q$. The [amplitude estimate](ChargeLimit/BoxWeight.lean)
   controls the log of the cutoff product times the cosine Jacobian.
   These give [pointwise comparison](ChargeLimit/BoxDensity.lean) with
   $e^{-(1\pm h\rho)Q}$. On the complementary part of the smaller box
   the omitted Gaussian is controlled by $e^{-Q/2}$ times
   $e^{-d_1 t^2\rho^2}$. [Exact dilation](ChargeLimit/BoxMass.lean)
   and the [integral bounds](ChargeLimit/BoxIntegral.lean) keep the
   factor from all $3m$ real dimensions.
3. On the full group the [global gap](ChargeLimit/BoxOuter.lean)
   absorbs the discarded part into $e^{-d_2t^2\rho^2}$ times the
   integrand at $t/2$. The change of prefactor costs $2^{3m}$
   [before](ChargeLimit/BoxGlobal.lean) using the assumed bound on
   $T(t/2)$. The [common tail](ChargeLimit/BoxTail.lean) also accounts
   for dividing by the smaller Gaussian lower estimate.
4. [Two scalar inequalities](ChargeLimit/BoxAlgebra.lean) turn the
   two additive remainders into the claimed log bound. There is no
   exchange of the infinite-volume and low-temperature limits here.
