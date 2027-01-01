# Uniform Taylor control for a moving minimum

[Construction](CONSTRUCTION.md) · [Stationary section](STATIONARY.md) · [Gaussian limit](GAUSSIAN.md) · [Determinant formula](DETERMINANT.md) · [Verification](VERIFY.md)

A pointwise Laplace formula alone does not permit differentiation of
its limit. Here is the extra estimate on the actual compact product.
For a finite index set $E$ let $d=3|E|$ and
$\sigma(x)=\sum_e \|x_e-1\|_{\rm op}^2$. Write

$$
 Z_\beta(t)=(\sqrt\beta)^d
 \int_{SU(2)^E} Q(t,x)e^{-\beta F(t,x)}\,d\mu(x),
$$

where $\mu$ is normalized product Haar. [`ThermalJet.Moving`](ChargeLimit/JetMoving.lean)
assumes that both functions admit smooth ambient extensions at all
$(0,x)$, that $F(t,1)=0$ and that $F(t,x)\ge\kappa\sigma(x)$ for
all $x$ on a common interval, for some $\kappa>0$. Real $Q$ may
change sign. [`Moving.expansion`](ChargeLimit/JetExpansion.lean)
gives $M,r>0$ such that for every sufficiently large $\beta$ there
are $a_\beta,b_\beta$ satisfying

$$
 |Z_\beta(t)-Z_\beta(0)-t a_\beta-t^2 b_\beta|
 \le M |t|^3 \qquad (|t|<r).
$$

The proof exhibits the two integrated coefficients. It uses no
derivatives of a $\beta$-dependent probability measure.

1. In the [ordered chart](LOCALHAAR.md) the value and full first
   derivative vanish along the line $(t,0)$. Differentiating the
   gradient there and using symmetry of the Hessian shows that
   [each time derivative inherits both zeros](ChargeLimit/JetStation.lean).
   Two applications of the mean value theorem give a common local
   quadratic bound for each fixed derivative order.
2. The inverse chart and the comparison of the group metric with
   $\sigma$ transfer the bound to [an identity neighborhood](ChargeLimit/JetLocal.lean).
   Compactness gives a common interval on the whole group. Outside
   that neighborhood the distance is bounded below, hence
   [`Regular.global`](ChargeLimit/JetGlobal.lean) gives
   $|\partial_t^j F|\le C_j\sigma$ for $j=1,2,3$.
3. For $D=-\beta F$, the third derivative of $Q e^D$ divided by $e^D$
   is [exactly](ChargeLimit/JetWeight.lean)
   $Q'''+3Q''D'+3Q'(D''+(D')^2)+Q(D'''+3D'D''+(D')^3)$.
   The [polynomial estimate](ChargeLimit/JetPolynomial.lean) and
   [exponential absorption](ChargeLimit/JetAbsorb.lean) bound the
   derivative by $C\exp(-\kappa\beta\sigma/2)$. This retains all
   mixed terms from the moving amplitude.
4. [Three scalar interval bounds](ChargeLimit/JetTaylorBound.lean)
   apply on both sides of zero. Integrating the resulting remainder
   uses [the cubic SU(2) cap bound](VOLUME.md) and [exact Gaussian
   factorization](ChargeLimit/JetGaussian.lean) to cancel the power
   of $\sqrt\beta$. The constants can depend on $E$ and on the family.

The order of quantifiers matters. The radius and remainder constant
work simultaneously for the entire low-temperature tail. A separate
Taylor expansion at each temperature would give no such guarantee.
