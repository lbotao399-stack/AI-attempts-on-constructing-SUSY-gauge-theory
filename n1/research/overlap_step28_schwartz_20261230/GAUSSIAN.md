# A compact Laplace theorem with the leading Gaussian factor

[Construction](CONSTRUCTION.md) · [Determinant evaluation](DETERMINANT.md) · [Actual coarse densities](FLUCTUATION.md) · [Local Haar coordinates](LOCALHAAR.md) · [Uniform logarithmic estimate](VOLUME.md) · [Verification](VERIFY.md)

Let $G=\mathrm{SU}(2)^E$ for a finite set $E$, $d=3|E|$, $\Phi$ the
ordered link chart and $\mu$ the normalized product Haar law. Suppose

* $A:G\to\mathbb R$ is continuous and $A\circ\Phi$ is $C^2$ at zero,
* $\sum_e\|x_e-1\|_{\rm op}^2\le K(A(x)-A(1))$ globally for $K>0$,
* $q:G\to\mathbb R$ is continuous, with either sign allowed.

Let $H_A=D^2(A\circ\Phi)(0)$. For **one constant** $J_E>0$ common
to every such $A,q$ on this product,
[`Asymptotic.prefactor`](ChargeLimit/AsymTheorem.lean) proves

$$
 (\sqrt{\beta})^d e^{\beta A(1)}
       \int_G q(x)e^{-\beta A(x)}\,d\mu(x)
 \longrightarrow J_E\,q(1)\,\mathcal G(A),
 \qquad
 \mathcal G(A)=\int_{\mathbb R^d} e^{-H_A[u,u]/2}\,du .
$$

The Gaussian integral is finite and strictly positive. $J_E$ is the
value at zero of the [actual local Haar density](LOCALHAAR.md).
The theorem accommodates a zero leading coefficient if $q(1)=0$.
It fixes the period before passing to the limit.

## Proof map

1. [`Phase.quadratic`](ChargeLimit/AsymPhase.lean) uses minimality to
   remove the first differential, then identifies the scalar second
   derivative with the Fréchet Hessian in each direction.
2. [Invert the chart near one](ChargeLimit/AsymDistance.lean) to control
   the sum of squared parameters by the chord distance. A
   [continuous plateau](ChargeLimit/AsymCut.lean) is supported where
   this estimate and the Haar formula both hold.
3. Set $r=\sqrt{\beta}$. The [dilated exponent](ChargeLimit/AsymZoom.lean)
   $r^2(A(\Phi(u/r))-A(1))$ dominates a positive multiple of
   $\sum_{e,i}u_{ei}^2$ on the support. Its limit gives the same
   [coercivity for the Hessian](ChargeLimit/AsymBowl.lean).
   The [majorant](ChargeLimit/AsymGaussian.lean) is integrable by a
   finite product of real one-dimensional Gaussian integrals.
4. [Exact dilation](ChargeLimit/AsymDilation.lean) supplies the factor
   $r^d$. [Dominated convergence](ChargeLimit/AsymInterior.lean)
   retains the value of the amplitude and Haar density at zero.
   On the [complement](ChargeLimit/AsymExterior.lean) an exponential
   bound beats every fixed dimension power. The
   [combined limit](ChargeLimit/AsymLimit.lean) returns to $\beta$.
