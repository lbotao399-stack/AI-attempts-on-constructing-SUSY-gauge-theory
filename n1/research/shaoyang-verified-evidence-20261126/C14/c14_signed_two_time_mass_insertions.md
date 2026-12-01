# Signed C14: two local mass insertions at different Euclidean times

**Scope.** Uses the exact original thermal transfer and the one-slice bare mass splice in the companion note, with a common mass in the real interval $[-1/2592,0]$. Two independent perturbations lie at distinct Euclidean times, not at coincident times. The denominator is the original signed thermal partition function. This is a signed expectation and connected response bound only, not conditional control at fixed retained fine links or a bound on the absolute source polynomial.

## The trace inequality and the quantitative bound

Write $T=K^{1/2}vF K^{1/2}$ on the physical Gauss-law invariant space. For a local mass insertion $i$, the one-slice construction gives
$0\le D_i=\dot T_i\le c_i T$ with $c_i=6/(1+m)$. The usual bounded quadratic-form factorization (quotient out $\ker T^{1/2}$, then extend by zero) gives $D_i=T^{1/2}A_iT^{1/2}$, $0\le A_i\le c_i I$. No inverse on a vanishing spectral value or uniform spectral gap is needed.

Let the time period be $N\ge2$, with positive integer separations $r,s$ satisfying $r+s=N$. The exact single-cycle transfer insertion differentiates two different factors of the same transfer product. Cyclicity plus the two half powers give
$$
 \frac{\partial_{xy}Z}{Z}
 =\frac{\operatorname{Tr}(D_x T^{r-1}D_y T^{s-1})}
             {\operatorname{Tr}(T^N)}
 =\operatorname{Tr}(A_x\rho^{r/N}A_y\rho^{s/N}),
 \qquad \rho=\frac{T^N}{\operatorname{Tr}(T^N)} .
$$
Both one-point derivatives are $\mu_i=\operatorname{Tr}(\rho A_i)$ and lie in $[0,c_i]$. Set $E_i=A_i-\mu_iI$ and $\theta=r/N$; the exact connected derivative is $\operatorname{Tr}(E_x\rho^\theta E_y\rho^{1-\theta})$.

For bounded self-adjoint $X,Y$, diagonalize the positive trace-class $\rho$, with eigenvalues $p_i$. Weighted Cauchy–Schwarz bounds the absolute trace by the product of square roots of $\sum_{ij}p_j^\theta p_i^{1-\theta}|X_{ij}|^2$ and the analogous sum for $Y$. The weights are bounded by $\theta p_j+(1-\theta)p_i$. The sums with weights $p_i$ and $p_j$ coincide by Hermiticity, each equaling $\operatorname{Tr}(\rho X^2)$ or $\operatorname{Tr}(\rho Y^2)$. This also supplies absolute convergence and passage from finite spectral truncations. Since $A_i^2\le c_i A_i$, this proves
$$
 \left|\partial_{xy}\log Z\right|
 \le \sqrt{\mu_x(c_x-\mu_x)\mu_y(c_y-\mu_y)}
 \le \frac{c_xc_y}{4}
 = \frac{9}{(1+m)^2}.
$$
The bound is independent of volume, temporal period and insertion separation. Applying the same argument without centering gives $|\partial_{xy}Z/Z|\le\sqrt{c_x\mu_x c_y\mu_y}\le c_xc_y$. This proof uses neither a sign for the real compact Pfaffian nor positivity of the mixed raw response.

## Why one cannot claim a nonnegative raw response just from transfer order

The following exact real fixture is an obstruction to that inference, not a Wilson-gauge counterexample. Set $T=\mathrm{diag}(1,3/4)$, let $A_x$ and $A_y$ be orthogonal projections onto the spans of $u=(1,1)^T$ and $v=(1,-2)^T$, respectively, and take $r=1,s=3$. Then $0\le D_i\le T$ with $D_i=T^{1/2}A_iT^{1/2}$. The two overlaps $u^TTv=-1/2$ and $u^TT^3v=5/32$ have opposite signs. Thus the raw numerator is $-1/128$, the normalized raw response is $-2/337$, and the connected response is $-60/337$. The bound above survives, while the assertion that the raw response is nonnegative from $D_i\ge0$ does not.

Exact replay:
~~~python
from fractions import Fraction as F
l = F(3, 4)
Z = 1 + l**4
raw = (1 - 2*l) * (1 - 2*l**3) / (10*Z)
a = F(1, 2)
b = (1 + 4*l**4) / (5*Z)
conn = raw - a*b
assert raw == F(-2, 337) and conn == F(-60, 337)
assert conn**2 <= a*(1-a)*b*(1-b)
print(raw, conn, 'weighted bound holds')
~~~

Observed: -2/337 -60/337 weighted bound holds.

The distinction from the zero-source average-sign estimate persists: pointwise absolute coefficients already require $Z_{\rm abs}/Z$ (one absolute value before gauge integration), not controlled by this signed mixed derivative. No fixed-link conditioning, source saturation, or interacting-chart admission is inferred.
