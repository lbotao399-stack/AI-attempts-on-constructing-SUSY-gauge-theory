# C14: retain the high singular product in the negative-sector normalization

This is a deterministic reduction of the original compact Wilson–Majorana thermal absolute-versus-signed comparison. It retains all but four singular weights. It does not assume uniform moment bounds, a cutoff trajectory, or positive sign on the omitted fields. Inputs: [finite first-order suppression](c14_finite_first_order_sign_cancellation.md) and [same-law mass reflection](c14_finite_average_sign_mass_reflection.md).

## Exact exterior reduction

Set $n=12V$, $\delta=-m>0$, and let $\sigma_j^-$ be the singular values of $D_W(-\delta,U)$ in increasing order. Define the nonnegative truncated product
$$
 T_{\delta,4}(U)=\left[\prod_{j=5}^{n}\sigma_j^-(U)\right]^{1/2}
 =\left\|\wedge^{\,n-4}D_W(-\delta,U)\right\|^{1/2}.
$$
The equality follows by taking exterior powers of a singular-value decomposition. It is an operator norm, not an analytic Pfaffian minor or an identification of any particular physical saturated coefficient.

On the physical negative-sign event $E_-=\{P(-\delta,U)<0\}$, an interior crossing $t\in(0,\delta)$ gives the pointwise low-product bound
$$
 |P(-\delta,U)|\le B_\delta(t) T_{\delta,4}(U),\qquad
 B_\delta(t)=(\delta-t)(\sqrt{8t}+\delta)
 \le B(\delta)=\tfrac{4\sqrt6}{9}\delta^{3/2}+\delta^2 .
$$
Consequently in the original bare gauge weight $w$, with its original signed thermal denominator,
$$
 0\le\frac{Z_{\mathrm{abs}}(-\delta)}{Z(-\delta)}-1
 \le 2B(\delta)\,
       \frac{\int_{E_-} w(U)\,T_{\delta,4}(U)\,dU}{Z(-\delta)}.        \tag{1}
$$
No factor $(8+\delta)^{6V-2}$ has been introduced. The explicit same-denominator observable to bound is the last quotient, a truncated spectral integral weighted by the negative-parity event. A uniform bound on the quotient would give the same first-order improvement uniformly. A bound at most $C/B(\delta)$ would already give a uniform finite average-sign ratio. One may drop $E_-$ or use a certified super-event at the expense of tightening the needed moment estimate; a pointwise lowest-mode condition is not itself an estimate of this integral.

## Positive reference law and the midpoint choice

For any $a\in[0,\delta]$ let $P_a=P(a,U)\ge0$ and $\mu_a=wP_a\,dU/Z(a)$ be the **original** bare Wilson law at reference bare mass $a$, not a pure-gauge or an independently sampled surrogate law. For $a>0$ this Pfaffian is strictly positive everywhere. At $a=0$ its zero set is Haar-null at each fixed finite regulator: it is real analytic in the compact link matrices, nonzero at the identity links with antiperiodic time, on the connected product of SU(2) link groups. Thus the following ratio identity loses no positive-Haar-mass set at the midpoint. With $\sigma_j^a$ the similarly ordered singular values,
$$
 Y_{\delta,a}(U)=\frac{T_{\delta,4}}{P_a}
 =\left[\prod_{j=1}^4\sigma_j^a\right]^{-1/2}
   \exp\!\left[\tfrac12\sum_{j=5}^{n}\log(\sigma_j^-/\sigma_j^a)\right].
$$
For possible vanishing high factors use the continuous product form (in particular $Y=0$ if that product is zero and $P_a>0$). Then the observable in (1) is exactly
$$
 \frac{\int_{E_-}wT_{\delta,4}\,dU}{Z(-\delta)}
 = \exp\!\left[\int_{-\delta}^{a}\partial_m\log Z(m)\,dm\right]\,
     \mathbb E_{\mu_a}\!\left[\mathbf1_{E_-}\,Y_{\delta,a}\right].     \tag{2}
$$
This is the exact cancellation target: the high determinant ratio stays *inside the same-law expectation* with the four inverse low singular weights and the negative-parity event. To get a cutoff-scale result, estimate the product of the trace pressure factor and this expectation, not either factor separately with a volume-blind bound.

For a precise comparison write $G_m=D_W(m)^*D_W(m)$ and $K=\operatorname{Re}D_W(0)\succeq0$. The original affine mass dependence gives
$$
 G_{-\delta}=G_a-2(\delta+a)K+(\delta^2-a^2)I
 \preceq G_a+(\delta^2-a^2)I .
$$
Min–max with ordered eigenvalues yields the deterministic upper bound
$$
 Y_{\delta,a}(U)\le
 \left[\prod_{j=1}^4\sigma_j^a\right]^{-1/2}
 \exp\!\left[\tfrac14\sum_{j=5}^{n}
          \log\!\left(1+\frac{\delta^2-a^2}{(\sigma_j^a)^2}\right)\right].       \tag{3}
$$
- At fully reflected $a=\delta$ the high-factor bound equals one, but the pressure path in (2) is the full length $2\delta$ and dropping the true high attenuation can lose extensive cancellation.
- At half-reference $a=\delta/2$ the pressure path is $3\delta/2$ and the Gram upper increment is $3\delta^2/4$.
- At the actual midpoint $a=0$ the path is only $\delta$ and the increment is $\delta^2$, not a term linear in $\delta$ for each high Gram eigenvalue. Still the logarithmic trace includes inverse gaps and order-$V$ many terms; the low inverse product is not pointwise bounded. In particular some flat compact holonomies can cancel the antiperiodic phase. Haar-null mass-zero fields do not imply uniform integrability of their inverse moments.

Inequality (3) also drops the negative contribution from $-2(\delta+a)K$. It may therefore throw away precisely the cancellation needed on an extensive cutoff sequence, even though it is an improvement over a naive singular-value triangle bound. Identity (2), with true spectral weights, does not. Neither the first-order finite argument nor (3) shows that any chosen $a$ has a uniformly better sign estimate.

## Exact checks (not an actual gauge-law computation)

~~~python
from fractions import Fraction as F
from functools import reduce
from operator import mul

prod=lambda v:reduce(mul,v,F(1))
d=F(1,32)
K=[[F(1),F(1,3)],[F(1,3),F(2)]]
A=[[F(0),F(2,5)],[F(-2,5),F(0)]]
def gram(m):
    D=[[K[i][j]+A[i][j]+m*(i==j) for j in range(2)] for i in range(2)]
    return [[sum(D[k][i]*D[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
for a in (F(0),d/2,d):
    Ga,Gm=gram(a),gram(-d)
    assert [[Ga[i][j]-Gm[i][j]+(d*d-a*a)*(i==j) for j in range(2)] for i in range(2)] \
           == [[2*(d+a)*K[i][j] for j in range(2)] for i in range(2)]

# A separate rational diagonal Gram toy: four low modes, then two
# high modes. Apply fourth powers to check the truncated identity.
modes=[(F(0),F(1,8)),(F(1,16),F(1,8)),(F(1,8),F(1,4)),
       (F(1,4),F(1,4)),(F(1),F(1,2)),(F(2),F(1))]
g=lambda m:sorted((k+m)**2+x*x for k,x in modes)
gm=g(-d)
for a in (F(0),d/2,d):
    ga=g(a)
    y4=prod(gm[4:])/prod(ga)
    exact=prod(x/y for x,y in zip(gm[4:],ga[4:]))/prod(ga[:4])
    bound=prod(1+(d*d-a*a)/y for y in ga[4:])/prod(ga[:4])
    assert y4==exact<=bound
print("three reference masses: noncommuting Gram order, exact truncated factor and high-product bounds passed")
~~~
