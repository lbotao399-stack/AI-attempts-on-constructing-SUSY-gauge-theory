# C14 mass reflection: precise scale limit and the extensive term that must cancel

This is a follow-on to [finite mass reflection](c14_finite_average_sign_mass_reflection.md). It uses the same original finite Wilson–Majorana regulator and same bare gauge factor across masses. It does not establish a physical critical-root trajectory or a new cutoff-uniform probability estimate.

## Exact scale criterion for the existing bound

For $\delta=|m|\le1/2592$, the proven right-hand side is
$$
 r^{6V}
 =\exp[-12V\operatorname{artanh}(\delta)],\qquad
 r=\frac{1-\delta}{1+\delta}.
$$
Since $\delta\le\operatorname{artanh}\delta\le \delta/(1-\delta^2)$, this particular guarantee stays bounded strictly above zero on a sequence of finite regulators **if and only if** $\delta V=O(1)$. More quantitatively, to certify a chosen average-sign lower bound $a_*\in(0,1)$ by this expression, it is necessary and sufficient that
$$
 \delta\le \tanh\!\bigl(\log(1/a_*)/(12V)\bigr).
$$
For fixed positive physical four-volume $\mathcal V=(aN_t)\prod_{i=1}^3(aN_i)$, the site count is exactly $V=\mathcal V/a^4$. Thus the finite certificate would need dimensionless bare $\delta=O(a^4)$ (or unrenormalized mass in inverse-length units $\delta/a=O(a^3)$). These are conditions on the certificate, **not necessary conditions on the true average sign**.

The [same-regulator coupled response, PR158 §§1 and 6](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9e1e1902bcf11ccf742f343225146f2ba6a837b8/n1/research/cliff40_20261126/13/coupled_physical_response.md) uses dimensionless $m\in[-1/2592,1/2592]$, $\beta=4/g^2$, and leaves actual root-graph/trajectory existence to a separate supplier. [Issue #58](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/58) asks to extend a signed Wilson estimate to a fixed multiple of $g^2$ while explicitly leaving the critical bare mass undetermined. Neither source proves the physical root has $\delta=O(a^4)$, nor proves a nonzero leading $g^2$ coefficient for the exact coupled response. If an eventual certified trajectory has $\delta\asymp g^2$ and $g^2\asymp 1/\log(1/a)$, this bound decays to zero because $a^{-4}/\log(1/a)\to\infty$. If instead the same-regulator root happens to have $\delta=O(a^4)$, it would apply. No running-coupling replacement is assumed in the finite theorem.

## Exact original-denominator cancellation target

Let $\mu_+$ be the original gauge law weighted by the positive Pfaffian $P(+\delta,U)$ and normalized by $Z(+\delta)$. For $\delta>0$ let
$$
 R(U)=\frac{|P(-\delta,U)|}{P(+\delta,U)}\in[0,1],
 \qquad h(m)=\partial_m\log Z(m).
$$
In the pinned canonical transfer normalization, the mass derivative counts the hole weights from differentiating the complete exterior factor; the projection and regulator are unchanged. It is well-defined on the real window because the physical thermal trace is positive. The exact same-law identity is
$$
 \log\frac{Z_{\rm abs}(-\delta)}{Z(-\delta)}
 =
 \underbrace{\int_{-\delta}^{+\delta}h(m)\,dm}_{\text{physical trace response}}
 +
 \underbrace{\log\mathbb E_{\mu_+}R}_{\text{mass-reflected determinant weight}}.
$$
Replacing the second term by zero loses the cancellation sought at continuum scale. A sufficient concrete alternative is to bound their **sum** by a volume-uniform constant; separate $O(V)$ inequalities are not enough.

One reduction uses the exact mass-reflection Gram order. Set $G_+=D_{+\delta}^*D_{+\delta}$, $K=\operatorname{Re}D_0$, and $L=4\delta G_+^{-1/2}KG_+^{-1/2}$. At each field $0\preceq L\preceq I$ and
$$
 R=\det(I-L)^{1/4}\le \exp[-\delta X],
 \qquad X=\operatorname{Tr}(KG_+^{-1}).
$$
This remains true when $L$ has eigenvalue one (then $R=0$). Thus it suffices, for example, to verify real constants $C_1,C_2$ independent of the cutoff such that
$$
 \int h(m)\,dm-\delta\mathbb E_{\mu_+}X\le C_1,
 \qquad
 \log\mathbb E_{\mu_+}e^{-\delta(X-\mathbb E_{\mu_+}X)}\le C_2 .
$$
They would give $Z_{\rm abs}(-\delta)/Z(-\delta)\le e^{C_1+C_2}$. The second is a true lower-tail/Laplace bound under the **same** positive reflected-mass weight, not a pure-gauge or unsigned Pfaffian substitute. Jensen gives the wrong direction for that upper bound. Even this sufficient route may still be too crude: linearizing the determinant drops higher-order extensive terms, which may need cancellation too, so the exact identity above is preferable where possible. No uniform bound for either displayed term is asserted.

For a useful readout under $\mu_+$, direct differentiation while the positive Pfaffian is invertible gives
$$
 \mathbb E_{\mu_+}X
 =2h(+\delta)-\delta\,\mathbb E_{\mu_+}\operatorname{Tr}(G_+^{-1}).
$$
This checks the normalization and links the criterion to the actual inverse-density spectrum; it does not bound that spectrum. If one instead seeks the expectation of the original hole number to replace $6V$, it would require controlling this same physical trace under the actual mass interval, not merely excluding saturated sectors from the Fock algebra.

## Actual flat-family obstruction to discarding the reflected weight

On identity adjoint links with the original thermal antiperiodic seam, the Pfaffian is strictly positive at both nonzero masses in the window. In fact the conclusion holds for any independent fundamental center dressing of those links. The full Pfaffian is the product over all spin-free site-color modes of
$$
 b(p,m)=(m+W(p))^2+\sum_\mu\sin^2p_\mu,
 \qquad W(p)=\sum_\mu(1-\cos p_\mu).
$$
Each spatial mode with $\cos p_1\le0$ has $W\ge1$, so $b(p,+\delta)-b(p,-\delta)=4\delta W\ge4\delta$. Because $W\le8$, $\sum\sin^2 p_\mu\le4$, and $\delta\le1/2592$, one has $b(p,+\delta)<69$. If the first spatial period is at least three, at least a third of its momenta obey this condition: the number is $\lfloor3N/4\rfloor-\lceil N/4\rceil+1\ge N/2-1$ for $N\ge6$, and is $2,3,2$ for $N=3,4,5$. All other momenta are arbitrary; the three color copies give at least $V$ such modes. All remaining ratios are at most one. Hence on this actual family,
$$
 R\le(1-4\delta/69)^V\le e^{-4\delta V/69},
 \qquad \operatorname{sgn}P(-\delta,U)=+1.
$$
Thus an exponentially small mass-reflected weight is compatible with a strictly positive sign **at each of those fields**. The example does not identify the full thermal average sign. It shows exactly why dropping $R$ while seeking a globally nonextensive normalization bound can discard an extensive cancellation even in a completely sign-safe physical field family.

### Exact arithmetic controls

~~~python
from fractions import Fraction as F
d=F(1,2592)
assert (8+d)**2+4<69
for n in range(3,401):
    # π/2 ≤ 2πk/n ≤ 3π/2
    k=sum(n<=4*j<=3*n for j in range(n))
    assert k>=n//3 and 3*k>=n
assert (F(2591,2593)**486)>F(68728,10**5)
print("exact 69 bound, 398 momentum-count checks and finite reflection threshold: pass")
~~~
