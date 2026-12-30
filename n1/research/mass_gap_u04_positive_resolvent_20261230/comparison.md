# The scalar comparison, singular slots and a single resolvent

The matrix proof is independent of dimension. For any finite square complex matrix $A$, use $h_i\ge0$ for the eigenvalues, with multiplicity, of $A^\dagger A$. Let $\rho_p(A,b)=\prod_i(h_i^p+b^{2p})^{1/(4p)}$ for $p\in\mathbb N_{>0}$. This is [`WardGram.pressure`](../mass_gap_u04_actual_ward_gram_20261230/README.md). All powers and roots below are real on nonnegative inputs.

### One slot

Put $j=p-1$, $L_j(x)=\sum_{a=1}^j x^a/a$, $H_j=L_j(1)$, $c_j=\exp(-H_j/2)$. On $[0,1]$,

$$
(1-x)^p+e^{-p H_j}x^p\le e^{-pL_j(x)}\le(1-x)^p+x^p.
$$

To see this, multiply $(1-x)^p+C x^p$ by $\exp(p L_j(x))$. Its derivative is

$$
p\,x^{p-1}e^{pL_j(x)}
\left(C\sum_{a=0}^{p-1}x^a-(1-x)^{p-1}\right).
$$

For $C=1$ this is nonnegative and the value starts at one. For $C=\exp(-pH_j)$ the expression in parentheses is increasing in the weak sense. At any chosen point its sign gives one of two arguments. If nonpositive, compare with the left endpoint on a decreasing interval. If nonnegative, compare with the right endpoint on an increasing interval. Both endpoints have value one. At $x=1$ any larger $C$ fails for the lower comparison. The proof includes $p=1$.

Sources · [polynomials](WardResolventSeries.lean) · [derivative](WardResolventSlope.lean) · [endpoint argument](WardResolventEndpoints.lean) · [unscaled form](WardResolventScalar.lean).

### Finite matrix

Take $t>0$, $x_i=t^2/(h_i+t^2)$, $R=t^2(A^\dagger A+t^2 I)^{-1}$. Evaluate

$$
X_j=\tfrac14\sum_i L_j(x_i)=
\tfrac14\sum_{a=1}^{j}\frac{\operatorname{Re}\operatorname{tr}(R^a)}a.
$$

Multiplication by $(h_i+t^2)^p$ in the scalar comparison followed by the product and the positive $4p$-th root yields

$$
\rho_p(A,c_j t)\le \rho_1(A,t)e^{-X_j}\le \rho_p(A,t).
$$

There is no division by $h_i$. In particular a zero slot contributes $x_i=1$. The resolvent formula proves continuity even at repeated eigenvalues, and the comparison has no dimension-dependent loss. For each fixed $p$ it needs a single shift $t$.

Sources · [product](WardResolventProducts.lean) · [trace identity](WardResolventTrace.lean) · [continuity](WardResolventContinuous.lean) · [field evaluation](WardResolventRead.lean).

### Exact positive probability

On the admitted original link configurations let $A=A_m$ be the ordered charge-conjugated matrix of $mI+(1-m)D$ with $D$ the half-overlap operator. The previously proved circle law gives $h_i=m^2+(1-m^2)\lambda_i$, where $\lambda_i$ are the eigenvalues of $D^\dagger D$. The ordered conjugation and charge matrix leave the multiset of singular values unchanged. Write $p_s(U)$ for the physical nonnegative Pfaffian at mass $s$. Then

$$
s=\sqrt{(m^2+t^2)/(1+t^2)},\qquad
\rho_1(A_m,t)=(1+t^2)^{N/4}p_s(U).
$$

This identity on the support is sufficient after multiplication by $g$. The total $Z_s=\int g p_s\,dU$ is strictly positive for $s>0$ on the even regulator. In particular $P_1(t)=(1+t^2)^{N/4}Z_s$. For every real center $q$,

$$
P_p(c_j t)\le P_1(t)e^{-q}\,\mathbb E_s e^{q-X_j}\le P_p(t).
$$

Here $\pi_s(dU)=g p_s\,dU/Z_s$ is the true positive link law. The expectation for $q=\mathbb E_s X_j$ is at least one by the tangent inequality for the exponential. A bound on that expectation still requires control of the prefactor. The [quadratic specialization](physical.md) separates its large elementary contribution directly on the physical mass path.

Sources · [integration](WardResolventIntegral.lean) · [mass change](WardResolventMass.lean) · [probability](WardResolventSea.lean) · [arbitrary center](WardResolventCenter.lean) · [mean lower bound](WardResolventMean.lean).
