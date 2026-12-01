# Signed C14: spectral-flow exclusion retaining the Wilson kinetic term

Read this with the [reduced Laplacian crossing gate](c14_negative_sign_crossing_gate.md). Same original compact Wilson–Majorana thermal stencil and positive-mass Pfaffian orientation; no modification of the physical measure or its normalization. Only pointwise gates and exact reductions are proved.

## A stricter one-matrix test

On the orthogonal complement of the common spin-independent shift-fixed space, set $D_0=K+A$, $g_0=\sigma_{\min}(D_0)>0$, and $\delta=-m>0$. The massless exact parallel modes excluded here contribute an even Pfaffian zero, independently of the field. For every $0\le\lambda\le\delta$ the reduced block obeys
$$
 \sigma_{\min}(D_0-\lambda I)\ge g_0-\lambda .
$$
Hence $g_0\ge\delta$ excludes all interior sign-changing roots and certifies nonnegative endpoint sign; $g_0>\delta$ also certifies strict positivity. If the reduced space is empty the gate is vacuous. Since $g_0\ge\lambda_{\min}^{\rm red}(K)$ by accretivity, this improves the Laplacian-only gate, while still requiring one standard singular value computation. A lower bound can be supplied by a verified spectral estimate on $D_0^*D_0$; an ordinary floating eigensolver's output alone is not such a certificate.

The improvement is strict within the **actual** compact thermal regulator. On any configuration with each fundamental link chosen independently in $\{I,-I\}$, every adjoint link is the identity, irrespective of the fundamental action or its rough flags. Antiperiodic temporal period $N=256$ and periodic spatial directions give
$$
 \lambda_{\min}(K)=1-\cos(\pi/N),\qquad
 g_0=2\sin(\pi/(2N)).
$$
Indeed the flat massless block has squared singular value $2\sum_\mu u_\mu+2\sum_{\mu<\nu}u_\mu u_\nu$ for $u_\mu=1-\cos p_\mu$; it is minimized on the smallest temporal frequency and zero spatial frequencies. No exact parallel mode exists in this family. At $\delta=1/2592$ the first number is below $5/N^2<\delta$, whereas $g_0\ge 2/N>\delta$ by the chord estimate for sine on $[0,\pi/2]$. The signed gate certifies strict positive Pfaffian although the low-Laplacian necessary event fires on the whole family. The center choices need not be gauge-equivalent to identity in the fundamental representation. They are not claimed to form a positive-Haar-measure event.

## Reduce every possible odd crossing to a low-K effective block

Choose $\eta>\delta$ and let $P$ be the spectral subspace of the reduced $K$ below $\eta$, $Q=I-P$. The high block, off-diagonal block and low block are
$$
 H_\lambda=Q(K+A-\lambda)Q,\qquad
 B=PAQ,\qquad
 L_\lambda=P(K+A-\lambda)P .
$$
The high block obeys $\operatorname{Re}H_\lambda\succeq(\eta-\lambda) Q$, so $\|H_\lambda^{-1}\|\le(\eta-\lambda)^{-1}$ throughout the interval. Because $A^*=-A$, the other off-diagonal block is $-B^*$. The exact low effective matrix is therefore
$$
 S_\lambda=L_\lambda+B H_\lambda^{-1}B^*,
 \qquad
 \operatorname{Re}(B H_\lambda^{-1}B^*)
 = B H_\lambda^{-*} (\operatorname{Re}H_\lambda)H_\lambda^{-1} B^*
 \succeq0 .
$$
The full reduced determinant vanishes if and only if $S_\lambda$ is singular. More strongly, this reduction preserves Pfaffian crossing multiplicity: in a fixed real site-color eigenbasis of $K$, the low and high spaces include complete spin components and are preserved by the spin-only charge-conjugation matrix. Apply the skew-matrix Pfaffian Schur identity to $C(D_0-\lambda)$ in that basis. Its effective skew block is $C_P S_\lambda$; the high Pfaffian is nonzero throughout, and the fixed basis contributes at most a constant orientation. Consequently the full odd net parity equals the low effective odd Pfaffian parity over the interval.

For exclusion rather than parity computation, either of these sufficient checks is rigorous whenever verified over $[0,\delta]$:
1. $\sigma_{\min}(L_\lambda)>\|B\|^2/(\eta-\lambda)$ (compare the exact Schur correction in operator norm; low kinetic oscillation can matter).
2. $P(K-\lambda)P+(\eta-\lambda)BB^*/\|H_\lambda\|^2\succ0$ (use the displayed real-part identity and $H_\lambda^{-*}H_\lambda^{-1}\succeq I/\|H_\lambda\|^2$).

These are adequate but not necessary. If neither verifies and the direct $g_0$ test also fails, one can instead certify subintervals using the 1-Lipschitz property of $\sigma_{\min}(D_0-\lambda)$ around validated sample gaps; that property comes from subtracting a scalar times the identity between samples. The test does not force a global near-flat frame and applies unchanged to arbitrary real compact links.

## What one must control probabilistically

Write $E_g=\{g_0<\delta\}$. The physically relevant event remains odd Pfaffian parity, captured exactly by the effective block when desired. It is contained in $E_g$, which in turn is contained in $\{\lambda_1^{\rm red}(K)<\delta\}$. A volume- and cutoff-uniform absolute-Pfaffian-weighted bound $\mu_{\rm abs}(E_g)\le p<1/2$ would suffice for the physical average sign via $(1-2p)^{-1}$, but is not proved here. Positive local resolvent gaps with extra $Q^TQ$, counting unweighted eigenvalues, or a large number of accepted compact test fields do not supply this bound.

Exact rational check for the compact-family strict improvement:
~~~python
from fractions import Fraction as F
N, delta = 256, F(1, 2592)
assert F(5, N*N) < delta < F(2, N)
print(F(5, N*N), delta, F(2, N))
~~~
Observed: 5/65536 1/2592 1/128.
