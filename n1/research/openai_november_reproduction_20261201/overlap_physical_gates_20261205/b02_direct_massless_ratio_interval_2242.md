# Direct bounded massless-ratio test without a massless inverse

Status: finite-cutoff certificate design. No native samples, numerical lower bound, or score claim.

Use the original massive law \(\mu_m\), including all admitted index sectors, as in the temporal-tree IID draft. With standard unitary \(C\) and the physical massive GW operator, set \(H_0=D^\dagger D\), \(H_m=m^2I+(1-m^2)H_0\). At fixed \(0<m\le1\) the ordinary positive readout
\[
 R_0(U)=\det[H_0 H_m^{-1}]^{1/4}\in[0,1],
 \qquad \mathbb{E}_{\mu_m}R_0=Z(0)/Z(m),
\]
holds including exact zeros. The product is Hermitian because \(H_m\) is a positive function of \(H_0\); only a massive inverse appears. In particular, an unresolved low eigenvalue need not be declared exactly zero or nonzero. This readout exchanges the positive-mass interpolation's extra evaluations and deterministic remainder for a spectral computation near zero; it does not improve the native gauge proposal's acceptance.

## Validated intervals

The scalar \(j_m(s)=s/[m^2+(1-m^2)s]\) is increasing on \([0,1]\), with slope at most \(m^{-2}\). Suppose enclosures for the complex eigenvalues of \(H_0\), counting multiplicities, after intersection with \([0,1]\), are \(a_i\le s_i\le b_i\) for \(i=1,\ldots,d\). Then
\[
 \left(\prod_i j_m(a_i)\right)^{1/4}\le R_0\le
 \left(\prod_i j_m(b_i)\right)^{1/4}.
\]
For factors in \([0,1]\), telescoping bounds the product width by the sum of the individual widths. Since \(x^{1/4}\) is \(1/4\)-Hölder with constant one there, the interval width is at most
\[
 \min\left\{1,\left(m^{-2}\sum_i (b_i-a_i)\right)^{1/4}\right\}.
\]
Widths at most \(m^2\delta^4/d\) therefore give deterministic absolute error at most \(\delta\), even on exact-index sectors. One may obtain the enclosures, for example, by a certified Hermitian spectral computation and a norm-error bound on \(H_0\) from a uniformly certified sign approximation on that admitted Wilson-kernel gap. The bound does not assert such a computation has been implemented. A small individual upper eigenvalue is also an immediate upper bound on the ratio to the fourth-root power.

With \(n\) accepted IID original-law draws, the sample mean's stochastic error is at most \(\sqrt{\log(2/\eta)/(2n)}\) at confidence at least \(1-\eta\), and the deterministic intervals widen this by at most \(\delta\). Neither spectral inversion of \(D\) nor separate sampling by topological sector is required. Unlike this direct test, the positive-mass interpolation can avoid resolving the whole low spectrum by using bounded randomized positive-mass traces; it remains useful when full spectral enclosures are more expensive. Neither procedure proves a cutoff-uniform lower bound just by returning positive output at a single cutoff.
