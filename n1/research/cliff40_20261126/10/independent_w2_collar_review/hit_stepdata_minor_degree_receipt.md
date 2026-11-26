# C15: exact source-degree invoices for the actual two-step complement

Scope: a deterministic, zero-mode-safe invoice for the quadratic part of the actual #167 two-step integrand, not an estimate of its gauge average. [Original first lift and sources, Eq. 29 and 36](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9ce8a0d8426c15488b61b60059a7ffa06b4021a0/n1/research/cliff40_20261126/14/ward_period/ward_period_conditioning.md#L520-L632); [joint second lift and genuine zeros](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a54dff69a2ec245bcd1b545d6e632b6b2b43f5cb/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md). Use the Schur complement \(S\) from eliminating **only** the invertible first block by a unit-determinant triangular congruence. Keep the first positive Pfaffian and both tagged kernels in the base density. Never use \(S^{-1}\). Gauge-dependent first-block source/contact factors stay attached to their exact monomials.

## All coordinate minors, including at joint zeros

Write \(s_1,\dots,s_n\) for the canonical singular pairs of the complex skew matrix \(S\) of size \(2n\). If \(2k\) coordinates \(I\) are omitted, \(c_I\) is the source coefficient \(\operatorname{Pf}(S_{I^c})\) with its ordered complement sign. Exactly:
\[
 \sum_{k=0}^n t^k \sum_{|I|=2k}|c_I|^2
 =\prod_{j=1}^n(s_j^2+t).
\]
Proof: the uncomplemented coefficients are the \((n-k)\)-th exterior power of the quadratic two-form divided by \((n-k)!\); complementing permutes coordinates and signs for this norm. Unitary skew congruence is unitary on this exterior power. In canonical skew coordinates each nonzero coefficient is the product of its occupied singular pairs; sum squares. No inverse or square-root branch enters. In particular \(r\) zero pairs make degrees \(0,2,\ldots,2r-2\) vanish; degree \(2r\) survives if the other pairs are nonzero. A vacuum zero is not a bound on that first surviving source degree.

For the actual ordered linear source row map \(Y\), the degree \(d=2k\) vector of this Gaussian factor is the exterior-map image. Its norm is at most \(\prod_{j=1}^d \sigma_j^\downarrow(Y)\) times the displayed degree norm. For a specific normalized source test wedge use the norm of its pushed wedge instead. This is a Euclidean degree norm, **not** the W5 labeled/support norm. For W5 retain the actual evaluation and label/support weights; first-lift source covariance, derivative, mixed-contact and reconstruction terms enter as exact multiplication/degree convolution. A full physical coefficient is not in general a bare minor.

## Same-law target without the extensive minimum-gap penalty

Order the singular pairs increasingly, fix \(1\le r\le n\), and set \(\Xi_r=\prod_{j>r}s_j\) as the common high-product density factor in the exact positive first-lift two-kernel measure \(\mu\). On a good, positively oriented event with gap \(g\), the vacuum contributes at least \(g^r\int_G\Xi_r\,d\mu\). On a bad slice with \(s_r\le b\) it costs at most \(b^r\int_B\Xi_r\,d\mu\) in absolute value; on rough slices use actual upper low-pair products, or a plain cap \(M^r\) if only \(M\) is known. Positive good mass minus absolute bad masses is a sufficient test for the physical signed denominator. All common second normalizations are unchanged. This replaces the crude comparison based on \(g^n\) with an obligation to measure the actual high-product-weighted good and bad masses, not just their probabilities.

For degree \(2k\), \(k\le r\), on a slice with \(s_{r+1}\ge h>0\) and \(s_r\le b\), group omitted pairs by the number \(j\) of omissions from the high block:
\[
 \|c_{2k}\|_2^2 \le \Xi_r^2
 \sum_{j=0}^{k}\binom{r}{k-j}\binom{n-r}{j}
                  b^{2(r-k+j)}h^{-2j}.
\]
Empty products are 1, and impossible terms are zero. When \(r=n\), there is only the \(j=0\) term and no high threshold. Without a positive certified \(h\), use the original polynomial coefficient without factoring \(\Xi_r\). The resulting tail integrals need the actual source maps, both kernels and the same physical denominator. This is not an estimate of those tail integrals, a source-restoration theorem or C15 closure.

Exact integer regression: **python3 -I -B hit_stepdata_minor_degree_receipt.py** computes every principal Pfaffian minor after three inter-pair rational orthogonal rotations, at full rank and two different nullities. It verifies the generating polynomial by degree and the sliced bound where \(h>0\). It tests the algebra, not the interacting Wilson average.
