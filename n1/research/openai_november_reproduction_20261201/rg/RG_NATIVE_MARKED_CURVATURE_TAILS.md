# Weighted curvature tails with native undivided contact marks on the same strict-strip history

Keep original \(4d\ SU(2)\) Wilson–Majorana at \(24\mid N,\ N\ge48,\ \beta=4\log N\), the original AP spin, native orientation and Haar convention. Work asymptotically in the fixed admitted **unblocked** angular mass strip, including its negative part. Write \(V_p=1-\operatorname{ReTr}U_p/2\ge0\), \(Z=Z_{\varnothing,s_0}>0\) in the convention of RG_NATIVE_STRICT_STRIP_CENTER_CHESSBOARD. For a fixed \(j\), \(M(U)\) is an undivided ordered Gaussian coefficient of \(2j\) gauge-dependent or fixed fermion row insertions, each bounded in the lattice component \(\ell^1\) norm. More generally take any explicitly ordered finite linear combination of such coefficients with uniformly bounded total absolute coefficient times row norm products. Coefficients can include same-history parallel transport, adjoint coefficients, or prescribed finite local derivatives/contact tensors if they satisfy precisely this norm budget. Do not replace any source sign by positive matrices. The absolute measure \(d\nu_M=e^{-\beta S(U)}|M(U)|\,dU/Z\) is for upper bounds only. Constant factors depend on these budgets and the strict strip, never on a chosen face mask. An extensive inserted sum should carry its actual deterministic coefficient budget.

## The attenuated bound applies to the actual marked Gaussian numerator

For any set \(P\) of distinct plaquettes, \(F_P=e^{\beta\sum_{p\in P}V_p}\) omits those terms from the original nonnegative Wilson action. The prior attenuation comparison shows that the positive angular restoration proof is uniform in \(P\): single-link staples still have norm at most \(6\beta\), the trial-direction forest argument and heat lower forms are unchanged, and fixed simultaneous angular flags still have product tails of order \(\prod_B e^{-c v_B}\), \(v_B\asymp\beta^2\). No reflection argument is applied to the marked Gaussian coefficient or to its absolute law.

For clarity, the same donor proof supplies the following undivided bound without a spectral gap assumption for the raw fermion operator at a given field. Let \(A_+=C D_+\) be the original onsite unitary charge-conjugation matrix times the angular augmented Dirac matrix (in the original real orientation), and \(H=\theta W+hI\) its positive Hermitian lower form, \(h\asymp1/\beta\). The covariant Wilson Laplacian \(W\) is scalar in spin and has orthogonal color transports. Its heat kernel diagonal is bounded by the scalar torus heat diagonal by the continuous-time random-walk path expansion, taking the norm of each unitary transport product before summing. In dimension four this scalar diagonal is bounded by \(C[(1+s)^{-2}+N^{-4}]\): periodizing the standard product one-dimensional walk kernel, or summing its elementary discrete torus Fourier Gaussian bound, gives this bound at all \(s\ge0\). Integrating against \(e^{-hs}\) shows \(\|H^{-1/2}e_{x,\alpha}\|^2\le C(1+1/(hN^4))\le C'\) for every site/component row. Thus \(\|H^{-1/2}r\|\le \sqrt{C'}\|r\|_1\), including transported, gauge-dependent or coincident rows. Charge conjugation is onsite unitary and commutes with the scalar-spin lower form, and the real-color lower form has the same bound under component conjugation. Accretivity gives \(\|H^{1/2}D_+^{-1}H^{1/2}\|\le1\), by taking inverse of the normalized matrix whose real part is at least \(I\).

The absolute Pfaffian of the projected inverse skew matrix for any \(2k\) inserted rows is bounded by the product of their lower-form weighted row norms. Indeed its square is the projected determinant, bounded by the product of the two exterior row volumes and the norm of the exterior power of the middle contraction, at most one. The exterior row volume is at most the product of row norms. This is a product bound uniform in \(k\), not the much weaker entrywise pair count. Expand the original Gaussian integrals around \(A_+\) by the exact exponential of the removed angular mass bonus. The bonus is block-diagonal on flagged sites \(E\), whose Grassmann polynomial has \(O(1)\) signed elementary pairs per site, each coefficient bounded by \(C\delta\) with \(\delta\asymp\beta^{-1}\). Expand this finite product; keep the prescribed original rows and orientations in every term. The preceding product bound on each cofactor yields
\[
 |M(U)|\le C_M p_+(U)\exp(C\delta |E(U)|).
\]
This has no division by the possibly zero raw Pfaffian. On every attenuated angular law,
\[
 \mathbb E_{+,P} e^{C\delta |E|}\le
 \prod_B \{1+(e^{C\delta v_B}-1)e^{-cv_B}\}\le 1+O(e^{-c'\beta^2}).
\]
Here the sum over subsets is dominated by product tails; there are at most \(N^4\) boxes. Constants are uniform in the face mask, and no loss exponential in the number of marked leaves is incurred as long as their stated fixed-order coefficient budget remains bounded. For the original absolute sea one can instead use its established absolute attenuation comparison. Normalized Wilson tag/noise kernels at fixed fine links can be appended without changing the argument, also if the row budget then holds pointwise in the primitive seeds. This applies to unchanged primitive laws, not to a new source-dependent or terminal Grassmann partition.

For a working \(b=3\) one-face tile class and any \(P\) in that class, the native signed all-AP chessboard and partition comparison therefore give
\[
 \int F_P\,d\nu_M\le C_M (2+\beta)^{C_3|P|}.
\tag{1}
\]
In detail the just-proved marked angular estimate is normalized by the same original \(Z\); uniform unmarked spin and sign restoration compare the angular attenuated partition ratio to the original all-AP signed ratio with bounded multiplicative cost. It is only that **unmarked** ratio on which the earlier reflection Schwarz and before-root volume estimate act. Constants in (1) include this fixed uniform cost.

## Arbitrary weights and arbitrary deterministic support

Use the \(L=6\cdot3^4\cdot2^4=7776\) original orientation/basepoint-residue/tile-parity classes, with fixed shifted tilings as in the earlier chessboard. Within a class the convex function \(\log\int\exp[\beta\sum_p u_p V_p]\,d\nu_M\), \(0\le u_p\le1\), lies below the corresponding convex combination of its vertex upper bounds: represent \(u\) as the mean of independent Bernoulli mask endpoints and use convexity of **log** moment. Thus (1) bounds its value by \(\log C_M+C_3\log(2+\beta)\sum u_p\). If the measure vanishes there is nothing to prove. Hölder across the \(L\) classes, including empty classes, on the actual positive finite measure \(d\nu_M\) now gives for all deterministic masks of nonnegative weights
\[
 \int e^{\sum_p t_p V_p}\,d\nu_M
 \le C_M\exp\!\left(\frac{C_3\log(2+\beta)}{\beta}\sum_p t_p\right),
 \qquad 0\le t_p\le\beta/L .
\tag{2}
\]
No factor of \((2+\beta)^{O(N^4)}\) appears after the chessboard root. The all-AP law itself may be signed; Hölder applies only to \(\nu_M\).

In particular, for nonzero \(a_p\ge0\), \(A=\sum a_p\), \(a_*=\max a_p\), and \(B_\beta=C_3\log(2+\beta)/\beta\),
\[
 \nu_M\!\left(\frac1A\sum a_p V_p>B_\beta+x\right)
 \le C_M\exp\!\left[-\frac{\beta}{L}\frac{A}{a_*}x\right],\qquad x\ge0.
\tag{3}
\]
The weighted effective number of faces is \(A/a_*\), without independence. For any finite family of potential same-history support sets, the same bound for minimum \(A/a_*\) sums over its cardinality, so gauge-adaptive selection **from that family** is allowed and explicitly pays its entropy. In particular support may be selected by a primitive tag history after draw, provided all possible supports are included in the family and the unchanged conditional primitive kernels were appended. If two independent native histories are used, apply the bounds in their separate slots; it does not provide a same-field replacement for a Ward product.

## Finite curvature contacts and contractible loop comparator

For every fixed \(r>0\), integrating (3) for one plaquette gives \(\int V_p^r\,d\nu_M\le C_{M,r}(\log(2+\beta)/\beta)^r\), uniformly in its location. Positive Hölder yields the expected analogous product, powers summing, for any fixed list of plaquettes, also when they repeat. Hence bounded finite covariant polynomial contacts that have \(k\) explicit factors \(I-U_p\) have absolute contribution at most \(C_{M,k}(\log(2+\beta)/\beta)^{k/2}\), since \(\|I-U_p\|^2=2V_p\) in operator norm for \(SU(2)\). Multiplying by bounded gauge factors or original centered source coefficients does not change this estimate. This is a statement on the raw contact scale relative to the original vacuum \(Z\), never on a separately normalized tiny current whose nonzero lower bound is missing.

For an ordinary rectangular contractible Wilson loop bounding \(n\) distinct faces in a spanning rectangle, ordered discrete non-Abelian telescoping writes its holonomy as the product of conjugated face holonomies or inverses. Orthogonality/unitarity and Cauchy–Schwarz give
\[
 \|I-\operatorname{Ad}U_{\partial}\|\le 2\sum_{p}\|I-U_p\|
 \le 2\sqrt{2n\sum_p V_p}.
\]
On the complement of the bad marked set in (3) at \(x=B_\beta\), the right side is at most \(4n\sqrt{B_\beta}\) and the bad marked mass is at most \(C_M(2+\beta)^{-C_3 n/L}\). For linear side \(\ell\) with \(n=O(\ell^2)\), this controls the same-history contractible loop near-flat approximation when \(\ell\ll(\beta/\log(2+\beta))^{1/4}\), for a specified or entropy-controlled family of rectangles. It covers no flat holonomy/noncontractible toron and is not uniform all the way to arbitrary macroscopic shells. Deep lifted covariance, the actual tuned mass outside the donor strip, and the signed current/determinant normalization required for a score change remain open.

The companion passed 3,072 exact integer checks of the finite entropy/Hölder, flag expansion, and discrete Cauchy–Schwarz arithmetic. The Gaussian and transfer bounds are analytic, not sampled physics.
