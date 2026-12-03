# The shared-face six-link Ward-local heavy family has both target signs

Let \(3\mid N\), \(t=N/3\), \(m=-1/2\), and \(\beta=4\log N\). Use the original source at clock zero and the centered sink stencil at \(t\), with the original AP seam. Start with the [favorable perpendicular three-link conditional](WARD_HEAVY_PERPENDICULAR_CONDITIONAL_ASYMPTOTIC.md) at \((0,0,1),(t-1,0,1),(t,0,2)\), in (time, spatial position, axis) notation. Also vary
\[
 (t-2,2e_2,1),\qquad (t+2,0,2),\qquad (t+2,e_1,2).
\]
Freeze all other links to identity. All six links range over their **entire** Haar supports. The extra earlier link produces an electric leaf at clock \(t-1\); both late links produce electric leaves at \(t+1\). They are thus new actual Ward producers, not remote spectators.

The two late parallel bonds are opposite sides of one spatial Wilson plaquette in plane \(12\). They share precisely this one plaquette, and no other pair of active links shares a face. Conditional on the flat exterior, the pure Wilson measure is therefore four independent \(6\beta\)-tilted one-link factors, times the exact two-link factor
\[
 \rho(q_a,q_b)\propto
 \exp\!\{\beta(5q_{a,0}+5q_{b,0}+q_a\cdot q_b)\}.
\]
In particular, the pair's joint law is **not** replaced by two independent single-link factors. There is no extra interpolation, branch weight, or cap in the integral. The full fermionic cofactor and signed vacuum still couple all six links, as in the original Wick computation.

With the favorable three-link normalization
\[
 \mathcal A_N=(3/(4\pi))^{9/2}2^{-3t}t^{-11/2}N^{-3}(2\beta)^{-2},
\]
the full conditional signs satisfy
\[
 \frac{P_{\rm raw}}{\mathcal A_N^2}\longrightarrow-\frac{21766144}{15},
 \qquad
 \frac{\widehat\delta_{\rm raw}}{\mathcal A_N^2}\longrightarrow+\frac{42737664}{45},
 \qquad Z_{\rm raw}\longrightarrow1 .
\]
Both desired signs therefore hold together on this genuine six-link conditional at every sufficiently large admitted period (without an explicit starting period).

## Undivided source suppression, then the native small-angle limit

The exact source argument of the favorable perpendicular family does not depend on the enlarged finite sink support. The source spatial profile sums to zero in each magnetic plane and its color pin is axial for the original source quaternion. Any Wick contraction of that pin with a local source hopping update vanishes exactly by the transverse color of that update. Consequently each surviving term contains a spatially differenced long covariance at this pin for **all** six link values. With \(\lambda_t=(3/(4\pi))^{3/2}2^{-t}t^{-3/2}\), each cubic term is bounded by \(C\lambda_t^3/t\), apart from the common volume factor. The source angular averaging eliminates the one-bridge grade exactly: the local source vacuum is angle-invariant, and the isolated one-pin color transforms as an adjoint vector without any orientation selected by the independent source law. All higher odd bridge grades cost \(O(\lambda_t^5/t)\) by finite Wick degree and the bounded free gap. These estimates use the bare cofactor polynomial so they hold even where the actual gauge-dependent Pfaffian vanishes. The spatial-difference estimate holds uniformly on every displacement in the enlarged finite stencil, including the shifted earlier link. Thus higher angular terms cannot leak an unsuppressed \(O(\lambda_t^3)\) contribution when \(\beta=4\log N\).

At each measured sink clock and site the clover pin in this geometry uses, to first order, the oriented vector of a single active link. The new early leaf at \(t-1\) uses the earlier endpoint temporal orientation \(-\operatorname{Im}q/4\); the new late leaves at \(t+1\) each use \(+\operatorname{Im}q/4\). The only plaquette with two active links occurs at time \(t+2\), outside the measured magnetic clocks. Thus there are no hidden first-order mixed pin terms; even if expressed by the full clover polynomial, its expansion has exactly these linear leaves. In cubic grade the one surviving source dress produces the old scalar asymptotic \((2\beta)^{-1}\) after angular averaging and the old epsilon contraction. At the sinks the coefficient at order \(\beta^{-1}\) comes from the products of one pin linear in \(v_j=\operatorname{Im}q_j\) and one linear oriented Wilson update in \(v_i\). The zero-order dress coefficient has zero integral against the odd pin, because the exact normalized positive Wilson law is invariant under simultaneous sign reversal of the imaginary vectors. All other corrections after the common source scalar and \(\lambda_t^3/t\) are removed have integral \(O(\beta^{-3/2})\) by the fixed finite polynomial, Taylor bounds, and Gaussian concentration. Compact bad caps are exponentially small in \(\beta\) against the same uniform polynomial bound. In the cap, \(q_0=\sqrt{1-|v|^2}\), and both singleton and pair Wilson energies vanish quadratically with positive-definite Hessians at their unique maxima \(q=I\). This justifies the Gaussian second moments without assuming physical Wick covariance or Pfaffian independence at finite \(\beta\).

The late pair has tangent precision matrix \(\begin{pmatrix}6&-1\\-1&6\end{pmatrix}\) for each of the three color directions. Its exact leading second moments are \(\beta^{-1}\begin{pmatrix}6&1\\1&6\end{pmatrix}/35\). Compared with the original \(1/(6\beta)\) singleton variance per direction, the coefficients are \(36/35\) on the diagonal and \(6/35\) off diagonal. Cross terms between different Wilson components vanish at this order because each normalized component has zero linear mean and the factors are independent. Crucially both ordered off-diagonal pair contractions are included, not set to zero.

## Exact signed spin coefficients

Use the AP saddle, spatial-difference Green limits, and oriented spin compiler of the perpendicular three-link analysis. The same \(-\tfrac12\) sea trace contact and open inverse contribution are kept. The [exact Gaussian-integer verifier](verify_heavy_ward_local_shared_face_graph.py) extends the previous calculation by separating the position of the linear hopping insertion from that of the clover pin. For the early shifted producer at \((t-2,2e_2,1)\), its same-link spin pair before angular division by \(36\) is \((98304,49152)\). For each of the **four ordered** combinations of late dressing position \(0,e_1\) and late pin position \(0,e_1\), the spin pair is exactly \((48,0)\) before the same angular division. The exact replay tests all five original coefficient pairs as well as these five additional pairs. Gaussian-integer matrix arithmetic is bounded and exact; the discrete signed axes reproduce the only surviving rotation-invariant second moments.

Thus in \(\mathcal A_N\) units the early addition to \(E(t-1)\) is \((8192/3,4096/3)\). The late addition to \(E(t+1)\) is
\[
 (4/3,0)\big(2(36/35)+2(6/35)\big)=(16/5,0).
\]
The original \(B(t-1)=(0,1024)\), \(B(t)=B(t+1)=0\), and \(c=G(t)=(1024/3,512/3)\) stay unchanged at leading order. With the original centered rows,
\[
 b=(B(t+1)-B(t-1))/2=(0,-512),\quad
 u=(E(t+1)-E(t-1))/2=(-21256/15,-2048/3).
\]
The unchanged wedges \(P=2(b_+u_- - b_-u_+)\) and \(\widehat\delta=-2(c_+u_-+c_-u_+)\) give the displayed rational constants. This comparison uses the determinant of already integrated one-history rows. The common signed vacuum tends to one by continuity of the uniformly bounded finite-rank Pfaffian polynomial at the unique flat maximum, so the signs persist after the physical vacuum division. For each sufficiently large fixed \(N\), the strict inequalities also persist on a small open neighborhood of the exterior by continuity of the compact conditional integrals. No dominance over other exteriors, or unrestricted heavy Haar sign, follows.
