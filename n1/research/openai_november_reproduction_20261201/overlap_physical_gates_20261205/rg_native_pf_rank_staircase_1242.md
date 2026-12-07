# Native adjoint overlap: endpoint sewing with a rank staircase

This uniform bound concerns the massive AP Pfaffian distortion under sparse link changes. It uses neither a gapped interpolation nor a changed clock. The endpoints may have an arbitrary common frozen exterior.

## Estimate

Normalize the two actual Hermitian adjoint Wilson kernels by the same fixed upper spectral bound: \(A=H/\Lambda,\ B=H'/\Lambda\). Assume both spectra lie in \([-1,-g]\cup[g,1]\) for fixed \(0<g<1\). Write \(r=\operatorname{rank}(B-A)\), \(\epsilon=\|B-A\|\). The AP time boundary is fixed. For \(0<m\le1\) use the original physical normalization
\[
 D_m=mI+(1-m)\tfrac12(I+\gamma_5\operatorname{sgn} A).
\]
Use primes at the second endpoint. There is a volume-independent constant \(C_g\) such that
\[
 \big|\log|\mathrm{Pf}(CD'_m)|-\log|\mathrm{Pf}(CD_m)|\big|
 \le C_g r\,[\log(1+a)+\log^2(1+a)],\qquad
 a=(1-m)\epsilon/m .
\]
In nearest-neighbor adjoint SU(2) Wilson, changing \(K\) links affects two spin-color blocks per link, giving \(r\le24K\). The operator change obeys \(\epsilon\le C\max_e\|U'_e-U_e\|\) by uniform row and column bounds on the finite stencil; AP signs have norm one.

## Proof

For \(q=1-g^2<1\) the binomial series
\[
 \operatorname{sgn} A=A\sum_{n\ge0}c_n(I-A^2)^n,\qquad
 c_n=4^{-n}{2n\choose n}\le1
\]
converges in operator norm, and likewise for \(B\). Its truncation \(p_d\) has degree \(2d+1\). Telescoping each monomial places the range of \(p_d(B)-p_d(A)\) in \(\sum_{j=0}^{2d}B^j\operatorname{Ran}(B-A)\). Its rank is at most \((2d+1)r\).

Approximate the difference, not the two signs separately. For \(T_A=I-A^2,\ T_B=I-B^2\), both norms are at most \(q\). The difference of the \(n\)-th terms before multiplication by \(c_n\) has norm at most \(\epsilon(q^n+2nq^{n-1})\), with second summand zero at \(n=0\): use \(\|T_A-T_B\|\le 2\epsilon\) and telescope the powers. Summing the tail gives
\[
 \|\operatorname{sgn}B-\operatorname{sgn}A-[p_d(B)-p_d(A)]\|
 \le C_g\epsilon e^{-c_g d}.
\]
The full difference is bounded by \(C_g\epsilon\) by the same series. The singular-value min-max bounds the first \(r\) singular values by \(C_g\epsilon\), and successive groups of \(2r\) by \(C_g\epsilon e^{-c_g d}\) for \(d=0,1,\ldots\). The \(r=0\) case is immediate.

The unitary \(\gamma_5\operatorname{sgn} A\) gives \(\sigma_{\min}(D_m)\ge m\), and likewise for \(D'_m\). Apply the staircase to \(X=D_m^{-1}(D_m'-D_m)\); multiplication by the inverse costs at most \(m^{-1}\) on each singular value separately. In finite dimension \(|\det(I+X)|\le\prod_j(1+s_j(X))\): expand the determinant in exterior-power traces, bound each by the respective nuclear norm, then sum the elementary symmetric polynomials. Repeat after swapping the endpoints. The absolute log determinant ratio is bounded by
\[
 Cr\sum_{d\ge0}\log(1+C_ga e^{-c_g d}).
\]
For \(a\le1\) use \(\log(1+z)\le z\). For \(a>1\) split at \(\lceil c_g^{-1}\log(1+C_ga)\rceil\), bounding the first part by its length times \(\log(1+C_ga)\) and the tail by a geometric series. The Pfaffian absolute log ratio is half the determinant ratio: the charge conjugation matrix \(C\) is unchanged and both \(CD_m\) are in the native skew convention. In the positive-mass orientation the estimate applies to the weights directly.

## Native sewing consequence

At probe masses \(m_j\asymp N^{-1}\) fixed products and ratios of positive massive Pfaffian factors have logarithmic distortion \(O(K(1+\log N)^2)\) for arbitrary admitted changes, and \(O(K)\) for changes of size \(O(N^{-1})\) per link. There is no volume-additive error. If all touched plaquettes at both endpoints stay in a fixed smaller collar, the smooth collar contributes \(O(K)\) and Wilson action contributes \(O(\beta K)\) to the log ratio; at the original \(\beta_N=4\log N\) the combined distortion remains \(O(K(1+\log N)^2)\). Without this tighter collar assumption retain the actual touched collar ratio. Unchanged exterior faces cancel exactly.

One conditional application does **not** need a smaller collar for every possible assignment. Fix the exterior of \(K\) links \(S\). Suppose there is a product Haar cap \(B_S\) of coordinate radius \(\delta\), every point of which stays in a fixed smaller collar at the touched faces. Suppose the intended conditional law has a fixed product of uniformly gapped massive Pfaffian factors and their inverses at \(m_j\asymp N^{-1}\), and that all admitted assignments share the endpoint kernel gap. For any cap assignment \(u\) and any admissible assignment \(v\), the positively normalized touched gauge factors are bounded below by \(e^{-C K(1+\beta)}\) at \(u\) and above by one at \(v\); all untouched factors cancel. The two-endpoint estimate then gives the pointwise ratio lower bound \(w(u)\ge e^{-C K(1+\log N)^2}w(v)\) at the native coupling. Integrating the two variables separately proves the genuine normalized conditional probability
\[
 \mu_G(B_S\mid U_{S^c})\ge
 e^{-C K(1+\log N)^2}\operatorname{Haar}_{S}(B_S)
 \ge e^{-C'K(1+\log N)^2-3K\log(1/\delta)}
\]
for \(\delta\) sufficiently small. Here a different exterior-dependent cap center is allowed; a measurable family is needed for any further exterior averaging. This removes a bulk entropy comparison for a prescribed repair on a good exterior, not the problem of proving such exteriors support the physical source.

The estimate does not supply an admissible gluing map and its Haar mass, stability of physical clock/source overlaps, control of the massless or exact-kernel reduced Pfaffian, or a change of score.
