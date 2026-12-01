# All-direction matching of the compact flat scalar jet up to a winding bound

This addendum applies to the source-free, gauge-invariant input of the [flat compact response calculation](README.md), including the bare Wilson–Majorana input in the pinned parameter domain. Set the retained and original sources to zero. The calculated object is the logarithm of the unnormalized lifted density at zero retained field. The [original-variable coarse response](../stage40_followup_20261124/extraction/original_variable_coarse_response.md) supplies the complete compact Hessian, with its same-link contact, and gives the constant \(A=2Es^{-2}\) in (2) of the companion note. All four coarse periods are at least three.

We use link **midpoints** to define the off-grid Fourier interpolation. This defines a new set of twenty measured coefficients \(T^c\); it does not reuse the link-origin ray values. For every real \(p,v,t\) we obtain
\[
\begin{split}
 |D^c(tp,v)-D^c(0,v)-t^2 Q_{T^c}(p\wedge v)|
 \le |v|_\infty^2\big[
 19 (M_3+M_1/24)t^2 |p|_\infty^2
 +A b^{-4}t^4 |p|_\infty^4\big],                                     \tag{W1}\\
 M_n=2A e^{3b/4-bu/2}(2/b)^n,\qquad
 u=\max\{0,\tfrac12\min_i L_i-2\}.
\end{split}
\]
For fixed accepted one-step parameters the first coefficient decays exponentially with the shortest period. The actual quadratic residual vanishes identically on the twenty calibration rays by construction. The second bound holds on all rays and all volumes. Finite-volume holonomy and the undetermined four-form channel remain in the density.

## 1. The periodic Ward identity and its finite lift

Write \(h_{\mu\nu}(\bar r)=V_c^{-1}\sum_x H^{33}_{(x,\mu),(x+\bar r,\nu)}\) for the spatial average of (1) from the companion note. Place each periodic coefficient equally on all its shortest coordinate lifts \(r\) to obtain \(\widetilde h_{\mu\nu}(r)\). Exchange of the two derivatives gives \(\widetilde h_{\mu\nu}(r)=\widetilde h_{\nu\mu}(-r)\). For the absolute values and moment bounds, split occurrences before summing over the connected supports \(P\) as in that note. In particular
\[
            \sum_{\mu,\nu,r} e^{b|r|_1}|\widetilde h_{\mu\nu}(r)|\le A.   \tag{W2}
\]

Restrict the coarse links to one fixed Pauli subgroup. At zero original and retained sources, gauge invariance gives \(Z(a)=Z(a_e+\theta_x-\theta_{x+\mu})\) for \(e=(x,\mu)\), locally in the real angles. In the physical compact integral this follows by extending each coarse site rotation to a fine gauge change of variables with these values on the roots. The 81 open fine transports have the prescribed endpoint action. The normalized kernel denominator is invariant under these endpoint actions by invariance of its coarse-link Haar integral. The fine gauge action, gauge-invariant input, and lifted fermion quadratic form transform by the same change of variables; the adjoint/site Berezin transformations have unit determinant. Zero external fermion and source coordinates are fixed. Before differentiating one may therefore compare the two original compact integrals, regardless of gauge choices used to prove (W2).

Differentiate this additive angle identity once in a site parameter and once in a link argument. After the spatial average it gives
\[
        \sum_\nu[h_{\mu\nu}(\bar z-\hat\nu)-h_{\mu\nu}(\bar z)]=0
                    \quad\text{at each periodic }\bar z.                   \tag{W3}
\]
Define
\[
 d_\mu(z)=\sum_\nu[\widetilde h_{\mu\nu}(z-\hat\nu)-
                          \widetilde h_{\mu\nu}(z)].
\]
Its periodization is zero. When \(|z|_\infty<L_{\min}/2-1\), every argument \(z,z-\hat\nu\) lies strictly inside its coordinate half-periods. Each is the unique lift there, so (W3) gives \(d_\mu(z)=0\) pointwise. Each contributing lifted coefficient at a remaining \(z\) has \(|r|_1\ge u\). This last statement is used only after cancellations at the interior sites. It permits nonzero divergence near the boundary of the lifted box.

## 2. The midpoint phase and the zero momentum term

Set
\[
 H^c_{\mu\nu}(k)=\sum_r\widetilde h_{\mu\nu}(r)
           e^{ik\cdot(r+(\hat\nu-\hat\mu)/2)},\qquad
 D^c(k,v)=v^T H^c(k)v .
\]
Transpose at \(-k\) equals the matrix at \(k\), so the scalar contraction is even, also for complex-valued response coefficients. On allowed momenta this is the physical diagonal response with Fourier phases on the actual link midpoints. Define \(H_j^c(p)=[t^j]H^c(tp)\) and \(J^c(p,v)=v^T H_2^c(p)v\). For every occurrence in \(P\) one has \(|r+(\hat\nu-\hat\mu)/2|_1\le |P|\). The companion note's moment proof therefore gives
\[
 |J^c(p,v)|\le A b^{-2}|p|_\infty^2|v|_\infty^2,\qquad
 |D^c(tp,v)-D^c(0,v)-t^2J^c(p,v)|
       \le A b^{-4}t^4|p|_\infty^4|v|_\infty^2.                          \tag{W4}
\]

At every real momentum the identity of finite Fourier sums is
\[
 \mathcal L_\mu(k):=\sum_\nu H^c_{\mu\nu}(k)\,2i\sin(k_\nu/2)
           =e^{-ik_\mu/2}\sum_z d_\mu(z)e^{ik\cdot z}.                  \tag{W5}
\]
It follows from \(2i\sin(k_\nu/2)e^{ik_\nu/2}=e^{ik_\nu}-1\). It does not assume that an off-grid Ward identity vanishes.

Use the ordinary unnormalized monomial coefficient \(\ell^1\) norm of homogeneous polynomials in \(p_0,\ldots,p_3\), summed over output components. The multinomial theorem bounds the norm of \([t^n]e^{it p\cdot z'}\) by \(|z'|_1^n/n!\). For a contributing term of \(d_\mu\), \(z'=z-\hat\mu/2\) has \(|z'|_1\le |r|_1+3/2\). Charge a lifted \(\widetilde h_{\mu\nu}(r)\) at most twice. On \(|r|_1\ge u\), use
\[
 \frac{(|r|_1+3/2)^n}{n!}
   \le (2/b)^n e^{3b/4} e^{-bu/2}e^{b|r|_1}.
\]
Equations (W2), (W5) thus bound \(\|[t^n]\mathcal L(tp)\|_1\le M_n\).

At orders one and three the left side of (W5) gives respectively \(iH^c_0p\) and
\[
          iH_2^c(p)p-\tfrac{i}{24}H_0^c(p_0^3,p_1^3,p_2^3,p_3^3)^T.
\]
Consequently \(\|H_0^c\|_{\rm entry\,1}\le M_1\), and for the homogeneous cubic vector \(W(p)=H_2^c(p)p\),
\[
                           \|W\|_1\le M_3+M_1/24.                         \tag{W6}
\]
A finite-volume holonomy Hessian at zero momentum contributes to the cubic identity even when the periodic divergence vanishes exactly.

## 3. Quantitative reconstruction of the transverse part

Calibrate the twenty rays of the companion note using \(J^c\) in place of \(J\), with the identical normalization and representative \(T^c_{03,12}=0\). For the local curvature action \(S_T\), the flat Hessian starts at order two. Multiplying its link-origin matrix entries by \(e^{ik\cdot(\hat\nu-\hat\mu)/2}\) consequently leaves its order-two jet unchanged. Thus these midpoint measurements are also calibrated against the genuine plaquette actions, with the same individual bounds \(K,3K/2,17K/2\), \(K=A b^{-2}\). The coefficients of the interacting density itself can differ between the midpoint and origin conventions.

Write \(B(p,v)=J^c(p,v)-Q_{T^c}(p\wedge v)\). Expand in the 100 monomials \(p_i p_j v_a v_b\), with \(i\le j\), \(a\le b\). The 20 probes of \(B\) vanish by construction. For any biquadratic polynomial define \(F B=\sum_i p_i\partial_{v_i} B\). The 80 coefficients of \(FB\) are indexed by a sorted triple of \(p\) indices and one free \(v\) index. Since \(p\wedge(v+sp)=p\wedge v\) and \(H_2^c(p)\) is symmetric,
\[
                              FB=2v^T W(p).                            \tag{W7}
\]

For completeness the Ward map onto cubic vectors is surjective. Given any homogeneous cubic \(W_i(p)\), put \(C=\sum_i p_i W_i\) and
\[
 D_{ij}=\tfrac12(\partial_i W_j+\partial_j W_i)-\tfrac16\partial_i\partial_j C .
\]
Euler's identity at degrees three and four gives \(\sum_jD_{ij}p_j=W_i\). The symmetric quadratic matrix \(D\) realizes the prescribed vector. Thus the null space of \(F\) has dimension 20. The companion note proves that the wedge quadratics span a space of dimension 20 and that the chosen probes distinguish its elements. The linear map from biquadratics to their 20 ray values and 80 Ward coefficients is therefore invertible.

In these exact monomial normalizations, the largest column \(\ell^1\) norm of this inverse restricted to the 80 Ward columns is \(19/2\). The [rational checker](verify_ward.py) constructs the integer matrix directly from probe evaluations and monomial differentiation, inverts it over the rationals, and verifies all 80 inverse columns against the original matrix. Thus
\[
                 \|B\|_{\rm coefficients,1}
              \le (19/2)\|FB\|_1 \le 19(M_3+M_1/24).                   \tag{W8}
\]
Each monomial is bounded by \(|p|_\infty^2|v|_\infty^2\); (W4), (W8) prove (W1). The checker also tests periodized divergence, midpoint phase, and the nonzero cubic holonomy contact on five exact one-direction winding Hessians. Those fixtures test the algebra, independent of the interacting bound.

This estimate applies at a flat center for the gauge-invariant, source-free scalar Hessian. Contact-bearing marked responses remain in the companion note's complete coefficient bound; their Ward identities would include the transformations of the external insertions. This result does not determine sector weights, identify the infinite-volume limit of the coefficients, or control the nonlinear interacting action at arbitrary admissible coarse backgrounds in the required joint norm.
