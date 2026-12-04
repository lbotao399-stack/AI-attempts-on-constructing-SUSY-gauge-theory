# High-order one-source matching of the microscopic scalar contact

Use the same notation and inputs as RG_NATIVE_MESOSCOPIC_SIGNED_CONTACT. A higher-order source, formed **before** evaluating the native quadratic form, can reduce its scalar mismatch while keeping the same \(O(L^{-r})\) upper bound on the source's total variation. This does not use a signed combination of quadratic forms, so the full lower-form Hessian comparison still holds for the resulting real signed source.

Fix integer order \(r\ge1\) and a fixed accuracy order \(k\ge1\). For integer \(L\ge2\) let \(\ell_j=2jL\), \(1\le j\le k\), and
\[
 \alpha_j=\prod_{i\ne j}\frac{1-\ell_i^2}{\ell_j^2-\ell_i^2}.
\]
Real source coefficients centered at site \(x\) are given by the finite vector
\[
 a_L=\sum_{j=1}^k \frac{\alpha_j}{\ell_j^r}
                   (S^{jL}-S^{-jL})^r\delta_x,
\]
where \(S\) here is the displacement operator on scalar source *labels* in direction \(e_1\), not a gauge transport or replacement of the AP seam. Thus the physical source is one multiplication insertion \(A_L=\operatorname{diag}((a_L)_y I_3)\). It has radius \(rkL\) and \(\|a_L\|_1\le C_{r,k}L^{-r}\). Indeed \(\alpha_j\) are ordinary Lagrange basis values at \(y=(2L)^{-2}\in[0,1/4]\) for fixed nodes \(j^2\). The same proof holds if sites coincide; the final near-diffusive applications have \(2rkL\le\min(\epsilon\sqrt T,N/4)\).

After removing a phase of modulus one and \(i^r\) from the source Fourier multiplier, its real amplitude is
\[
 V_L(p_1)= p_1^r\sum_{j=1}^k\alpha_j\,u(\ell_jp_1/2),
 \qquad u(z)=\bigl(\sin z/z\bigr)^r.
\]
The microscopic scalar forward-difference amplitude is \(V_1(p_1)=p_1^r u(p_1/2)\) up to a harmless phase, even when \(r\) is odd. Taylor's formula gives an even degree-\(2k-2\) polynomial for \(u\) with error bounded by \(C_{r,k}|z|^{2k}\) globally on the real line (on \([-1,1]\) by smoothness, elsewhere by the bounded \(u\) and the polynomial). Lagrange exactness says \(\sum_j \alpha_j \ell_j^{2m}=1\) for \(0\le m<k\), so the first \(k\) terms of the two real amplitudes agree. Since \(|u|\le 1\), their squared amplitudes differ by at most \(C_{r,k} L^{2k}|p_1|^{2r+2k}\) pointwise. In the positive scalar torus convolution, the Gaussian moment of this power is \(O_{r,k}(J^2T^{-4-r-k})\) by the previous envelope. Therefore the actual scalar form \(D[A_L]\) has
\[
 |D[A_L]-D_1|\le C_{r,k}D_1(L^2/T)^k.
\]
Apply the same-history native pairwise marked estimate with original absolute measure \(\nu\): its total additive error on this source is bounded by \(C_{r,k} C_M f(0)^2 E_T L^{-2r}\) since \(\|a_L\|_1^2\le C_{r,k}L^{-2r}\). For any signed \(|\mu|\le\nu\) the result is
\[
 \left|\int\operatorname{Tr}(F_U A_L F_U A_L)d\mu
             -3\mu(1)D_1\right|
 \le C_{r,k} C_M D_1\left[(L^2/T)^k+(T/L^2)^rE_T\right].
\]
Choose \(L=\lfloor\sqrt{T E_T^{1/(k+r)}}\rfloor\) if that is at least two, otherwise use the original stride-one source with exact zero scalar mismatch. For \(E_T\longrightarrow0\) and \(T=\beta^\gamma,\;0<\gamma<1/2\), all near-diffusive and shrinking physical support conditions hold eventually. The error is \(O_{r,k}(C_M D_1 E_T^{k/(k+r)})\) in both regimes. For the fallback, \(T E_T^{1/(k+r)}<4\) directly yields the claim. Thus any fixed exponent strictly less than one can be reached by a sufficiently high but fixed accuracy order, with constants allowed to depend on that order. The theorem gives no uniform estimate as \(k\) grows with \(N\).

For the positive native absolute mark, the full scalar mass Hessian dominates the annulus evaluated at this **same** \(A_L\); no positivity of a difference of Hessians is assumed. A useful uniform sign/relative statement still requires a native comparable absolute mark mass. This is a genuine signed local lower-kinetic source, not the original native thin source's Hessian, a full Wilson–Majorana Ward contact, or a scoring result.
