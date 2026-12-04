# Native absolute-reference denominator fluctuation at a noncommuting slice

Use the genuinely noncommuting N36 heavy fixture of WARD_NATIVE_NONCOMMUTING_FULL_ANGULAR_PROJECTION at \(q_0^2=3/4,\ q_0>0\). The only sphere here is the variable link's transverse \(S^2\), with the original axial Wilson weight constant on this slice. Freeze both noncommuting spectator links and keep the original AP spin/cofactor contractions and all raw clover factors. Set \(A(n)=|p_{\rm vac}(n)|+10^{13}\sum_{j=1}^6 |p_j(n)|\) using the same fixed relative weights as the previous full sampler. Let \(a=\int A\,d\sigma\) and \(D(R)=\sum_i w_i A(R n_i)\) for the positive 50-node design and Haar rotations \(R\). This is the true absolute-reference denominator, not the signed Wilson-only mean, and \(E_R D=a\).

To measure its fluctuations rigorously, solve the original outward native \(36\times36\) cofactor system on an 11-node Gauss–Legendre times 21-node uniform azimuth grid. This grid is exact for angular polynomial degree at most 20: azimuthal summation removes all nonzero frequencies through 20, and all azimuthally surviving monomials are degree-\(\le20\) polynomials of the polar cosine. Isolate all five positive and their five negative Legendre roots by directed bracket sign changes, include the exact zero root, and normalize the standard positive derivative weights. The original raw currents have angular degree at most 10. Thus \(\langle p_j^2\rangle\) is evaluated without sampling, and the best pure \(n_1\) fit \(C_j=3\langle n_1 p_j\rangle\) and error \(e_j^2=\langle p_j^2\rangle-C_j^2/3\) are directed. Likewise \(v=\langle p_{\rm vac}\rangle>0\) and \(e_v^2=\langle p_{\rm vac}^2\rangle-v^2\). The unequal tilt of the real component is not integrated in this fixed-radial calibration.

Pointwise modulus is 1-Lipschitz on real inputs and \(v>0\). Therefore with \(C=10^{13}\sum_j|C_j|\) and \(E=e_v+10^{13}\sum_j e_j\), one has
\[
 \lVert A-(v+C|n_1|)\rVert_2\le E, \quad
 a\in[v+C/2-E,\ v+C/2+E].
\]
The measured intervals yield \(C\simeq2.17086218031546,\ E<3.569\cdot10^{-7}\), \(v\simeq0.934994513753458\). Thus on this slice the denominator is, to high certified \(L^2\) accuracy, the sum of a constant and a single absolute dipole mode. No assumption on absolute row polynomial degree is made. In fact two true rotated design denominator values are distinct: \(D(I)\simeq2.00702595672\) and \(D(R_{3/5,4/5})\simeq2.01450128082\), with the same signed angular mean on both rotations.

For \(|t|\) on \([-1,1]\) with normalized uniform law, compute \(a_\ell=(2\ell+1)\int_{-1}^1 |t|P_\ell(t)\,dt/2\) by exact polynomial integration. The design annihilates the centered modes through 10. For the actual 50-node harmonic multipliers \(\Omega_\ell=\sum_{ij}w_iw_jP_\ell(n_i\cdot n_j)\), addition and orthogonality under rotation give
\[
 \sqrt{\operatorname{Var}_R D}\ \le\
 E+C\left[
   \sum_{\ell=12,14,\ldots,32}\Omega_\ell\frac{a_\ell^2}{2\ell+1}
   +\left(\frac13-\sum_{\ell=0,2,\ldots,32}\frac{a_\ell^2}{2\ell+1}\right)
 \right]^{1/2}.
\]
The directed bound is `sd(D) < 0.008861` and `2.02042524 < a < 2.02042597`. The final remainder uses \(0\le\Omega_\ell\le1\); using the full degree-10 Legendre tail instead gives the weaker bound \(0.025704\). The error \(E\) remains a valid standard-deviation bound because the average of rotated evaluation operators is a contraction from angular \(L^2\) to Haar rotation \(L^2\), by Jensen and the uniform one-node marginals.

## Correct weighted-lift significance

Since \(A\ge |p_{\rm vac}|\) and the signed vacuum angle mean is the same for every design rotation, \(D(R)\ge v>0\). If the physical absolute sampler is lifted as specified in WARD_NATIVE_ROTATING_DESIGN_ABSOLUTE_PROJECTION, the size-biased reference is \(D(R)dR/a\) and the projected reading is \(N/D(R)\) for the exact signed angular vector \(N\). Its excess covariance over full angular conditioning is exactly
\[
 (N/a)(N/a)^T E_{\mathrm{Haar}}\frac{(D-a)^2}{aD}
 \ \preceq\ (N/a)(N/a)^T\frac{\operatorname{Var}_{\mathrm{Haar}}D}{av}.
\]
For this actual slice the excess coefficient of the rank-one matrix is at most `4.156×10⁻⁵`; an exact (M)-orientation version divides this bound by (M). This comparison is relative to the **conditional** true signal, not the full physical signed signal after mixing exteriors. A finite product of native independent copies can use the same lift without changing the target mean. Nothing assumes exact knowledge of the absolute angular normalization, and no typical-exterior, full-volume mixing, or official score claim follows.
