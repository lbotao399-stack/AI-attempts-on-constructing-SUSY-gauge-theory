# Native absolute-design lift: exact 50-node fluctuation certificate and parallel denominator averaging

Fix an actual exterior and staple-axis coordinate \(x\), and keep its true Wilson weight. Write \(\sigma\) for normalized Haar on the transverse \(S^2\), \(F(n)\) for the complete oriented row vector, \(A(n)=\sum_j\lambda_j|F_j(n)|\) for the original positive reference, and \(N=\int F\,d\sigma,\ a=\int A\,d\sigma\). This is a conditional statement, not a measure replacement. Assume the original separated rows have transverse degree at most ten. Include the original signed vacuum if it is used in the proposal, with its existing positive weight.

## Exact parallel design lift preserving the original reference

For a positive spherical design \((v_i,w_i)\) of strength ten, define
\[
 D(R)=\sum_i w_i A(Rv_i),\qquad \sum_iw_i F(Rv_i)=N,\quad R\in SO(3).
\]
Then \(E_R D=a\) under normalized Haar. In the reference law the physical transverse point \(n\) has density \(A(n)/a\). For any fixed integer \(M\ge1\), given that original point, choose a uniform slot \(J\in\{1,\ldots,M\}\) and \(i\sim w\); draw \(R_J\) along the normalized Haar coset \(R_Jv_i=n\). Draw every other \(R_k\) independently from Haar. Unconditionally within the exterior and \(x\) these orientations have density \(D_M/a\) against product Haar, where \(D_M=M^{-1}\sum_k D(R_k)\). This follows from Haar disintegration and summing the chosen slot and node. Thus one obtains an average of independent Haar denominators under the *base*, with correct size bias under the *original reference*. Averaging several independent size-biased denominators directly would instead use the wrong law. The one-history conditional row given the complete orientations is \(N/D_M\), the conditional expectation of the original \(F/A\); no other marginal changes. Independence of the two physical histories is retained by lifting separately.

For \(v=\sum_j\lambda_j|N_j|>0\) one has \(D(R)\ge v\) for every \(R\) by exact signed quadrature and the triangle inequality. This is a deterministic lower bound even when some pointwise vacuum or current vanishes; the vacuum term \(\lambda_{\mathrm{vac}}|N_{\mathrm{vac}}|\) alone suffices when certified positive. All quotients are measurable on the support. Relative to the full angular conditional \(N/a\), the excess covariance of lifted row equals
\[
 (N/a)(N/a)^T\, E_{\rm base}\frac{(D_M-a)^2}{aD_M}
 \ \preceq\ (N/a)(N/a)^T\,\frac{\operatorname{Var}_{R} D}{M a v}.
\]
Here the outer product inequality is PSD and independent of row signs. Compute a directed \(\operatorname{Var}_R D\) cap and certified lower \(a,v\) to obtain a rigorous size for \(M\) or to avoid extra solves when \(M=1\) already suffices. This is a bound on residual covariance at fixed exterior and \(x\); it neither changes ambient dependence nor promises an advantage per cofactor call.

## Measurable spectral screen for the actual 50-node design

Let \(A_\ell\) denote the orthogonal projection onto degree-\(\ell\) spherical harmonics using normalized sphere measure. With \(P_\ell\) the Legendre polynomial, one has the exact identity
\[
 \operatorname{Var}_R D
 = \sum_{\ell\ge1}\Omega_\ell\|A_\ell\|_2^2,\qquad
 \Omega_\ell=\sum_{i,j}w_iw_jP_\ell(v_i\cdot v_j),\quad 0\le\Omega_\ell\le1.
\]
Indeed \(E_R[Y_\ell(Rv_i) Y_m(Rv_j)]\) vanishes for distinct degrees by orthogonality of irreducible representations; within a degree, the addition theorem gives the invariant normalized kernel \(P_\ell(v_i\cdot v_j)\) times the sphere inner product. This is first checked on finite harmonic sums and then extends by \(L^2\) (the operator \(A\mapsto D\) has norm at most one by weighted Jensen/Haar invariance). In a real spherical harmonic basis \(\Omega_\ell\) is \(1/(2\ell+1)\) times the squared norm of the weighted design-evaluation vector, hence nonnegative; the upper bound follows from \(|P_\ell|\le1\). Degree 1 through 10 vanish by exactness, and all odd degrees vanish by antipodality. For the actual 50-node rule, \(\Omega_{12}=8238761/51749280\) and \(\Omega_{14}=2840663875/110205266688\). Its 2,500 ordered node pairs collapse to 18 distinct *squared* dot products, rational because the four orbit patterns use integer vectors divided by \(\sqrt{1},\sqrt{2},\sqrt{3},\sqrt{11}\). The accompanying exact replay computes every even multiplier through 32; no fitted spectra.

The variance cap can be obtained **without** exact integration of nonpolynomial \(|F|\). For any polynomial surrogate \(B(n)\) to \(A(n)\) with uniform error \(\|A-B\|_\infty\le\varepsilon\), one has
\[
 \sqrt{\operatorname{Var}_R D}\le
 \left(\sum_{\ell=12}^{\deg B}\Omega_\ell\|B_\ell\|_2^2\right)^{1/2}+\varepsilon .
\]
This is the \(L^2\) triangle inequality after orthogonal centering and Jensen contractivity; it needs no extra factor two. Construct \(B=\sum_j\lambda_j S_j C_m(F_j/S_j)\) with certified bounds \(S_j\ge\|F_j\|_\infty\), using the earlier even Chebyshev approximation \(C_m\) to \(|t|\) with error \(2/[\pi(2m+1)]\). If the signed vacuum is known nonnegative on this sphere, include it as its exact polynomial (including no approximation error). Its quadrature contribution is identically constant, so it strengthens the floor without increasing denominator fluctuation. The projected norms can be computed by polynomial sphere moments using
\[
 \|B_\ell\|_2^2=(2\ell+1)\iint B(n)B(m)P_\ell(n\cdot m)\,d\sigma(n)d\sigma(m).
\]
For low-order control, sum the corresponding finite \(\Omega_\ell\) spectrum or bound by its largest value in the relevant band; a degree-ten polynomial alone contributes exactly zero. Alternatively an already validated residual \(L^2(\sigma)\) bound can replace the uniform error via Jensen. All inputs must come from the true exterior conditional row tape; this theorem does not supply a native polynomial moment table, ambient sign, or score increase.

Replay uses exact rational weights and Legendre recurrences for the 50-node design and exact enumeration of size-biased lifts for several bounded denominator laws. It checks 2,617 assertions, including the inverse-denominator variance identity and the \(1/M\) bound. These latter fixtures are abstract, not native full-volume measurements.
