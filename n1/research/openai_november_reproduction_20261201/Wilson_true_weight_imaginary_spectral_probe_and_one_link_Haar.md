# Exact real-weight Wilson spectral probe and certified one-link Haar measurement

This concerns the physical Hermitian Wilson–Dirac matrix \(H=\gamma_5D(m,U)\) on the original four-dimensional AP lattice at the already chosen real \(m\) and \(\beta_N=4\log N\). It is not the odd-lane transfer or graded Hamiltonian. It gives an exact non-Pf-neutral trace/mixed measurement and a practical, certified true one-link Haar step. It does not report a completed ambient integral or a low spectral sign.

## The probe changes only the reader, never the real source measure

Let \(M_0=CD,\ p_0=\operatorname{Pf}M_0\), and introduce the pseudoscalar spectral probe
\[
 M_z=C(D-z\gamma_5)=C\gamma_5(H-zI),\quad p_z=\operatorname{Pf}M_z.
\]
The matrix is genuinely skew for each complex \(z\): since \(C^T=-C\) and \(\gamma_5^T C=C\gamma_5\), the added \(C\gamma_5\) term is skew. For \(z=i\eta,\eta>0\) and real gauge links, \(H-i\eta\) is invertible, hence \(p_{i\eta}\ne0\) and \(\|(H-i\eta)^{-1}\|\le1/\eta\). Determinant and Pfaffian identities with the original orientation give
\[
 \operatorname{Tr}(H-z)^{-1}=-2\,p'_z/p_z,\qquad
 \left|p_{i\eta}/p_0\right|
   =\prod_j (1+\eta^2/\lambda_j^2)^{1/4}\quad(p_0\ne0).
\]
The original raw **signed** trace is therefore \(-2p_0 p'_{i\eta}/p_{i\eta}\), and the raw original signed mixed clover-source probe with \(Q_{LR,z}=p_z\,j_L M_z^{-1}j_R\) is \(p_0Q_{LR,i\eta}/p_{i\eta}\). Use \(|p_0|\) instead for the original absolute law comparison, and retain \(Z_{\rm abs}/Z\) on converting. In particular neither \(Q_{LR,i\eta}\) alone nor an annealed differentiation of \(p_{i\eta}\) measures the desired original-law current. A deformed pseudoscalar determinant changes the law unless the exact quotient is included.

One nonnegative absolute-law statistic with a direct meaning is
\[
 \mathcal R_\eta =
  \mathbb E_{\mathrm{abs},0}\operatorname{Tr}(H^2+\eta^2)^{-1}
  =\eta^{-1}\operatorname{Im}\mathbb E_{\mathrm{abs},0}
       \operatorname{Tr}(H-i\eta)^{-1}.
\]
It upper bounds the actual integrated density near zero:
\(\mathbb E_{\mathrm{abs},0}\#\{|\lambda|\le\eta\}\le2\eta^2\mathcal R_\eta\).
More strongly let \(\sigma=(\Lambda\epsilon/n)^{1/2}\) be the proved Gaussian effective Chebyshev width. The actual filtered inverse trace needed in the two-clock bound is at most
\[
 2\mathbb E_{\mathrm{abs},0}\sum_j
             \frac{\sigma^2}{|\lambda_j|(\lambda_j^2+\sigma^2)}
 = \frac4\pi\int_0^\infty
    \frac{\sigma^2}{\sigma^2-t^2}
       [\mathcal R_t-\mathcal R_\sigma]\,dt .
\]
Here \(r_n(x)\le2e^{-x/\sigma^2}\le2/(1+x/\sigma^2)\). The displayed difference quotient is nonnegative (its continuous value at \(t=\sigma\) uses the exact resolvent derivative), as follows pointwise from \((\lambda^2+t^2)^{-1}(\lambda^2+\sigma^2)^{-1}\). The finite-volume equality uses Tonelli and \(|p_0|\|H^{-1}\|\) bounded by the original polynomial Pf cofactor; zero-weight singular configurations may be defined via that same algebraic extension. This is a **rigorous trace upper enclosure** of the original Gaussian low moment, not an equality with the Gaussian nor a signed mixed source. A finite grid with \(t\) bounded away from zero does not certify the small-\(t\) tail without a further exactly normalized inverse-moment/occupancy estimate. Large \(t\) tail is harmless with the known dimension and \(t^{-2}\) decay of \(\mathcal R_t\), while the expression has no actual pole at \(t=\sigma\).

As a separate optional upper comparison, \(\partial_\eta\log|p_{i\eta}|=(\eta/2)\operatorname{Tr}(H^2+\eta^2)^{-1}\ge0\) pointwise. Thus \(\mathcal R_\eta\le 2(\partial_\eta\int e^{-S}|p_{i\eta}|)/(\eta Z_{\mathrm{abs},0})\), by \(|p_{i\eta}|\ge|p_0|\). This is only a one-sided auxiliary partition inequality, not a proposed Pf-neutral estimator.

## Exact one-link conditional factorization with the original sign

Fix any genuine fundamental link, condition on the others, and Haar-disintegrate its coset and uniform angle \(\theta\) as in the actual one-link spin-body theorem. The complement of the chosen link is not assumed flat. The only Wilson weight left in its conditional integral is the true incident factor \(w(\theta)=e^{-\beta S(\theta)}\), with \(S\) a constant plus first harmonic in the fundamental circle; its derivatives are uniformly bounded. The original signed integral of the probe has precisely one factor \(p_0(\theta)\), not \(\lvert p_{i\eta}(\theta)\rvert\) or a product of weights.

The actual two endpoints have together 24 spin-color rows; the directed hopping update factors through 12 spin-color channels using the exact \(P_\mu^\pm\) projectors. At \(i\eta\) a real exterior reference angle \(\theta_*\) always has invertible \(H_* -i\eta\), so exact Woodbury expresses every other shifted inverse with a \(\le12\)-channel compression and selected solves from the one true exterior; charge conversion to \(M_z^{-1}\) is fixed and local. For a source disjoint from the varied link's clover stencils the exact same left and right readers can be reused; otherwise carry their explicit original link dependence. For trace, the relative spectral resolvent update similarly uses the small compressed \(Y(H_*-i\eta)^{-2}X\) by cyclicity, but the **absolute baseline trace** \(\operatorname{Tr}(H_*-i\eta)^{-1}\) is not determined from those same few selected solves and must be independently calculated or certified.

For the signed real weight choose any reference angle with \(p_0(\theta_*)\ne0\), unless the entire fiber vanishes. There is an exact polynomial support-Pfaffian identity without choosing any square-root branch. If \(M(\theta)=M_*+X B(\theta)X^\top\), with supported \(X\) into the two canonical site/spin/color endpoints (it may use all \(k\le24\) support coordinates) and skew \(B\), then
\[
 \frac{p_0(\theta)}{p_0(\theta_*)}
   =(-1)^{k(k-1)/2}\operatorname{Pf}
     \begin{pmatrix}
        X^\top M_*^{-1}X & I_k\\
        -I_k & B(\theta)
     \end{pmatrix}.
\]
To verify it eliminate either the original \(M_*\) block or the invertible \(2k\) auxiliary block \(\begin{psmallmatrix}0&I\\-I&B\end{psmallmatrix}\) in the augmented skew matrix with cross-block \((X,0)\). Its original orientation is \((-1)^{k(k-1)/2}\); no invertibility of \(B\) or of \(M(\theta)\) at the target is required. Thus this 48-or-smaller Pfaffian carries the actual sign exactly through any real zero. The constant reference sign matters when combining different external fibers in the whole signed law. The independent sharp one-link quartic/center parity then permits five exact real angular evaluations to reconstruct \(p_0\) instead, with the same orientation. Squaring any of these expressions and taking a positive square root is not an equivalent signed measurement.

## Certified angular integration on that actual Pf-weighted fiber

Let \(Z_{e,\mathrm{abs}}=\int w(\theta)|p_0(\theta)|\,d\theta\) on the same exterior fiber, nonzero (otherwise ignore that fiber in the absolute normalized law). Put \(r=c(1+\beta)^{-1/2}\) small. For \(\theta_0\) real and \(|y|\le c'r\),
\[
  |w(\theta_0+iy)p_0(\theta_0+iy)|/Z_{e,\mathrm{abs}}\le C/r .
\]
Indeed \(S\) is real analytic with uniformly bounded complex second derivative in a fixed thin strip, so \(\operatorname{Re} S(\theta_0+iy)\ge S(\theta_0)-Cy^2\), since the linear term is purely imaginary. On a favorable real half-arc \(0\le t\le r\), the slope of \(S\) along that direction is nonpositive at the center and \(w(\theta_0\pm t)\ge c_1 w(\theta_0)\). In the local rational tangent-half-angle chart the actual \(p_0\) is a bounded-degree rational polynomial with denominator uniformly comparable to one. Fixed-degree polynomial \(L^1\) norm equivalence after scaling to a unit real half-interval controls its value at any complex scaled point of bounded modulus by the same real-arc integral divided by \(r\), with uniformly bounded Jacobian and denominators. This proves the displayed analytic envelope for the true normalized product, even if \(p_0(\theta_0)=0\) or the conditional exterior is badly conditioned. No Pf inverse or sign cancellation was used in the bound.

A single complex-angle increment has \(\|H(\theta_0+iy)-H(\theta_0)\|\le C|y|\) because only fixed-norm local hopping blocks vary. Thus for \(|y|\le c''\eta\), \(\|(H(\theta_0+iy)-i\eta)^{-1}\|\le2/\eta\). The actual literal clover source coefficients have the same bounded finite-range polynomial upper normalization on this small strip (continue its defining link expression, not naive pointwise complex conjugation; on the real circle this agrees). With \(h=c_2\min\{\eta,(1+\beta)^{-1/2}\}\) the entire angular integrand divided by \(Z_{e,\mathrm{abs}}\) is periodic analytic on the strip with norm \(\le C\sqrt{1+\beta}\,J_L J_R/\eta\), where \(J_L,J_R\) are the corresponding literal source coefficient envelope bounds. The analogous trace probe has the extra full dimension \(12N^4\) unless an independently exact smaller trace reduction is supplied. Periodic equally spaced quadrature with \(K\) nodes has the exact Fourier alias bound
\[
 \frac{\left|N_{\eta,e}-\frac{2\pi}{K}\sum_{j=0}^{K-1}
      w(\theta_j)p_0(\theta_j)j_L(\theta_j)
      (H(\theta_j)-i\eta)^{-1}\gamma_5 C^{-1}j_R(\theta_j)\right|}
      {Z_{e,\mathrm{abs}}}
 \le \frac{C\sqrt{1+\beta}\,J_LJ_R}{\eta}
       \frac{e^{-hK}}{1-e^{-hK}} .
\]
Continuation of bars in a literal spin source means continuation of the actual real trigonometric row, so the anti-holomorphic notation on the real circle does not spoil the analytic strip. The same bounded-degree weight supplies a direct signed vacuum quadrature; if a conditional signed partition has severe cancellation it does not yield a stable separately normalized fiber ratio. For the full law, integrate the **raw** signed fiber numerator and vacuum or certify their weights, normalizing only at the legitimate final signed partition. In several coupled Haar links the above is a true one-link conditional integration; it is not independence or a product of separate post-Pfaffian link measures.

For the physical minimum \(N=36\) under current restrictions (even \(3\mid N\)), \(H\) already has 20,155,392 rows. The finite link compression and angle quadrature are meaningful on this volume, but do not remove the need to compute the selected full AP solves and the actual external Haar average. At \(\eta\) of order the Gaussian effective band \(\sqrt{\log N}/N\), the Fourier rate is \(h\asymp\eta\); no artificial fixed spectral floor has been introduced. This packet gives a stable certified primitive for any returned true conditional probe, not measured four-dimensional ambient numbers, a full spectral gap, or a score increase.

## Exact signed mixed regulator error at the original real mass

Use both \(z=\pm i\eta\) with the same original \(p_0\), not independent complex-weighted samples. The average reader is \(H(H^2+\eta^2)^{-1}\), and the exact difference from \(H^{-1}\) is \(\eta^2/[H(H^2+\eta^2)]\), with the original sign on each spectral component. Thus the true ordered signed regulated mixed current plus its complementary **signed** integral is exactly the original. Its error admits the absolute trace upper bound
\[
 \left|J-J_{\mathrm{reg},\eta}\right|
 \le \frac{Z_{\mathrm{abs}}}{Z}J_LJ_R
 \frac{\sqrt{|B_L||B_R|}}{N^4}
 \mathbb E_{\mathrm{abs},0}\operatorname{Tr}
       \frac{\eta^2}{|H|(H^2+\eta^2)} .
\]
The inequality uses the same positive trace support bound and exact translation averaging on the true absolute law as the Chebyshev proof; the signed complement itself has not been replaced by a positive integral. The right trace is exactly the positive resolvent-difference integral above with \(\sigma=\eta\) and prefactor half. Hence a verified positive regulated **mixed** signal at the same chosen mass exceeding this bound would certify the true current. The N36 standalone positive trace datum only informs this error pipeline, not the sign of an unevaluated mixed numerator.

Separate exact algebra replay `check_Wilson_true_weight_spectral_probe_Pf_compression.mjs` passed 1,187 modular assertions with one singular reference skipped, covering the skew pseudoscalar probe, original Fourier projection, charged determinant and oriented real support Pf identity. The N36 interval trace and its full radial weighting are independently detailed in `Wilson_N36_one_link_true_weight_spectral_trace.md`.