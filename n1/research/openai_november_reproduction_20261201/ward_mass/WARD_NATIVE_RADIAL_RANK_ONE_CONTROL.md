# Rank-one radial control at the native heavy Ward conditional

Use the complete signed seven-vector of WARD_NATIVE_THREE_PULSE_FULL_RADIAL_ABSOLUTE, with the same native one-link measure and fixed exterior. Write \(\rho\) for the original folded Wilson radial probability, \(F(u)=\mathbb E[p\mid u]\), \(A(u)=\mathbb E[\sum_j\lambda_j|p_j|\mid u]\), \(a=\int A\,d\rho\), and \(I=\int F\,d\rho\). The sampling law is \(A\,d\rho/a\). Write \(A_0=v+\sqrt{u(1-u)}\,b\), with the certified signed vacuum polynomial \(v\) and \(b=\tfrac12\,10^{13}\sum_{j=1}^6\operatorname{sgn}(g_j)g_j\), and \(a_0=\int A_0\,d\rho\).

## A centered control in all seven components

Set \(c=I/a_0\), \(g=F-c A_0\). Then \(g/A\) has exact mean zero under the true radial law. Subtract it to get the unbiased vector \(cA_0/A=\mu L\), where \(\mu=I/a\) and \(L=aA_0/(a_0 A)\). In particular \(\mathbb E L=1\) and all conditional covariance is rank one, with \(\operatorname{Cov}(\mu L)=\mu\mu^T\operatorname{Var}L\). With \(\Delta=A-A_0\), direct centering gives the exact formula
\[
\operatorname{Var}(L)=\frac{a}{a_0^2}\left(\int \frac{\Delta^2}{A}\,d\rho-\frac{\left(\int\Delta\,d\rho\right)^2}{a}\right)
\le \frac{a E^2}{v_* a_0^2}.
\]
Here \(v_*=\min_{[0,1]}v\) can be replaced by the minimum Bernstein coefficient, and \(E\) is the unaveraged \(L^2\) bound from the previous certificate; Jensen passes it to the angle-averaged \(\Delta\). This uses the angularly integrated absolute denominator, not the signed vacuum in its place. It is an oracle radial estimate if the true \(A(u)\) is unavailable; the following lift avoids that oracle.

The two-history contraction is bilinear with its original orientation. For independent histories on the same exterior, after radial control its output is exactly \(q(\mu) L_1 L_2\) for either Ward contraction \(q\), and conditional relative variance at nonzero \(q(\mu)\) is \(\operatorname{Var}(L_1L_2)=2\operatorname{Var}(L)+\operatorname{Var}(L)^2\). For distinct exteriors, replace this by \(s_1+s_2+s_1s_2\) and retain each conditional vector. The exterior marginal is unchanged. Total covariance still contains covariance of the actual \(\mu\) across exteriors; this calculation supplies no bound on that term or on the unrestricted endpoint sign.

## Finite angular lift without evaluating the absolute angular integral

For a positive degree-ten exact spherical design \((n_i,w_i)\), choose a uniform orientation \(R\in SO(3)\) under the base law and put \(D(u,R)=\sum_i w_i\sum_j\lambda_j |p_j(u,R n_i)|\). Under the exact size-biased lift the joint law is \(D(u,R)\,d\rho\,dR/a\): at an original sample choose design index by \(w_i\) and a uniform rotation mapping that index to the sampled point. Then \(cA_0(u)/D\) is unbiased by the same cancellation and \(\operatorname{Var}(L)\le a\mathbb E[(D-A_0)^2]/(v_* a_0^2)\). The floor holds for every orientation by positive design weights and exactness of the signed vacuum polynomial. Setting \(B=\sqrt{u(1-u)}\,2b\) and \(d(R)=\sum_iw_i |(Rn_i)_1|\), Minkowski and Jensen give
\[
\|D-A_0\|_2 \le E+\sqrt{\mathbb E_\rho B^2}\sqrt{\mathbb E_R(d-1/2)^2}.
\]
The angular factor is bounded from the Legendre series with coefficients \(c_\ell=(2\ell+1)\int_0^1 tP_\ell(t)\,dt\) for even \(\ell\): orthogonality contributes \(c_\ell^2/(2\ell+1)\) times \(\sum_{ij}w_iw_jP_\ell(n_i\cdot n_j)\); the degree-ten exact modes vanish, and the remaining spectral tail after \(\ell=32\) is bounded by its unweighted energy. The radial factor is a polynomial moment under the original Wilson law. This is a finite estimator at fixed exterior; conditional integration and design rotation do not establish exterior mixing.

## Physical \(N=36\) replay and scope of the gain

On the same complete heavy three-pulse exterior as the prior calibration, the directed native radial replay uses 1,386 actual compressed AP cofactor solves, six exact Wilson radial Gaussian nodes and a degree-20 exact spherical rule. Source angular mean polynomials are reconstructed in degree at most five. If \(K=z^TF-c_zv\) and \(h=c_zb\) with \(c_z=z^Tc\), the centered square is \(\mathbb E_\rho[K^2+u(1-u)h^2-2Kh\sqrt{u(1-u)}]\). The folded Wilson square-root moments extend through degree nine. There is no radial sampling error in these polynomial and square-root moments.

For \(z=2B\mu\), the two first-variation (single-history) upper standard deviations of the **uncontrolled angle-averaged** radial rows are \(7.550\times10^{-52}\) for \(P\) and \(7.842\times10^{-52}\) for \(\widehat\delta\). The corresponding simpler uncentered estimates are \(1.4730\times10^{-51}\) and \(1.5312\times10^{-51}\). The conditional target means have magnitude about \(4.306\times10^{-52}\) and \(4.477\times10^{-52}\); merely centering the covariance bound does not make the physical radial fluctuation negligible.

With the **controlled** oracle angular denominator, the directed bounds \(E<1.27\times10^{-7}\), \(v_*>0.7607\), \(a<1.418\), \(a_0>1.4179\) give \(\operatorname{Var} L<1.51\times10^{-14}\) and same-exterior two-history relative RMS \(<1.74\times10^{-7}\), directly at the signed determinant scale. This last number is not the practical finite-design RMS: that additionally pays the angular \(d(R)\) fluctuation. The exact rank-one oracle/finite-lift identities also replay on 6,144 independent integer algebra checks.
