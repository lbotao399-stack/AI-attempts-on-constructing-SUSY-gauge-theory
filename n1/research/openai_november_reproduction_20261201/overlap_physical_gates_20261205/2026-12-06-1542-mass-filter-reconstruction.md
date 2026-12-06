# Two exact native mass-scale reconstructions of the overlap pressure

Let \(D\) be the literal massless overlap matrix on an admitted history, \(D_m=mI+(1-m)D\), \(H=D^\dagger D\), \(x=m^2\). The overlap circle makes \(|D_m|^2=H+x(I-H)\), without approximation. Write \(h_i\in[0,1]\) for the eigenvalues of \(H\) counting only one from each skew singular pair, and \(n\) for that pair dimension. Write \(p_U(m)=|\operatorname{Pf}(CD_m)|=\prod_i [h_i+x(1-h_i)]^{1/2}\) for real mass. All pressures here are nonnegative scalars, not signed Ward marks. For each \(\mu\ge0\), let \(P_{\mu,k}(U;m)=\prod_i[(h_i+x(1-h_i))^k+\mu^{2k}]^{1/(2k)}\).

**Positive mass for \(k=1\).** Exactly
\[
P_{\mu,1}(U;m)=(1+\mu^2)^{n/2}\,p_U\!\left(\sqrt{\frac{x+\mu^2}{1+\mu^2}}\right).
\]
The factor \((1+\mu^2)^{n/2}\) is essential: at \(\mu\asymp N^{-1}\), \(n\asymp N^4\), its log is order \(N^2\). Remove it algebraically before estimating the IR response. The identity can be integrated against any one common nonnegative original history weight \(b(U)\), including one fixed absolute source/contact mark. The mark is not reevaluated at the shifted mass. With \(Z_b(y)=\int b(U)p_U(\sqrt y)\,d\nu(U)\) at unchanged Wilson–collar measure, the log derivative on \(y>0\) is
\[
\partial_y\log Z_b(y)=\tfrac14\,\mathbb E_{b,y}\operatorname{Tr}\frac{I-H}{H+y(I-H)}.
\]
The trace is over all complex dimensions, not skew pairs. The corresponding second derivative is \(-\frac14\mathbb E_{b,y}\operatorname{Tr}Q_y^2+\frac1{16}\operatorname{Var}_{b,y}(\operatorname{Tr}Q_y)\), \(Q_y=(I-H)[H+y(I-H)]^{-1}\). It is a response in the true same-history positive mass/Pf tilt; neither the unsigned packet law nor a different mass-dependent mark gives these response coefficients.

**Complex mass factorization for every integer \(k\ge1\).** Let \(\zeta_j^k=-1\), \(z_j^2=(x-\mu^2\zeta_j)/(1-\mu^2\zeta_j)\). For \(0\le\mu<1\), signs of square roots are immaterial after absolute values. Normality and chirality pair each nonreal \(D\) eigenvalue \(\lambda\) with \(\bar\lambda\), so their massive determinant factor is \(h+(1-h)z_j^2\). For real endpoints \(\lambda=0,1\) it is respectively \(z_j\) or 1 per complex dimension. Taking the absolute Pfaffian and the product over roots gives
\[
P_{\mu,k}(U;m)=(1+\mu^{2k})^{n/(2k)}
  \left[\prod_j|\operatorname{Pf}(C D_{z_j})|\right]^{1/k}.
\]
Equivalently group paired complex roots plus the real negative root when \(k\) is odd. For \(k=2\) this is one absolute Pfaffian at either complex-conjugate shifted mass times \((1+\mu^4)^{n/4}\), which has bounded log at \(\mu\asymp N^{-1}\). Just multiply \(h+x(1-h)-\mu^2\zeta_j=(1-\mu^2\zeta_j)[h+(1-h)z_j^2]\) pair-by-pair. This reconstruction does not identify \(\int |\operatorname{Pf}(C D_z)|\) with \(|\int\operatorname{Pf}(C D_z)|\); the former is needed for the positive filtered law. It applies through endpoint Pfaffian zeros and keeps sign/mark issues separate. Physical mass/source matching, actual cutoff-uniform log response, and the scored gate remain open.

Two grids with a total of 166,320 integer comparisons check the transformed spectral formulas (real mass \(k=1\) and conjugate factors \(k=2\)); those are algebraic replays, not a gauge integration.
