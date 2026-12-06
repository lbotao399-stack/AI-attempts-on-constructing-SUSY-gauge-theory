# C15 full mixed ternary: surface flux plus true defect density

Use the actual full mixed Weyl ternary block averages and corresponding positive massless terminal scalar tilt. Let \(P\) be the full retained projection, \(\Gamma=\gamma_5\), \(A=D+\tau P\), \(B=\Gamma A\). On positive terminal Pfaffian support \(A\) is invertible, even if the base \(D\) is singular. The particle–hole representation in the raw-coefficient limit has correlation projection \(K_{\rm ph}=\Pi_-+\Gamma_P K\) with \(K=\tau(1+\tau)P A^{-1}P-\tau I_P\). This projection follows directly: write \(M=P A^{-1}P\), \(a=\tau(1+\tau)\). Using \(\Re A=D^\dagger D+\tau P\) and \(DA^{-1}P=P-\tau P A^{-1}P\) gives
\[
(\tau+\tfrac12)(M+M^\dagger)=I_P+aM^\dagger M .
\]
Then \(K^\dagger K=\Re K\) and \(K^\dagger=\Gamma_P K\Gamma_P\), so \(K_{\rm ph}\) is Hermitian and idempotent. Its identification with the actual determinantal occupation coefficients at singular base histories uses the positive-terminal-normalized massive Pfaffian limit, not an arbitrary radial limit. Off-diagonal cell-pair matrix norms equal those of \(a P B^{-1}P\) (unitary chirality factors do not affect the norms).

Let \(Q_{\rm bad}\) be the full site projection of the bad cells in the preceding local curvature capture estimate. Only as a deterministic comparator define \(A_*=A+\tau Q_{\rm bad}\), \(B_*=\Gamma A_*\). Then \(\Re A_*\succeq gI\) by capture and the spectral gap of \(B_*\) is at least \(g\); its inverse is uniformly exponentially local in cell distance by weighted conjugation. No probability measure on \(A_*\) is used. The resolvent difference compressed to \(P\) has rank at most \(\operatorname{rank}Q_{\rm bad}\) because it factors through the added support. Both compressed resolvents \(P(B-it)^{-1}P\) and \(P(B_*-it)^{-1}P\) have norm at most \(1/\tau\) by accretivity for every \(t>0\). Passing to zero in the fixed-terminal compressed limit gives
\[
\operatorname{rank}P(B^+-B_*^{-1})P\le\operatorname{rank}Q_{\rm bad},\qquad
\|P(B^+-B_*^{-1})P\|\le2/\tau.
\]
Thus the squared Hilbert–Schmidt norm of the residual is at most \(C\operatorname{rank}Q_{\rm bad}\). Its row/column squared norms are covariant under period-three coarse translations, including the AP seam rephasing. The unchanged scalar tilt has \(\mathbb E\operatorname{rank}Q_{\rm bad}/V\le C\log\beta/\beta\).

For a real coarse-cell test \(f\), the conditional variance of the signed local chiral occupancy (plus particles minus original minus particles) is exactly
\[
\tfrac12\sum_{ij}|f_i-f_j|^2\|(K_{\rm ph})_{ij}\|_Q^2.
\]
Use the projection covariance formula, with \(f_i\) repeated over a cell's charge pairs; converting back from holes adds only a deterministic constant. The exponential comparator and the path inequality \(\sum_x|f(x+r)-f(x)|^2\le |r|_1^2\sum_{\rm edges}|\nabla f|^2\) give the Dirichlet term. For the low-rank difference use \(|f_i-f_j|^2\le2(f_i^2+f_j^2)\) and translation covariance of the expected row/column squared norms. Hence
\[
\mathbb E_{\rm terminal}\operatorname{Var}(X_f\mid U)\le C\sum_{\rm edges}|\nabla f|^2 + C\frac{\log\beta}{\beta}\sum_{\rm cells} f^2 .
\]
For a block of side \(R\) this is \(O(R^3+R^4\log\beta/\beta)\) and for a smooth rescaled profile in \(d=4\), \(O(R^2+R^4\log\beta/\beta)\). Without block translation invariance the same rank bound gives a whole-volume or floated-anchor version, not a pinned row estimate. The law of total variance still adds the gauge variance of the conditional mean. This estimate is volume-uniform for the actual full mixed dictionary on its own exact positive physical scalar tilt; it does not cover arbitrarily sparse dictionaries, the gauge-mixture correction, or full C15.
