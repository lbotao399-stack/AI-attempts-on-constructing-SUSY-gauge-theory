# Robust four-read Ward acceptance in the raw measurement space

Use the original four unmixed spin/clover norms at \(j=N/3-1\), the original signed vacuum, and both AP arcs. This is a finite-cutoff data acceptance procedure for the auxiliary heavy sign. The confidence object must refer to the **integrated oriented raw** mark vector \(m=(A_+,U_+,A_-,U_-)\) before its common positive vacuum division, in the same gauge-integration units. All entries and linear contrasts use the actual native sources. These are the four marks in [the one-clock theorem](../majorana_elimination/ward_four_one_clock_diagonals.md). No physically measured means are supplied here.

## A linear compiler for signed contrast directions

Let \(k=N-2j\), and suppress the spin label. In the dominant-normalized transfer spectral space, with \(q=e^{-E}\ge0\), the two diagonal moments are \((1,u)\) at degree zero and \((U_{-\sigma}/A_\sigma,A_{-\sigma}/A_\sigma)\) at degree \(k\), by coherent thermal adjunction. For any \(\zeta>0\) and \(p\in\{2,4\}\), put
\[
 T_p(q;\zeta)=c_p(\zeta)+d_p(\zeta)q^k,\qquad
 c_p=(1-p/k)\zeta^p,\qquad d_p=(p/k)\zeta^{p-k}.
\]
Then \(q^p\le T_p(q;\zeta)\) on the **whole** half-line by concavity of \(h^{p/k}\), including the backward oriented \(q>1\) states. Rational \(\zeta,\xi\) give rational coefficients. For one tentative directional lower ratio \(\rho\in[-1,1)\) put \(a=1-\rho,\ b=1+\rho\). Select \(0<t\le a/2,\ z\ge0,\ tz\ge1\). On the spectral integrand of \(x-\rho y\), subtract the positive matrix
\[
 \begin{pmatrix}t(1-q^2)^2&1-q^2\\1-q^2&z\end{pmatrix}.
\]
This leaves diagonals with powers \(q^2,q^4\) of nonpositive coefficients; replace those by their upper tangents to get two linear raw inequalities
\[
\begin{aligned}
 A_\sigma y_\sigma &\ge
 Y_\sigma(m):=(1-c_2(\zeta))A_\sigma-U_\sigma-d_2(\zeta)U_{-\sigma},\\
 A_\sigma(x_\sigma-\rho y_\sigma)&\ge D_\sigma(m)\\
 &:=
 [a-t-(a-2t)c_2(\zeta)-t c_4(\zeta)]A_\sigma\\
 &\quad+[b-z-bc_2(\xi)]U_\sigma
 -[(a-2t)d_2(\zeta)+t d_4(\zeta)]U_{-\sigma}
 -b d_2(\xi)A_{-\sigma}.
\end{aligned}
\]
Here the raw \(A_\sigma\) is the denominator for the native normalized \(x_\sigma,y_\sigma\); if \(P\) is written in normalized vacuum units, use its raw counterpart before comparing the products. The contrast test is unchanged after the positive vacuum division. Nothing requires forming quotients of noisy estimates or substituting squared conditional means for an independent-history product.

Require positive true vacuum and positive \(A_\sigma\) (verify separately or use the original native Gram). Certify \(Y_\sigma(m)\ge y_\sigma^*>0\) and \(D_\sigma(m)\ge0\) for both spins, allowing \(\rho_+\) or \(\rho_-\) to be negative. Then the original Ward identity gives
\[
 -P_{\rm raw}\ge \frac{(\rho_++\rho_-)y_+^*y_-^*}{4}
\]
when the ratio sum is positive. This is a raw certificate for the **numerator**. The determinant orientation still needs central mixed-source information.

## Fit the certificate after a simultaneous confidence region, not after scalar sign tests

Suppose a simultaneous region for the true raw means is \(m=\bar m+\mathcal C^{1/2}h+e\), \(\|h\|_2\le r\), \(|e_i|\le \epsilon_i\). This can be a validated statistical or deterministic region, including original vacuum coordinates if needed. For any coefficient vector \(c\), the uniform lower support is
\[
 c^\mathsf T\bar m-r\|\mathcal C^{1/2}c\|_2-\sum_i|c_i|\epsilon_i.
\]
For fixed positive rational tangent points in each spin, \(D_\sigma\)'s coefficients are **affine** in \((\rho,t,z)\). Each robust margin constraint uses a norm and an absolute-value epigraph, and \(tz\ge1\) is a rotated second-order cone. Hence one can search for the largest \(\rho_++\rho_-\) by a finite conic program; then round \(t,z,\rho\) to rationals with slack and check the entire support inequalities exactly or outward. A small scan of rational tangent points is allowed. This tuning can use the same region without a new confidence penalty because the region was simultaneous before the directions were chosen. Per-direction intervals found after adaptively searching data are **not** that region. The method permits correlated scale errors: if a major uncertainty direction is simply \(\bar m\), a factor uncertainty \(<100\%\) along it only proportionally reduces the margin. Independent per-component ratio intervals can lose that cancellation.

At a finite synthetic reflected \(N=36\) fixture, dominant point gaps use \(q_+=1/4,\ q_-=9/10,\ A_+=A_-=1\); each minority is the coherent reverse of the opposite dominant. The separate lower test on \(x_+\) is negative even when its feasible square is kept. Choose \(\rho_+=-1/2,\rho_-=3/5,\ \zeta_\sigma=q_\sigma,\xi_\sigma=1/q_{-\sigma}\), and \(t=\sqrt{u}/(1-s)\), \(s=q_\sigma^2\), with \(z=1/t\). All numbers are rational. The exact replay gives \(D_+>0.482,\ D_->0.075,\ Y_+>0.708,\ Y_->0.189\). Allowing one common multiplicative scale in \([2/3,4/3]\) and additional raw errors of \(10^{-10}\) per mark still certifies \(Y_+>0.47,Y_->0.126\), both \(D_\sigma>0\), and \(-P_{\rm raw}>0.00148\) in the stated units. These are **formal test data only**. Native estimator/signed uncertainty needs to be populated on the actual original heavy law, not inferred from this stress test.

[Exact tangent, PSD and simultaneous-region replay](check_ward_four_raw_contrast_compiler.mjs).
