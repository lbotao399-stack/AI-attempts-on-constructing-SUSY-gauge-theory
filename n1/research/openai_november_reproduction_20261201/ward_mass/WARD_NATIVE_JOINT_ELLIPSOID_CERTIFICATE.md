# Joint ellipsoid certificate for original Ward rows

Use the original one-history mean \(z\) from both physically independent copies and the audited signed contraction \(z^T Bz\), with \(B\) symmetric (for \(-P\), \(\widehat\delta\), or a predetermined calibrated combination). The original raw orientation, contacts and scales must already be present in \(B,z\). Suppose an independently validated envelope is \(z=z_0+Lu,\ \|u\|_2\le1\), possibly with rectangular or rank-deficient \(L\). The ellipsoid is on the *joint mean*, not a scatter ellipse of underlying histories, and not a fit to two conditioned exteriors.

Put \(Q=L^TBL,\ b=L^TBz_0,\ q_0=z_0^TBz_0\). The S-lemma with the strict interior point \(u=0\) gives the exact robust certificate
\[
 \min_{\|u\|\le1} z^TBz\ge\gamma
 \quad\Longleftrightarrow\quad
 \exists\lambda\ge0:
 \ \begin{pmatrix}Q+\lambda I&b\\b^T&q_0-\gamma-\lambda\end{pmatrix}\succeq0.
\]
Sufficiency follows by testing on \((u,1)\) and adding \(\lambda(1-\|u\|^2)\). The dimension-zero case uses \(q_0\) directly. If the matrices and \(\gamma\) are rational and \(\gamma\) is strictly below the optimum, a **rational strictly positive-definite** verifier always exists. Indeed use a real semidefinite certificate at a slightly higher margin \(\gamma+\varepsilon\), then increase its multiplier by \(\varepsilon/2\) while dropping the margin back to \(\gamma\); this adds \((\varepsilon/2) I\) and permits rational rounding. Near equality allow true PSD, not a strict determinant threshold, or lower the requested margin. Thus a numerical candidate multiplier can safely be converted to a rational certificate without taking the optimizer on faith. For a rational matrix the checker uses exact diagonal pivot/Schur complement: negative pivot fails; zero pivot requires its entire row and column to vanish by the two-by-two principal minors; otherwise descend on the exact Schur complement.

A diagonal or signed vacuum linear reader \(d^Tz\) separately has exact lower bound \(d^Tz_0-\|L^Td\|\) and upper bound \(d^Tz_0+\|L^Td\|\). For a nonnegative rational margin use a sign check and compare squared norms rather than rounding a root. An upper bound for the positive normalization \(Z\) gives a normalized lower determinant bound after division by \(Z^2\); neither a fitted normalization nor a positive quadratic margin establishes the needed physical linear constraints. When repeated pilots give only a justified coordinate box, enclosing it by a radius-\(\sqrt{d}\) ellipsoid in its actual \(d\)-dimensional parameter space is conservative. Preserve exact row relations as linear constraints, not by setting empirical eigenvalues to zero.

## Exact negative control against replacing the true ellipse by raw coordinate intervals

In oriented coordinates take \(\tau=(1+x,1+x+y)\), \(s=c=(1+x,1+x+y-(1+x)/100)\) with \(x=u_1/2,\ y=u_2/4,\ \|u\|\le1\). Both margins equal \((1+x)^2/100\) with exact minimum \(1/400\). At \(\lambda=1/400\) the certificate matrix in units of \(1/2000\) is
\[
 \begin{pmatrix}10&0&10\\0&5&0\\10&0&10\end{pmatrix}.
\]
It is genuinely singular at equality. The independent row-coordinate interval hull contains \(\tau_1=s_1=1,\tau_2=0.6,s_2=1.4\) and permits negative oriented margin, even though the inner affine geometry would not. The fixture is rational and does not represent a physical confidence bound. The finite N48 two-parent matched light-mass fit has an independently negative required physical electric diagonal at both masses; an ellipsoid invented around that fit cannot rehabilitate it. No new native sign, heavy endpoint, or score follows.
