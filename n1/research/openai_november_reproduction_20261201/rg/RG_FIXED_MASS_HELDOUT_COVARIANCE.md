# Cross-depth held-out drift on a common signed history

Use a common reference probability \(\mu\) and actual transported observables \((F_N,H_N)\), \((F_M,H_M)\); \(F\) is the vector of genuine gauge/wave appointments at a prescribed mass, \(H\) a distinct complete held-out Ward mark. Suppose the deeper normalized density is real \(r\), \(E_\mu r=1,\|r-1\|_2\le\rho\), and appointments fit \(E_\mu F_N=E_\mu(r F_M)\). Let \(d_F=E(F_M-F_N)\), \(d_H=E(H_M-H_N)\), \(C=\operatorname{Cov}(F_M,F_M)\), \(c=\operatorname{Cov}(F_M,H_M)\). Calibration requires \(E[(r-1)(F_M-EF_M)]=-d_F\), not zero when the marks themselves transport. It is incompatible with the stated density budget if \(d_F\notin\operatorname{ran}C\) or \(d_F^T C^+ d_F>\rho^2\). Otherwise held-out drift lies in the exact signed interval of center and radius
\[
d_H-c^TC^+ d_F,\qquad
\sqrt{(\rho^2-d_F^TC^+d_F)(\operatorname{Var} H_M-c^TC^+ c)} .
\]
Project \(r-1\) onto the centered calibration span; the fit fixes this projection. Cauchy–Schwarz on the orthogonal complement gives the bound, attained by either sign of the centered projected held-out indicator when its residual variance is positive. Degenerate zero variance gives a point. A positivity restriction would only shrink the feasible interval. Thus zero lying outside the interval is a falsifier, not merely a failed estimate.

This formulation requires the actual common comparison density, source/contact transport and covariance; fitting each depth independently supplies none of them. A wave-coordinate change that rescales marks by convention but has no physical effect cannot be treated as a Ward-correcting physical knob. No common trajectory or score gain is established.

## Two original determinants on one ball

Collect all real one-history cofactor entries into one vector \(X\), including all rows for the numerator and calibration determinant. The same projection gives the exact signed-allowable mean ellipsoid \(x_*+\Sigma_{\rm res}^{1/2}u,\ \|u\|\le R\), where \(\Sigma_{\rm res}\) is the covariance after projecting off the genuine appointments. Factorization of the original independent replicas uses a single such mean vector, not a separate error for each history. Both determinants are quadratic in \(u\). For a selected determinant sign \(s\), verify \(s\delta>0\) and \(\epsilon s\delta\pm P\ge0\) on the ball. For \(q(u)=u^TBu+2b^Tu+c\), the certificate
\[
\lambda\ge0,\qquad
\begin{pmatrix}B+\lambda I&b\\b^T&c-\lambda R^2\end{pmatrix}\succeq0
\]
proves nonnegativity; strict margin follows by subtracting it from \(c\). For \(R>0\) this is also necessary in the unrestricted signed model: solve the trust-region stationarity equation \((B+\lambda I)u_*=-b\) with \(B+\lambda I\succeq0\), \(\lambda(R^2-\|u_*\|^2)=0\). Above \(\max(0,-\lambda_{\min}B)\) the norm of that solution decreases continuously to zero; at a singular endpoint with finite limit use a null vector to reach the boundary if \(\lambda>0\). Completing the square gives the certificate. If \(R=0\), evaluate directly. For physical positive-density constraints this is generally sufficient only. No numerical or physical joint moment is supplied.
