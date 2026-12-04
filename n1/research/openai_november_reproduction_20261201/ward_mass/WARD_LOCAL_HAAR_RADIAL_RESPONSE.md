# Local signed Ward response from the actual SU(2) staple Hessian

Use undivided oriented native one-history cofactor readings \(f_i\), with original AP sources, signs and contacts, in the common-history flow. For its projected one-history influence \(h\), all exterior and other history expectations are fixed constants when varying the selected link. For the complete vacuum and two-source rows in WARD_NATIVE_ONE_LINK_CIRCLE_EXTRACTION.md, \(h\) is the restriction of a real polynomial of degree at most 26 in the fundamental quaternion: at most 12 internally affected adjoint pairs per Pfaffian monomial, plus at most two clover factors. Mass derivatives do not raise the degree. Keep this degree hypothesis where using a different row family. No division by the physical Pfaffian is permitted.

Freeze the other links. Write the conditional Wilson density \(w_\kappa(q)\propto e^{\kappa n\cdot q}\) on unit \(S^3\), with actual unit staple pole \(n\), \(\kappa=\beta|\mathrm{staple}|\), \(x=n\cdot q\). The circle note's conditional mean evaluates the full polynomial. For the **stiffness derivative** only the \(S^2\) latitude average \(\bar h(x)\) enters. A monomial in longitudinal and transverse components averages to zero if any transverse exponent is odd; otherwise its radial factor is \(x^a(1-x^2)^b\) times the corresponding rational \(S^2\) moment. Hence \(\bar h(1-y)=\sum_{j=0}^d c_j y^j\) exactly. Along a unit-speed geodesic from \(n\), the average over all unit tangent directions cancels the linear term and makes the quadratic coefficient \(\Delta_{S^3}h(n)/6\). Since \(y=1-\cos\theta=\theta^2/2+O(\theta^4)\), with nonpositive Laplacian eigenvalues on the sphere, \(c_1=\Delta_{S^3}h(n)/3\).

For \(Y=\kappa(1-x)\), the exact probability density for \(\kappa>0\) is proportional to
\[
 {\bf1}_{[0,2\kappa]}Y^{1/2}(1-Y/(2\kappa))^{1/2}e^{-Y}.
\]
Consequently the true conditional response is
\[
 \partial_\kappa \mathbb E_\kappa h
 =\operatorname{Cov}_\kappa(h,x)
 =-\sum_{j=1}^d c_j\kappa^{-j-1}\operatorname{Cov}_\kappa(Y^j,Y),
\]
with \(h,n\) fixed when differentiating. Each moment covariance is strictly positive by the independent-copy identity for two increasing functions. The correction factor multiplying the \(\Gamma(3/2,1)\) density differs from 1 by at most \(Y/(2\kappa)\) on the whole positive half-line (also beyond the cutoff). Its normalizing expectation is at least \(2^{-1/2}\Pr_{\Gamma(3/2,1)}(Y\le1)>0\) for \(\kappa\ge1\). This yields for each fixed \(j\)
\[
  \operatorname{Cov}_\kappa(Y^j,Y)=j(3/2)_j+O_j(\kappa^{-1})
\]
by comparing the first \(j+1\) moments; the exact Gamma moment is \((3/2)_j\). In particular
\[
 \left|\operatorname{Cov}_\kappa(h,x)+\frac{\Delta_{S^3}h(n)}{2\kappa^2}\right|
 \le C_d\,\kappa^{-3}\sum_{j=1}^d |c_j|,\qquad \kappa\ge1.
\]
This is a signed bound on the full conditional tangent, not on the magnitude of the vacuum alone. No Pfaffian inverses occur; at \(\kappa=0\) simply use the original polynomial covariance with the uniform \(S^3\) law in any chosen staple direction. The exact finite moments also give certified sign tests independent of the asymptotic if all \(c_j\) have known same sign. 6,144 exact radial, sphere-Laplacian and Gamma covariance identities were replayed (adjacent script).

## Exact separate exterior score

Choose any set of pivots with no shared Wilson plaquette. Condition on their common exterior, denoted \(e\); the pure Wilson integration anchor has the exact product of the physical one-link conditionals there. With ordinary \(\beta\)-variation the exterior staples fix \(n_\ell\) and \(\dot\kappa_\ell=|\mathrm{staple}_\ell|\dot\beta\); the centered total action score splits into \(\sum_\ell \dot\kappa_\ell(x_\ell-\mathbb E[x_\ell\mid e])\) and the exterior score. The latter is the centered derivative of the exterior weight **including all actual pivot partition factors** \(\int_{S^3}e^{\kappa_\ell n_\ell\cdot q}dq\). Thus \(\langle h,S\rangle\) is the sum of true signed local covariances and \(\operatorname{Cov}(E[h\mid e],S_{\rm ext})\). Local terms may first condition on all other pivots; the derivative of \(h\) itself, if the sources change, is retained separately in the contrast flow. No independent exterior approximation is made.

For strongly stiff pivots this reduces the local part to the leading signed sum of native Hessians weighted by \(-\dot\kappa_\ell/(2\kappa_\ell^2)\), with explicit higher-jet remainder. The remaining exterior term and weak-stiffness contribution are exact. To be useful for critical tuning, the aggregate jet and exterior budgets must be controlled relative to the **final original signed determinant/current**. Fixed-site bounded jets, gauge concentration, or the flat plaquette Hessian alone do not give that original-scale comparison; no score change.


## Optional direct integration by parts

Set \(p_\kappa(x)=\sqrt{1-x^2}e^{\kappa x}\), \(m_\kappa=E_\kappa x\), and
\[
 \tau_\kappa(x)p_\kappa(x)=\int_x^1(y-m_\kappa)p_\kappa(y)dy
                         =\int_{-1}^x(m_\kappa-y)p_\kappa(y)dy .
\]
This is nonnegative and vanishes at both endpoints. Integrating the latitude average by parts gives
\[
 \operatorname{Cov}_\kappa(h,x)
  = E_\kappa\!\left[\frac{\tau_\kappa(x)}{1-x^2}\,
         \langle\nabla x,\nabla h\rangle_{S^3}\right].
\]
For \(\kappa\ge1\), \(\tau_\kappa/(1-x^2)\le C/\kappa\) on \(x\ge0\), and it is bounded by \(C\) on \(x\le0\). Indeed \(c\le\kappa(1-m_\kappa)\le C\) by the Gamma-density comparison above. For \(0\le x\le m_\kappa\) use the integral from the left and \(p_\kappa(x-v)/p_\kappa(x)\le e^{-\kappa v}\sqrt{1+v/(1-x)}\); the integral is at most \(C((1-x)/\kappa+\kappa^{-2})\). For \(x\ge m_\kappa\) use the right integral and \(p_\kappa(x+v)/p_\kappa(x)\le C\) because \(0\le v\le1-m_\kappa\). For \(x\le0\) the left ratio is bounded by an absolute constant, giving \(\tau_\kappa\le C(1+x)\). This form handles differentiable source weights beyond polynomial restrictions; it still requires the original signed-phase weighted derivative and exterior response for physical use.
