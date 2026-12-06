# Same-law mixed L¹ pressure from exact contact derivatives on strongly convex retained references

This is a supplier for the native mixed-refresh inequality, not a claim that the canonical overlap reference is globally strongly log-concave. Use an actual product reference \(\mu=\otimes_i p_i\) at fixed exterior. Each good retained \(p_i=e^{-V_i}dg_i/Z_i\) may live on a smooth, geodesically convex admitted cap, with the Neumann diffusion \(L_i=\Delta-\nabla V_i\cdot\nabla\), provided the true \(\mathrm{Ric}+\nabla^2 V_i\ge \kappa_i>0\). Include only verified cap pressure and price the original exterior/shell complements separately. If only an L¹ Poincaré constant is known for a link, one can use that constant directly.

For scalar \(u\), \(\|Q_i u\|_{1,p_i}\le\pi\|\nabla_i u\|_{1,p_i}/(2\sqrt{\kappa_i})\), where \(Q_i=1-P_i\) is centering in that coordinate. To see this, differentiated heat-flow energy and the curvature bound give the reverse estimate
\[
 |\nabla P_t g|^2 \le \frac{\kappa_i}{e^{2\kappa_i t}-1}
    \big(P_t g^2-(P_t g)^2\big)
\]
using \(2\int_0^t P_s\Gamma(P_{t-s}g)\,ds=P_tg^2-(P_tg)^2\) and \(P_s\Gamma(P_{t-s}g)\ge e^{2\kappa_i s}\Gamma(P_tg)\). Convex Neumann boundary gives the needed favorable sign in the gradient estimate. Integrate by parts \(\int g(u-P_i u)\,dp_i=\int_0^\infty\int\nabla u\cdot\nabla P_tg\,dp_i\,dt\), with bounded smooth \(g\) and then duality. The gradient factor integral is \(\pi/(2\sqrt{\kappa_i})\). Only the semigroup test needs Neumann boundary; no boundary condition or nonvanishing of u is assumed. Extend by density to the applicable Sobolev class.

Choose fixed orthonormal left-invariant directions \(X_{i,a}\) on each SU(2) factor. Conditional Fubini and repeated one-link estimates imply, for any finite set T of distinct good links,
\[
 \|Q_T w\|_{1,\mu}
 \le \left(\prod_{i\in T}\frac{\pi}{2\sqrt{\kappa_i}}\right)
 \sum_{(a_i)}\big\|\textstyle\prod_{i\in T}X_{i,a_i}w\big\|_{1,\mu}.
\]
For the iteration, \(X_{i,a_i}\) commutes with \(Q_j\) for \(j\ne i\); the gradient's Euclidean length is at most the sum of the three absolute components. This deliberately allows a harmless dimension factor for fixed r and requires no same-link higher derivative estimate.

Write \(F\) for the actual signed native Haar density (with Wilson, collar, literal source and contact data), \(p\) for the product reference Haar density, and \(w=F/p\). Wherever \(p\) is positive on its cap, put \(\mathcal D_{i,a}=X_{i,a}-(X_{i,a}\log p_i)\). Since the operators for distinct links commute,
\[
 \big\|\textstyle\prod_{i\in T}X_{i,a_i}w\big\|_{1,\mu}
 =\int\left|\textstyle\prod_{i\in T}\mathcal D_{i,a_i}F\right|\,dg .
\]
This is EXACT on the common cap under the actual marked normalization, valid through zeros or sign changes of \(F\). Each \(\mathcal D_i\) differentiates all contact/source data and subtracts the actual one-link reference score. It does not insert an inverse Pfaffian or replace the original by its analytic envelope. The Haar integrals are truly weighted by the original density and its signed derivatives, not by independent original histories. If there is mass outside the reference support, the estimate alone does not compare it; its actual absolute marked mass must enter as a separate error.

On \(\kappa_i\asymp \beta\) and \(I_i=O(\beta)\), a sufficient normalized true r-link centered contact derivative bound averaged over selectable tuples is
\[
 \binom mr^{-1}\sum_{|T|=r}\sum_{(a_i)}
       \int\left|\textstyle\prod_{i\in T}\mathcal D_{i,a_i}F\right| dg
 \ \lesssim\ \|F\|_{1}\,\beta^{-r/2-2}(\log\beta)^{-r}.
\]
Indeed the \(\beta^{-r/2}\) from product L¹ contraction combines with the refresh scale \(\sigma^r\asymp(\beta\log\beta)^r\). This isolates a sharper true mixed finite-source pressure than applying Cauchy to each h-variation. It does not provide its quantitative PV/Ward cancellation, nor assert that one-link comparability or shell geometry imply the mixed supplier.

**Concrete native curvature test.** In a single-link staple-aligned coordinate on SU(2)\(\simeq S^3\) with the unit-sphere metric, the conditional Wilson factor is \(\exp(\beta h_e v_0)\). The height coordinate obeys \(\nabla^2v_0=-v_0 g\) (project the Euclidean height gradient onto the sphere and differentiate). Hence on a strict positively aligned cap \(v_0\ge c_0>0\), Wilson contributes exactly \(\beta h_e v_0g\) to \(\nabla^2 V_i\). A **verified one-sided** adverse curvature bound for the remaining literal reference factors of at most \((1-\delta)\beta h_e c_0\) gives \(\kappa_i\gtrsim \delta\beta h_e c_0\), allowing the above supplier. An absolute \(O(\beta)\) estimate with unknown constant, or a same-field \(O(\beta\log\beta)\) temporal average, does not by itself supply this signed inequality on the true conditional cap.
