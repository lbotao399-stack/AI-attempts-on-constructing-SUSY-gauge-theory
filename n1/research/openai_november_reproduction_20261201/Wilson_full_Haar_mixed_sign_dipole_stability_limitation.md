# Sharp angular cancellation and noncomparison of the true full-Haar mixed sign

This is a limitation of exporting the genuine full-angular two-link signed current to an unrestricted gauge law. It uses only the same actual cofinal conditional Wilson–Pfaffian witness first, at prescribed \(\beta_N=4\log N,\ m=-\mu=-b/\beta_N\), with the original real current and same-mass imaginary-reader residual at \(\eta_N=\kappa\sqrt{\log N}/N\). A positive gauge-invariant reweighting is then used **only as a mathematical comparison** proving instability from insufficient statistics. It is not the original Wilson measure, not a proposed counterterm, and not asserted to be generated in the actual ambient system.

## True original signed current has two large opposite angular parts

For the physical two marked bond copies at clocks \(0,N/2\), put \(w=\sin\theta_0\sin\theta_1\), \(c=n_0\cdot n_1\), and \(d=w c\). In gauge-covariant terms \(d\) is 16 times the inner product of the two literal \(F_{12}\) marks after transporting one along the original straight AP-clock adjoint gauge path at the marked spatial site; the temporal gauge path is identity on this conditional support, with no fermion AP factor put into the gauge transporter. The field strength sign is the same at both translated marks. Thus \(d\) is a real bounded genuine gauge-invariant dipole on this support and a bounded analytic observable on the full compact gauge fields as well (up to a harmless fixed bound there).

Under the actual full joint Haar law, let \(J_z(U)\) be the pointwise literal ordered current for the fixed two physical polarizations (real symmetric imaginary probe for \(z=i\eta_N\)). From own-link color annihilation at each mark and the exact three-cross Woodbury remainder of the full-angle calculation,
\[
 J_z(U)=\frac{k_z}{16}d+O(k_z^3 w)
\]
uniformly in both entire Haar links. Here \(k_z>0\) is the exact free midpoint AP amplitude and \(k_0\) is its unshifted value. The exact joint Pf measure relative to independent actual one-link radial laws and independent Haar axes is \(1+O(k_0^2)\) uniformly after normalization. Under the reference axes \(c\) is uniform on \([-1,1]\). The genuine radial scale gives \(\mathbb E_{\rm rad}\sin\theta\sim2/\sqrt{3\pi\beta_N}\) and \(\mathbb E_{\rm rad}\sin^2\theta\sim1/(2\beta_N)\), by the same \(t^2e^{-3t^2}\) saddle and retained local Pf in the cofinal proof. Therefore both original full-law angular absolute parts satisfy
\[
 \mathbb E (J_0)_+\sim\mathbb E (-J_0)_+
   \sim\frac{k_0}{48\pi\beta_N},\qquad
 \operatorname{Var}(d)\sim\frac1{12\beta_N^2}.
\]
For the first identity \(E(c_+)=1/4\), and taking the positive part is Lipschitz so the uniform Woodbury remainder has expectation \(O(k_0^3/\beta_N)\), negligible compared with \(k_0/\beta_N\). For the variance \(E(c^2)=1/3\), and the true change from the reference product is \(O(k_0^2)\) relatively in all nonnegative moments; the true mean \(E(d)=O(k_0^2 E w)\) is also negligible for variance. In particular the nonzero signed mean \(J_0\sim k_0^3/(8\beta_N^2)\) found earlier comes from a cancellation by relative factor \(O(k_0^2/\beta_N)\), not from predominant positivity of the underlying literal observable. On every robust anti-aligned sector \(c\le-1/2\) with \(w>0\), the actual pointwise sign is negative at sufficiently large \(N\); each such angular sector has full-law probability \(1/4+O(k_0^2)\). The original regulator residual is likewise pointwise
\[
 J_0(U)-J_{\eta_N}(U)
 =\frac{k_0-k_{\eta_N}}{16}d+O(k_0^3 w)
\]
with \(k_0-k_{\eta_N}\sim\delta_N k_0\), \(\delta_N=N\eta_N^2/(4\mu)\gg k_0^2\). Thus it too has comparably large opposite angular parts relative to its own much smaller signed mean; there is no universal per-orbit sign.

## Exponentially small gauge-invariant dipole change can reverse both signals

Let \(\nu\) be the exact original positive full-angular conditional law, and, solely for comparison, define the positive nearby normalized law
\[
   d\nu_\rho = e^{-\rho d}\,d\nu/\mathbb E_{\nu}e^{-\rho d}.
\]
This does not alter the bare mass, marks, literal clover rows or AP propagator. It changes only an explicitly declared two-mark orientation correlation in the sampling law. At \(\rho=0\), exact differentiation of the normalized real law gives \(-\operatorname{Cov}_\nu(J_z,d)\). The pointwise expansion above shows
\[
 \operatorname{Cov}_\nu(J_0,d)\sim\frac{k_0}{192\beta_N^2},\qquad
 \operatorname{Cov}_\nu(J_0-J_{\eta_N},d)
    \sim\frac{k_0\delta_N}{192\beta_N^2}.
\]
For example the \(O(k_0^3w)\) covariance is \(O(k_0^3/\beta_N^2)\) because \(|d|\le w\) and \(\mathbb E w^2=O(\beta_N^{-2})\); this is negligible also compared to \(\delta_N k_0/\beta_N^2\). All second derivatives of these normalized means on a fixed small real tilt interval are \(O(k_0)\) by \(|d|\le1\) and the uniform source bound, hence Taylor errors of a tilt of size \(O(k_0^2)\) are \(O(k_0^5)\), smaller than both retained scales.

For any fixed \(t\ge0\) take \(\rho=t k_0^2\). The exact resulting expansions are
\[
 \mathbb E_{\nu_\rho}J_0(U)
   = \frac{k_0^3}{\beta_N^2}\big(\tfrac18-t/192+o(1)\big),\qquad
 \mathbb E_{\nu_\rho}[J_0(U)-J_{\eta_N}(U)]
   =\frac{\delta_N k_0^3}{\beta_N^2}
       \big(\tfrac5{24}-t/192+o(1)\big).
\]
Every fixed \(t>40\) therefore reverses both signs, despite the closeness of the positive normalized laws. In fact with total variation defined as half the \(L^1\) distance, for fixed \(t>0\)
\[
 \|\nu_\rho-\nu\|_{\rm TV}\sim \frac{t k_0^2}{3\pi\beta_N}.
\]
Indeed \(d\nu_\rho/d\nu-1=-\rho(d-E_\nu d)+O(\rho^2)\) uniformly, \(\mathbb E|d|\sim2/(3\pi\beta_N)\), and \(|\mathbb E d|=o(\beta_N^{-1})\). Moreover the **joint radial marginal** has density ratio \(1+O(k_0^4)\) uniformly. Conditional on the radii, \(E_{\nu}[d\mid\theta_0,\theta_1]=O(k_0^2)\) from the bounded relative change of the uniform angular law; expanding the tilt at each pair of radii and dividing by the common normalization gives this stronger bound. The same radial histogram and positivity are therefore very poor tests of the signed original current on this scale.

## What an ambient extension would need

The negative/positive angular parts, cofinal screened scale, and susceptibility at zero tilt are properties of the **original** full Haar conditional Wilson–Pfaffian witness. The tilted sign is only a noncomparison demonstration: absent independent true control of a dipole correlation at the required signed accuracy, no broad bound in unweighted distance of measures, radial curvature statistics, or positivity of the vacuum justifies exporting the tiny three-cross sign to another positive law. It does not say that the ambient model realizes this explicit comparison tilt. Nor does it exclude a collective extended-mode mechanism with actual normalized mixed spectral overlap of order one; it isolates precisely why the finite two-link sign cannot certify that. The imaginary-reader signed residual is equally delicate. All sign comparisons are at a fixed same real mass and conditioned identity exterior, with no assertion of a Ward root, ambient normalization, ignored signed complement, or point increase.

## Exact finite N=36 sensitivity, not only asymptotic

On the exact previously measured complete two-link law at \(N=36,\beta=4\log36,m=-1/344,\eta=1/19\), the new outward replay retains the actual Pf perturbation comparisons and certifies
\[
 \mathbb E(-J_0(U))_+\in[9.891665073,\,9.891665798]\,10^{-9},
 \quad
 \operatorname{Cov}(J_0,d)\in[5.295869320,\,5.295869683]\,10^{-10},
 \quad
 \operatorname{Cov}(J_0-J_\eta,d)\in[1.135119211,\,1.135119433]\,10^{-10}.
\]
This is under the **unmodified** physical law, despite its true signed means of order \(10^{-18}\). For the comparison law at the same \(m\) with \(\rho=50 k_0^2\simeq2.36637\cdot10^{-8}\), the actual full-law sensitivity and a true Taylor bound give
\[
 \mathbb E_{\nu_\rho}J_0
 \in[-6.8535161,-6.8452009]\,10^{-18},\qquad
 \mathbb E_{\nu_\rho}(J_0-J_\eta)
 \in[-9.068331,-8.975169]\,10^{-19}.
\]
The enclosed negative values are **not** outputs of the unchanged Wilson law; this comparison controls only the information content of its small positive two-link witness. For the finite bound, \(M\le2.1,\ k_0<10^{-4}\) gives pointwise one-cross remainder at most \(k_0^3 w/3\). Actual joint density ratio against product radial/angle reference lies between \((1-28k_0^2)/(1+28k_0^2)\) and its reciprocal. These yield direct covariance intervals by the exact moments \(E c^2=1/3\), \(E(-c)_+=1/4\), one-link \(\sin\theta,\sin^2\theta\) moments, and a bound on \(\mathbb E d\). The normalized tilt second derivative is bounded by \(6\|J\|_\infty\) from \(|d|\le1\), and \(\|J_0\|_\infty,\|J_0-J_\eta\|_\infty<k_0/10\) here, giving Taylor remainder \(3 k_0\rho^2/10\) with actual nonzero margin. Standalone \`check_Wilson_N36_full_Haar_mixed_sign_dipole_sensitivity.mjs\` passes 44 grouped exact outward assertions with physical AP and radial sums; the covariance and sign comparisons are directly certified, not subtraction of separate noisy angular samples.
The explicit tilt is a comparison-only diagnostic, not an alteration of the original calculation or an asserted ambient Wilson configuration.