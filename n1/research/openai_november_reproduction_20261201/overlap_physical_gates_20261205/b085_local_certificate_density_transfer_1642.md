# B08.5/C15: native density of local certificates versus globally coherent events

This uses the earlier two-sided **polynomially mass-regularized** Pfaffian comparison, not a massless lower bound. Let \(\nu\) be the bare original Wilson and collar law, \(q_*\) its actual polynomial-floor reduced Pfaffian tilt. Write \(t=C(1+\log\beta)^2\), \(\kappa=(1+\log\beta)^2/\beta\). On the true full link fields the comparison reads
\[
 \left|\log\frac{p_*(U)}{p_{*,F}}\right|\le t E_W(U)+C V\beta^{-B},
 \qquad \left|\log\frac{\mathbb E_\nu p_*}{p_{*,F}}\right|\le C V\kappa .
\]
The bare Wilson small-\(\beta\) secant gives \(\log\mathbb E_\nu e^{hE_W}\le C h V/\beta\) for \(0\le h\le c\beta\) with fixed small \(c\). All statements here use the same field event before/after weighting.

For any measurable field event \(\mathcal A\), and \(2\le p\le c\beta/t\), Hölder and reverse Hölder weighting give
\[
 e^{-C V\kappa}\nu(\mathcal A)^{p/(p-1)}
 \ \le\ q_*(\mathcal A)\ \le\
 e^{C V\kappa}\nu(\mathcal A)^{1-1/p}.
\]
The upper bound follows by integrating \(e^{tE_W}\) on \(\mathcal A\) with exponent \(p\); cost \((1/p)\log\mathbb E_\nu e^{ptE_W}\le CV\kappa\). For the lower bound write the indicator as \((1_{\mathcal A}e^{-tE_W})^{1/q}(1_{\mathcal A} e^{tE_W/(q-1)})^{1-1/q}\) with \(q=p/(p-1)\) and apply Hölder; the same secant pays the reciprocal moment with \(t/(q-1)=(p-1)t\). No Pfaffian reflection positivity or independence of piecewise localized gauge data is used.

The useful density-scale implication is as follows. Suppose a genuine local certificate has indicator \(I_i\) in each of \(k\) disjoint specified patches, and the true bare exterior-conditional success probability is at least \(p_0\) uniformly in the actual exterior. Each earlier indicator is measurable outside the current patch, so conditioning sequentially shows that \(\mathbb E_\nu e^{-s\sum I_i}\le(1-p_0+p_0e^{-s})^k\). Thus \(\nu(\sum I_i<kp_0/2)\le e^{-c kp_0}\). Transferring this exact event shows typical positive density in \(q_*\) whenever \(kp_0\gg V\kappa\). With \(k\asymp V/R^4\) this asks for \(p_0/R^4\gg (1+\log\beta)^2/\beta\); for \(R=\beta^\gamma\), \(\gamma<1/4\), a constant true conditional success bound would suffice. This delineates a route through local certificates at subthermal block scales, rather than a globally coherent background. It does not establish that the sideband, Coulomb, or source-range certificate is patch-measurable with such a success probability, nor that counted patches suffice globally. The transfer cannot be applied verbatim under the massless heatbath law or to the physical \(1/N\) mass. No score change.
