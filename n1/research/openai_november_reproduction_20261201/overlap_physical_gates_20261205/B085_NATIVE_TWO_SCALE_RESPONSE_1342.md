# Two response scales under the identical original pressure tilt

Keep the actual measure \(\nu_\mu=wP_\mu/Z_\mu\) from the native pressure. Let \(p=2k\), \(A=\sum_i q_i(\mu)\), \(B=\sum_i q_i(\rho\mu)\) for fixed \(0<\rho<1\), where \(q_i(v)=v^p/(s_i^p+v^p)\) is taken once per charge pair. The identity on each original history is
\[
 1-q_i(\mu)=[1-q_i(\rho\mu)]\,[1-(1-\rho^p)q_i(\mu)].
\]
It includes exact zero modes (both sides zero). Set \(L=(1-B)_+\). The product bound \(\prod(1-q_i(\rho\mu))\ge L\) follows from the union bound. The second product is bounded below by \(\rho^{pA}\) by the chord for the concave log (its endpoint values are 0 and \(p\log\rho\)). Thus \(P_0/P_\mu\ge L^{1/p}\rho^A\).

Write \(d_*=\mathbb E_{\nu_\mu}L^{1/p}\) and \(M_*=\mathbb E_{\nu_\mu}(L^{1/p}A)\). For \(d_*>0\), weighted Jensen gives
\[
 Z_0/Z_\mu\ \ge\ d_*\,\rho^{M_*/d_*}.
\]
Keeping \(M_*\) instead of the total large-scale mean removes any history with \(B\ge1\) from the penalty entirely. A conservative estimate replaces \(d_*\) by \(d=\mathbb E_{\nu_\mu}L\) and \(M_*\) by \(M=\mathbb E_{\nu_\mu}A\), since \(d\rho^{M/d}\) increases with \(d>0\) and decreases with \(M\). If the true tilted mean of \(B\) is at most \(1-\delta\) and the large-scale mean \(A\) is at most \(M_0\), this gives \(\delta\rho^{M_0/\delta}\) (or polynomial cost if \(M_0=O(\log b)\) at fixed \(\delta,\rho\)). Only two first response functions are required, both on the *same* large-scale tilted law; the smaller-scale tilt cannot be substituted. This is complementary to the damped higher-order response bound. No physical \(\delta,M_0\) has been shown.

The identity and pointwise product inequality were independently replayed on 16,200 exact rational scalar cases and 3,456 exact product cases.
