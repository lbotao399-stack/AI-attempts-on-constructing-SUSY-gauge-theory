# Exact critical-scale mass response of the compact AP holonomy

Keep the genuine flat spatial toron of RG_NATIVE_HELICAL_TORON_FEED.md, the original signed AP Pfaffian, and \(m>-1/2\), with AP fermions in direction 0. This is a flat-background **sea** comparison, not a proposed replacement of the interacting Ward mass. Use \(\Theta=2N\phi\) (adjoint compact angle), \(v=1-\cos\Theta\), and
\[
 L_N(m,\Theta)=\log\frac{\operatorname{Pf}(M_\phi)}{\operatorname{Pf}(M_0)}
  =2\sum_{\mathbf p_\perp}\log\!\left(1+\frac{2A v}{(1-A)^2}\right),\quad
 A=e^{-N\kappa},\quad \cosh\kappa=\zeta=\frac{c^2+1+s^2}{2c}.
\]
Here \(w_i=1-\cos p_i,\ W=\sum_iw_i,\ c=1+m+W,\ s^2=2W-\sum_iw_i^2\) on the three transverse directions. All derivatives below hold the same actual background holonomy fixed.

## Native contact at physical scale, and at zero

The original mass derivative uses
\[
 \frac{\partial \zeta}{\partial m}=
 \frac{2m+m^2+2mW+\boxed{W^2+\sum_i w_i^2}}{2c^2},\qquad
 \partial_m A=-NA\,\frac{\partial_m\zeta}{\sinh\kappa}.
\]
In particular the numerator at zero bare mass is exactly quartic in low lattice momentum, not quadratic. It is strictly positive at \(m=0\) for every native AP mode and remains positive for every \(m\ge0\); consequently \(\partial_m L_N<0\) there for nontrivial \(\Theta\). The explicit finite-volume contact does not vanish exactly even though its leading continuum mass derivative vanishes at zero.

Use \(k=2\pi n,\ n\in(\mathbb Z+\tfrac12)\times\mathbb Z^2,\ R=|k|,\ E(\mu)=\sqrt{R^2+\mu^2}\), and set
\[
 {\cal W}(E,\Theta)=
 \frac{e^{-E}(1+e^{-E})}
   {E(1-e^{-E})(1-2e^{-E}\cos\Theta+e^{-2E})}.
\]
At \(m=\mu/N\), with \(\mu\) in a fixed compact interval and compact output \(\Theta\), direct differentiation of the exact original AP factors gives
\[
 N^{-1}\partial_m L_N(\mu/N,\Theta)\longrightarrow
  -4v\,\mu\sum_n {\cal W}(E(\mu),\Theta).
\]
Thus the signed sea contribution changes its limiting mass-slope sign across \(\mu=0\), whereas its value distinguishes nontrivial holonomy in both signs of mass. The second derivative divided by \(N^2\) converges to the second \(\mu\)-derivative of the limiting sea. In particular at \(\mu=0\), \(N^{-2}\partial_m^2 L_N\to-4v\sum_n{\cal W}(R,\Theta)\).

At the finer scale \(m=\nu/N^4\), put \(Q(k)=R^4+\sum_i k_i^4\). For each fixed native mode,
\[
 c^2-1-s^2=N^{-4}[2\nu+Q(k)/4]+o(N^{-4}),\quad
 N\sinh\kappa\to R,\qquad
 N^3\partial_m\kappa\to \frac{\nu+Q(k)/8}{R}.
\]
It follows that
\[
 \boxed{\ \lim N^2\partial_m L_N(\nu/N^4,\Theta)
 =-4v\sum_n {\cal W}(R,\Theta)\,[\nu+Q(k)/8]\ .\ }
\]
These limits are uniform on compact \(\mu,\nu,\Theta\) sets. Also divide by \(v>0\) if comparing tiny nontrivial \(\Theta\); the remaining formulas extend continuously to \(v=0\), where \(L_N\) itself is identically zero. To justify differentiation under the sums, the native AP time gives \(R\ge\pi\), and the compact dispersion bound gives \(A\le C e^{-cR}\) on the actual principal mesh uniformly. Indeed \(2c(\zeta-1)=m^2+2(1+m)W+2\sum_{i<j}w_iw_j\), with \(W\gtrsim |\mathbf p_\perp|^2\). Then \(\sinh\kappa\gtrsim\sqrt{m^2+W}\), \(1-A\) stays above a uniform positive constant, and the exact \(\partial_m\zeta\) expression gives \(|N^3\partial_m\kappa|\le C_M(1+R^3)\) for \(|m|\le M/N^4\). For the second derivative use \(\zeta''=(1+s^2)/c^3\) and
\(\kappa''=\zeta''/\sinh\kappa-\zeta(\zeta')^2/\sinh^3\kappa\); on either scaling window \(|N^{-1}\kappa''|\le C/R\), \(|\kappa'|\le C\). These bounds are sufficient uniform exponential majorants for the first and second differentiated compact factors, including all high modes. The uniform limit in the \(N^{-4}\) window for \(N^{-2}\partial_m^2 L_N\) is the same strictly negative coefficient as at zero physical mass whenever \(v>0\).

Accordingly, for any fixed nontrivial compact holonomy there is a unique local mass maximizer of \(L_N\) in a sufficiently wide \(O(N^{-4})\) neighborhood of zero, with
\[
 N^4 m_{\rm sea}(\Theta)\longrightarrow
 -\frac{\sum_n{\cal W}(R,\Theta)Q(k)}{8\sum_n{\cal W}(R,\Theta)}<0 .
\]
This follows by bracketing the strict simple zero of the limiting affine slope and using the uniform negative Hessian; it does not claim global uniqueness away from that neighborhood, nor identify a zero of the Ward numerator. The native **onsite** mass insertion is \(N^{-4}\partial_m L_N\) by translation invariance of these particular flat fields. It is \(O(N^{-3})\) at fixed nonzero scaled \(\mu\), but \(O(N^{-6})\) in the fine \(O(N^{-4})\) bare window.

## Carry the coarse variable through a conditional average

For any fixed positive prior \(\nu_H\) on \(\Theta\) assigning positive mass to nontrivial holonomies, the normalized compact *flat-background comparator* \(\log\int e^{L_N(m,\Theta)}d\nu_H(\Theta)\) must retain the native mass contact. Its derivative is the native \(e^{L_N}\)-weighted mean of the displayed derivatives; its Hessian adds their variance. In the \(N^{-4}\) window this variance is \(O(N^{-4})\) and the leading physical Hessian is \(O(N^2)\), preserving strict negativity. Thus the same fine-window mass shift survives on integrating rather than fixing the holonomy, with the weights \({\cal W}\) additionally integrated against \((1-\cos\Theta)e^{L_\infty(0,\Theta)}d\nu_H(\Theta)\) in numerator/denominator. No assumption identifies the actual interacting holonomy marginal with this prior. For fixed \(\Theta\), the high-helical transfer example which produces \(2N\phi_N\to -12b^2/11\) at \(\theta_{0,N}=b/\sqrt N\) therefore generates a mass-contact record even after its Wilson curvature disappears. The native scalar mass comparison is not just a pure gauge-energy comparison.

The standalone checker first verifies 4,096 exact rational instances of the algebraic numerators and finite factor derivative. Its secondary floating spectral calculation is illustrative only: for \(\Theta=\pi\) the truncated limiting \(N^4m_{\rm sea}\) is about \(-47.80186\); the actual finite-scale contacts converge to the displayed limits, not a Ward score. No unrestricted ensemble construction, threshold or score is claimed.
