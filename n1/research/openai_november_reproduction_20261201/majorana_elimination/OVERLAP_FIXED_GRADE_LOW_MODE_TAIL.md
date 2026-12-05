# Fixed-degree adjoint overlap source tails with a reference-partition certificate

Use the reviewed normal adjoint overlap operator at the same fine cutoff, gauge weight, source ordering and AP seam as C08. Write \(r_1\le\cdots\le r_L\) for the massless squared singular values, once per charge pair. At \(s\in[0,1]\) let \(x_i(s)=r_i+(1-r_i)s^2\). The original positive-reference Pfaffian for \(s>0\) is \(p_s=\prod_i\sqrt{x_i(s)}\); its extension at zero is by continuity. Work at \(0\le m\le b\le1,\ b>0\), and use the true positive reference probability \(\nu_b=p_b\,dW/Z_b\), not a massless law for the marked rows.

For a decomposable wedge of \(2k\) ordered source rows \(F\), perform an orthonormal change of source coordinates, keeping the factor \(\|\bigwedge F\|\). The source coefficient is the oriented Pfaffian of the compressed skew form on the complementary \(2(L-k)\) coordinates. Its absolute determinant is at most the product of the largest \(2(L-k)\) full singular values by the norm of the corresponding exterior power; taking the square root gives
\[
 |I_m(F)|\le \|\bigwedge F\|\prod_{i>k}\sqrt{x_i(m)}.
\]
This compression uses unitary congruence, valid also for complex source rows; dependent rows have zero wedge. Singular skew forms require no inverse.

Fix \(\tau\in[0,1]\) and let \(q\) count \(r_i\le\tau^2\). The monotonicity of \(x_i(m)/x_i(b)\) in \(r_i\) implies
\[
 |I_m(F)|/p_b
 \le \|\bigwedge F\|\,{\zeta^{(q-k)_+}\over\prod_{i\le k}\sqrt{x_i(b)}},
 \qquad
 \zeta^2={\tau^2+(1-\tau^2)m^2\over\tau^2+(1-\tau^2)b^2}.
\]
Deleting \(k\) pairs leaves at least \((q-k)_+\) small pairs in the complement. In particular \(\tau=0\) gives exact saturation at \(m=0\), with \(0^0=1\). This comparison is pointwise and does not require any unstated spectral distribution estimate.

## Unsquared partition ratio from the same low list and the high trace

Let \(h=L-q\), \(d=b^2-m^2\), and define
\[
 \ell=\prod_{i\le q}{x_i(m)\over x_i(b)},\quad
 T_m=\sum_{i>q}{1-r_i\over x_i(m)},\qquad
 T_b=\sum_{i>q}{1-r_i\over x_i(b)}.
\]
High denominators are strictly positive even at \(m=0\). Exactly
\[
 \left(p_m/p_b\right)^2=\ell\prod_{i>q}
  \left(1+d{1-r_i\over x_i(m)}\right)^{-1}.
\]
Expansion of a positive product, AM–GM, and the elementary union/product bound also give, for \(h>0\),
\[
 \ell\max\!\left\{(1+dT_m/h)^{-h},(1-dT_b)_+\right\}
 \ \le\ (p_m/p_b)^2\ \le\ {\ell\over1+dT_m}.
\]
For \(h=0\) the ratio squared is exactly \(\ell\). The second lower term follows from each ratio being \(1-d(1-r_i)/x_i(b)\in[0,1]\). Low-mode factors are not replaced by upper estimates inside this lower certificate. Its square root \(G(U)\) gives \(Z_m/Z_b\ge E_{\nu_b}G\); the square root is taken pointwise **before** averaging, not afterward. On any independently certified event of \(\nu_b\)-mass \(\eta\) where \(G\ge g>0\), one gets the usable unsquared ratio \(Z_b/Z_m\le(\eta g)^{-1}\). At \(m=0\) this requires a suitable nonsingular event; zero-mode contributions to inserted numerators are still allowed and handled by the positive-reference inequality above.

For example, the genuine normalized contribution to a fixed \(k\)-pair observable from \(q\ge k+j\) is bounded by
\[
 {1\over E_{\nu_b}G}\,
 E_{\nu_b}\!\left[\mathbf 1_{q\ge k+j}
 {\|\bigwedge F\|\zeta^j\over \prod_{i\le k}\sqrt{x_i(b)}}\right].
\]
This couples the numerator attenuation and partition conversion using the same reference measure. It identifies the physical spectral statistics to certify next; neither a positive-volume event nor a uniform spectral/tightness estimate has been claimed. It is a same-cutoff refinement, not additional score.

The verifier independently checks 3,765 exact rational squared-spectrum inequalities in 355 configurations, including exact zero pairs, massless target, threshold endpoints, and empty retained sectors. The operator-singular-product step is analytic and does not rely on finite fixtures.
