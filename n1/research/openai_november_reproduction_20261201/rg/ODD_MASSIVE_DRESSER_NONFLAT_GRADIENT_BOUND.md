# Massive dressing: simultaneous whitening and link-gradient control on a nonflat chart

On the [near-Coulomb chart](ODD_MASSIVE_DRESSER_NEAR_COULOMB_CHART_BOUND.md) let \(K=(\Delta_U+L^{-2})^{-1}\) and \(W=K(a,\cdot)\). The row Gram is at least \(cL I\), while scalar massive Green domination gives squared row norms \(\sum_x\|K(y,x)\|_F^2\le C L\) uniformly in \(y\) and all gauge links (with \(L\lesssim N\)). A link derivative \(\partial_\ell K=-K(\partial_\ell\Delta_U)K\) has exactly two endpoint terms, for \(\ell=(u,v)\). Bounding them separately and summing \((\ell,\mathrm{color\ generator})\) gives
\[
 \sum_{\ell,c}\|\partial_{\ell,c}W\|_F^2
 \le C L\sum_y\|K(a,y)\|_F^2\le C L^2
\]
by bounded degree and unit generator norms. It is a fixed-gauge-volume bound on the covariant row; it does not use a probability tail for the chart.

Write \(W=H Q,\ H=(WW^\ast)^{1/2}\), with orthonormal rows \(Q\). For the row-polar differential the normal component obeys \(dQ(I-Q^\ast Q)=H^{-1}dW(I-Q^\ast Q)\). The tangential component \(X=dQ Q^\ast\) is skew and satisfies \(HX+XH=dW Q^\ast-QdW^\ast\) after subtracting the two adjoints of \(dW=dH Q+H dQ\). Thus \(\|dQ\|_F\le C(cL)^{-1/2}\|dW\|_F\). The odd grade-three blade ignores the common root-color rotation, and its differentiated Hilbert norm in the normalized fermion trace is bounded by a fixed multiple of \(\|dQ\|_F\). The total normalized-tracial link-gradient cost is at most \(C L\). This bound holds jointly with the whitening lower bound and exponential spatial localization on a genuinely noncommuting nonflat chart.

The sharper flat \(O(1)\) cost benefited from differences of the endpoint Green functions. To improve the physical chart result, those covariant differences need an estimate in the **native marked thermal** law or a pointwise resolvent-gradient identity using the chart; they were not used in the bound above. The \(O(L)\) bound is not an AP separation or physical kinetic estimate by itself.
