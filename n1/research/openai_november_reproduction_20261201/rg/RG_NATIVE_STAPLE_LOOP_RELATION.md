# Native one-edge loop relation and the accumulation problem

For a path \(C\) using the active edge once, freeze the exterior, including every other link of the path. With the convention of [the staple comparison](RG_HEATBATH_LOCAL_VARIANCE_AND_STAPLE_DETOURS.md), write \(am\) for the uniform mean of the six staple detours, \(a\in[0,1]\), and \(\kappa=6\beta a\). The pure Wilson conditional link mean is \(\alpha(\kappa)m\), where \(1-\alpha=O((1+\kappa)^{-1})\). For the positive sea mass with uniformly log-Lipschitz Pfaffian on each link, let \(F(u)=\operatorname{Pf}(u)/\operatorname{Pf}(m)\). The difference of the tilted and pure means is
\[
\mathbb E_{\rm sea}U-\mathbb E_{\rm W}U=\operatorname{Cov}_{\rm W}(U,F)/\mathbb E_{\rm W}F.
\]
Uniform Lipschitz control and compactness give \(\mathbb E_{\rm W}F\) bounded below and \(\|F-1\|_2\le C\|U-m\|_2\). Since \(\|U-m\|_2^2\le C/(1+\kappa)\), the conditional difference is \(O((1+\kappa)^{-1})\), rather than the angular root-mean-square error. The difference with \(am\) is bounded by \(C[(1-a)+(1+\kappa)^{-1}]\); for \(a=0\) any choice of \(m\) works in this estimate. Multiply by the rest of the ordered path, take normalized trace, and average under the actual sea law. The ambient plaquette estimate controls \(1-a\) in mean and the weak-staple event. Thus
\[
\left|\mathbb E W(C)-\tfrac16\sum_{p\ni e}\mathbb E W(C^p)\right|
\le C\log\beta/\beta
\]
at the stated positive sea mass, where \(C^p\) substitutes the oriented three-link detour.

This local relation by itself gives no mesoscopic centering. Consider a periodic deterministic embedded Abelian field of quantized flux \(B\) through the \(12\)-planes with \(B\asymp\beta^{-1}\) along large periods. On contractible loops \(W(C)=\cos(B A_{12}(C))\), where \(A_{12}\) is signed projected area. For an edge parallel to direction 1 or 2 the six moves change that area by \(+1,-1,0,0,0,0\). Their average multiplies the trace by \((2+\cos B)/3\); moves of other edges leave it fixed. The one-edge residual is therefore \(O(\beta^{-2})\), and backtracking loops have trace one, yet a square of side comparable to \(\sqrt\beta\) can have an order-one trace displacement. No probability claim for this field under the native sea is made. The hierarchy needs information on its particular signed residual and the contraction of actual exterior paths; the uniform local error alone is insufficient.
