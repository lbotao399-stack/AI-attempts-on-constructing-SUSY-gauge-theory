# Ambient rejection of a smooth global-axis temporal pulse under the literal absolute law

This is an actual **ambient normalized** obstruction for a specified reversible native pulse proposal, not just the rarity of coherent static witnesses. It uses the original compact adjoint AP overlap, physical positive micro-mass, genuine terminal and literal absolute law \(d\mu_{\rm abs}\propto W_\beta|n_m|\,d{\rm Haar}\). No determinant ratio is substituted for the original acceptance. It does not cover spatially adaptive axes, joint spatial-link updates, general heatbath rearrangements, or signed orientation.

## Exact gauge-frame pulse point map

In each temporal column, set \(q_{0,x}=I\) and \(q_{t+1,x}=q_{t,x}U_4(t,x)\) for nonwrap temporal links. In the resulting native temporal axial frame every nonwrap temporal link is I. Raw spatial links and raw wrap links can be kept as the exterior; the \(q_{t,x}\) are exact independent Haar coordinates before the actual weight, by recursive group multiplication. Take a fixed real off-source pulse sequence \(\theta_t\) supported away from the wrap and both marked stencil neighborhoods, with
\[
 \sum_t\theta_t=0,\qquad c/N\le \sum_t\theta_t^2\le C/N,\qquad
 \max_t|\theta_t|\le C/N .
\]
These include the smooth continuum phase pulse and inverse used for the coherent exact sign examples. Fix one global Cartan axis \(T\) (a unit imaginary quaternion) and \(h_t=\exp(\theta_t T)\). Put \(H_0=I,\ H_{t+1}=H_t h_t\) with \(H_{N-1}=I\). Define \(\Phi_+\) by \(q_{t,x}\mapsto H_t q_{t,x}\), leaving all other original raw coordinates fixed. This changes a raw temporal link to \(q_{t,x}^{-1}h_t q_{t+1,x}\), i.e. to \(h_t\) in the **starting** axial gauge; all raw spatial links, raw wrap and actual full temporal holonomy, original AP seam and literal source stencils are unchanged. Replacing \(\theta\) by \(-\theta\) gives its exact inverse \(\Phi_-\). These are Haar-preserving point maps, including conditional on their untouched raw exteriors. For the latter cut the column at the moved bonds: within each component of untouched bonds their relative raw links are fixed and all (q)-coordinates are determined by the first (q)-coordinate in that component. The free Haar group coordinate of each noninitial component is left-multiplied by its constant (H_t); the initial one stays fixed. Thus this is also a conditional Haar-preserving rearrangement. The axis may also be a measurable function of the unchanged raw exterior; the result below is uniform over **all global axes in the displayed axial frame**, but measure preservation is not asserted for an axis chosen from the moved coordinates. Rejection outside true collar is allowed.

The action density here is the native fundamental deficit \(E_W=\sum_p(1-\Re\operatorname{Tr} U_p/2)\) (a fixed normalization multiplier is harmless). Only original mixed plaquettes on the insertions change. For a native spatial edge \(e=(x,x+\hat\imath)\), let its axial spatial links at consecutive times have scalar and vector quaternion parts \((u_0,\mathbf a_{t,e}),(v_0,\mathbf b_{t,e})\). Before pulse its temporal plaquette is \(U_i(t,x)U_i(t+1,x)^{-1}\); after pulse it is \(U_i(t,x)h_t U_i(t+1,x)^{-1}h_t^{-1}\). The adjoint rotation angle is \(2\theta_t\), so the two genuine total action changes are exactly \(Q(T)\pm L(T)\), where
\[
 Q(T)=\sum_{t,e}(1-\cos 2\theta_t)\,
       \mathbf a_{t,e,\perp T}\cdot\mathbf b_{t,e,\perp T},\qquad
 L(T)=\sum_{t,e}\sin 2\theta_t\,
       T\cdot(\mathbf a_{t,e}\times\mathbf b_{t,e}).
\]
Reversing the mixed-loop naming only interchanges the signs of \(L\). No pure-gauge assumption enters this formula.

## Residual Haar averaging is legitimate in the actual marked law

The axial pushforward of either the true \(\mu_{\rm abs}\) or positive top law is invariant under independent time-independent site transformations \(g_x\) on the spatial sites: \(\bar U_i(t,x)\mapsto g_x\bar U_i(t,x)g_{x+\hat\imath}^{-1}\). This follows from exact original gauge invariance of \(W_\beta,T_m,n_m\), including the canonical rooted paths and literal local source. Consequently we may append independent Haar \(g_x\) to **each fixed axial configuration** and then average, retaining exactly the same actual marginal. This is not an assumption that physical spatial links or their exterior distributions are independent under the marked law. Let \(E_W\le C_0 V/\beta\) be the true thermal event, \(V=N^4,\beta\asymp\log N\). For \(\mu_{\rm abs}\) the thermal bound follows at every sufficiently large cutoff covered by the pinned actual massive literal pressure: the true \(Z_{\rm abs}(\beta)\) is at least \(e^{-CV}\beta^{-(9V+3)/2}\) by [the massive literal absolute chart](X3_OVERLAP_MASSIVE_ABSOLUTE_PRESSURE_SHARP_TREE_COEFFICIENT.md). Keep \(n_m\), \(Q\) and mass fixed and cut only the Boltzmann exponent to \(\beta/2\). The true polynomial \(|n_m|\) upper and the \(3(V-N^3)\) independent nonwrap mixed plaquette heat coordinates, as in [the actual thermal product comparison](X3_OVERLAP_AMBIENT_THERMAL_PRODUCT_COMPARISON.md), give \(Z_{\rm abs}(\beta/2)\le\mathrm{poly}(N)(C\beta^{-3/2})^{3(V-N^3)}\) in stripped units. Therefore the ratio is \(\le e^{C'V}\); positive Markov gives \(\mu_{\rm abs}(E_W>C_0V/\beta)\le e^{-cV}\) with \(C_0\) sufficiently large. This uses the literal absolute-source normalizer and its independent numerator upper, not neutral vacuum pressure. The true positive top has the analogous separately normalized bound. Residual gauge averaging leaves \(E_W\) unchanged.

Set \(w_t=1-\cos2\theta_t\), \(S_w=\sum_t w_t\asymp N^{-1}\), \(\max w_t\lesssim N^{-2}\). Choose a spatial matching of \(\Theta(N^3)\) edges with no shared endpoints. For a fixed \(T\) and each matched edge,
\[
 Z_e(T)=S_w^{-1}\sum_t w_t|\mathbf a_{t,e,\perp T}|^2\in[0,1]
\]
has mean \(1/2\) under residual Haar: at each fixed time the transformed link at a single edge is uniform \(S^3\) and two of its four coordinate components are tested. Different matched edges use disjoint endpoint gauges, so the \(Z_e\) are independent even when the time vectors of a single edge are strongly correlated and the frozen physical histories arbitrary. A bounded-variable lower tail gives \(\sum Z_e(T)\ge cN^3\) except probability \(e^{-cN^3}\). The average is uniformly Lipschitz in \(T\), so a fixed finite net on \(S^2\) gives the same lower, with a smaller \(c\), simultaneously for all global axes. Using \(2a_\perp\cdot b_\perp=|a_\perp|^2+|b_\perp|^2-|a_\perp-b_\perp|^2\),
\[
 Q(T)\ge c S_w N^3-C(\max w_t)E_W
 \ge c N^2-C N^2/\beta
\]
on the actual thermal event, because \(\sum_{t,e}\|\bar U_i(t,x)-\bar U_i(t+1,x)\|^2=2\sum_{\mathrm{nonwrap\ mixed}\ p}E_p\le2E_W\) in axial gauge.

For the linear term, take \(\mathbf L=\sum_{t,e}\sin2\theta_t(\mathbf a_{t,e}\times\mathbf b_{t,e})\), so \(L(T)=T\cdot\mathbf L\). The contribution of each spatial edge has mean zero under residual Haar: its joint quaternion pair is invariant under common conjugation, so the vector cross contribution has zero mean. Define its actual fixed-base \(d_e^2=\sum_{\rm nonwrap\ t}\|\bar U_i(t,x)-\bar U_i(t+1,x)\|^2\). This is unchanged by the two endpoint gauges. Since \(|\mathbf a\times\mathbf b|\le|\mathbf a-\mathbf b|\), each edge's whole vector contribution has norm at most \(C N^{-1/2}d_e\) by Cauchy in time. Changing one independent spatial gauge touches at most six incident edges. Hence the sum of squared bounded-difference constants for each coordinate of \(\mathbf L\) is at most \(C N^{-1}\sum_e d_e^2\le C N^{-1}E_W\le C N^3/\beta\). The bounded-difference concentration inequality, followed by a union over its three components, proves \(\sup_T|L(T)|\le c' N^2\) with failure \(\le C e^{-cN\beta}\), for any fixed sufficiently small \(c'\). Combining with the quadratic bound proves the ambient statement under the actual normalized marked law:
\[
 \mu_{\rm abs}\{E_W(\Phi_\pm U)-E_W(U)\ge c N^2
                       \text{ for both signs and all global axes}\}
 \ge 1-Ce^{-cN\beta}-Ce^{-cN^3}-Ce^{-cV}.
\]
The proof is on the true gauge orbit, with the large probability attained in the displayed axial-frame distribution. It is not invariant under choosing a spatially varying axis field; such a coordinated move is a different proposal.

## Exact acceptance obstruction without a Pfaffian likelihood assumption

Let \(\omega(U)=W_\beta(U)|n_m(U)|\) on actual admitted histories and zero elsewhere. Let \(G\) be the good event where both pulse orientations increase \(E_W\) by the displayed amount. No admissible edge \(U\leftrightarrow\Phi_+U\) can have both ends in \(G\), since the inverse energy change at the second endpoint is the negative of the first. Treating the pulse as a symmetric equiprobable proposal of \(\Phi_\pm\) and correcting with the **actual** \(\omega\) ratio, its acceptance probability satisfies
\[
 \frac{1}{2Z_{\rm abs}}\sum_{\pm}\int
       \min(\omega(U),\omega(\Phi_\pm U))\,dU
 \le 2\,\mu_{\rm abs}(G^c).
\]
To see this bound, on the part with \(U\notin G\) use the first weight; on the other part the endpoint lies outside \(G\) or the proposed field is unadmitted with zero weight, then use the endpoint weight and the exact Haar-preserving inverse. This avoids any claim that pure Wilson energy dominates the pointwise physical Pfaffian or smooth-collar ratio. Total accepted sign flux is bounded by the same vanishing quantity, whether or not the pulse happens to reverse \(J\). The rare coherent exteriors retaining exact phase reversal are consistent with this ambient obstruction. This result does not bound general optimized conditional couplings or the ambient signed numerator. No score change.


For the original conditional tail test, the same fixed-exterior pulse gives an exact mismatch identity. In a frozen raw exterior let \(v(x)\) be the genuine conditional base density (either the true positive top, or the true positive geometric mark), \(Y=J\) or \(J/P_\times\) respectively, \(x'=\Phi_+x\), \(v'=v(x')\), \(Y'=Y(x')\), with the zero-density convention off support. Then at each threshold \(t\ge0\), before dividing by the true conditional base normalizer,
\[
 Z_e[p_+^e(t)-p_-^e(t)]
 =\int \min(v,v')(\mathbf1_{Y>t}-\mathbf1_{Y'<-t})\,dx
   +\int (v-v')_+\mathbf1_{Y>t}\,dx
   -\int (v'-v)_+\mathbf1_{Y'<-t}\,dx .
\]
The negative term is evaluated by the actual conditional Haar change \(x\mapsto x'\). Thus even an approximate reversal on the common-weight part supplies no orientation control unless the two genuine unmatched tails are paid separately. This does not replace the actual absolute acceptance estimate above; it identifies the exact conditional symmetry mismatch in the original threshold data.
