# Rough true AP exteriors for the conditional cut source: Coulomb sparse enlargement

Retain the original period-three diagonal rough thermal-energy center \(U^{(0)}\) of main **microscopic_defect_zero_modes.md**, including its actual zero additional holonomy, four-dimensional AP seam and the original normalization \(h=\sqrt{9/(40\beta)}\), \(V=N^4\), \(\beta=4\log N\). That result gives \(\beta E(U^{(0)})/V\to9/2\) and the uniform cubic Green bound \(\|D_0^{-1}(x,y)\|\le C(1+d_N(x,y))^{-3}\). Its Fourier proof uses the period-three cell symbol and actual AP momentum shift. This packet enlarges the true open conditional exterior set beyond uniformly \(O(N^{-1})\) link deviations; no assertion of ambient prevalence follows.

## Sparse Coulomb-resolvent control for the original rough overlap

Use the same common site gauge frame for the center and the varied field. For a link \(e\) put \(a_e=\|U_e-U_e^{(0)}\|\), using its actual fundamental chord, and let \(d(x,e)\) be distance to its endpoints. Suppose
\[
 {\cal C}(U)=\sup_x\sum_{e}a_e(1+d_N(x,e))^{-3}\le c_*,
\]
for a sufficiently small fixed \(c_*>0\) independent of \(N\). In particular each \(a_e\le c_*\), and choose \(c_*\) also so that all actual plaquettes remain strictly admitted for large \(N\). This follows by four-link telescoping from the center's uniformly vanishing plaquette chords. The two gapped Wilson resolvents on a common contour have exponentially decaying kernels by conjugation with graph-distance weights. Their resolvent identity, with the actual changed stencil on each marked edge, gives
\[
 |\Delta(x,y)|\le C\sum_e a_e
        e^{-c d_N(x,e)}e^{-c d_N(y,e)},\qquad
 \Delta=D(U)-D_0 .
\]
Both spin/color block norms and constants are unchanged by site-frame conjugation. Actual AP signs remain in both Wilson operators.

Write \(g(x,y)=(1+d_N(x,y))^{-3}\). Convolving an exponential at an edge with this kernel costs a uniform constant. The discrete three-point estimate
\(g(x,e)g(e,y)\le Cg(x,y)[g(x,e)+g(e,y)]\)
is the triangle inequality (one leg has distance at least half the endpoint distance, with an innocuous unit endpoint shift). If a matrix kernel \(F\) has weighted supremum \(\|F\|_g=\sup_{x,y}\|F(x,y)\|/g(x,y)\), the preceding two estimates give
\[
 \|D_0^{-1}\Delta F\|_g\le C {\cal C}(U)\|F\|_g.
\]
Choose \(c_*\) smaller than \(1/(2C)\). The finite-matrix Neumann solution of \(F=D_0^{-1}-D_0^{-1}\Delta F\) proves invertibility of the actual \(D(U)\) and
\[
 \|D(U)^{-1}(x,y)\|\le Cg(x,y),\quad
 \|D(U)^{-1}\|\le CN,\quad
 \|D(U)^{-1}J\|+\|J D(U)^{-1}\|\le C_R
\]
for the original estimating exponential mask \(J\) at any fixed-size cut patch. The full operator bound uses the row and column sums \(O(N)\); the last bound uses the uniform squared column and row sums of \(g\) in four dimensions and \(\sum_x J(x)^2=O_R(1)\). All statements are deterministic for this enlarged class, including exterior geometries with some fixed nonzero small link deviations.

Averaging the Coulomb assumption over \(x\) and using \(\sum_x(1+d(x,e))^{-3}\ge cN\) gives \(\sum_e a_e\le C{\cal C}(U)N^3\). Wilson energy telescoping over affected plaquettes therefore gives \(|E(U)-E(U^{(0)})|\le C\sum_e a_e=O(N^3)\); it follows that \(\beta E(U)/V\to9/2\) uniformly on this enlarged class. We do not assert the stronger center property that every individual plaquette is comparable to \(\beta^{-1/2}\): the marked links can give dilute larger plaquettes.

## Exact conditional B02 anchor with actual macro rows

Fix one cut patch whose surrounding finite buffer is locally weak in a common transported gauge; it suffices to leave its buffer unmarked in the explicit product charts below. Fix original exterior links within the above conditions and choose the fixed cut-link chart center from the rough profile. The positive-half original source projection \(P\) uses no crossing links and is the same throughout the conditional chart. The preceding inverse gives \(p_{cJ}/p_0\in[1,C_R]\) for \(c=1,2\) by the determinant lemma, accretivity, and \(\|D^{-1}J^2\|_1\le\|D^{-1}J\|\|J\|_1\le C_R\). The accretive Woodbury formula gives
\(\|(D+cJ^2)^{-1}\|\le \|D^{-1}\|+c\|D^{-1}J\|\|JD^{-1}\|\le C_R N\).
Thus at this genuine chart center the true vacuum anchor ratio \(a=p_0/p_J\ge c_R>0\), and the precise rooted quartic coefficient obeys \(G_{2J}(0)/p_J\le C_R N^2\) at fixed positive-half source rank, even if its actual terminal rows are macroscopic. The finite-dimensional analytic chart estimate requires no claim that the inverse bound holds at every chart completion: it uses the uniform donor gap and true center prices, then performs original Haar integration.

For the original Haar-preserving wound cut map the reference Wilson cost \(a_R>0\) and its strict local collar margin persist on this weak buffer after choosing the chart small enough. The actual outgoing relative conditional degree-four coefficient, divided by the original incoming bare partition on the chart, obeys
\[
 C_R\,\xi_b^2 e^{-(a_R-2\delta_R)\beta} N^2
 =O_R(N^{-4a_R+8\delta_R})
\]
at the original \(\xi_b\asymp N^{-1}\); here \(\delta_R\to0\) is the touched Wilson energy variation on the shrinking fixed chart. This tends to zero for \(\delta_R<a_R/2\). The comparison is conditional on exactly the same actual exterior and retains the outgoing zero-vacuum four-row numerator in unmodified units. No whole rooted pressure or full B02 bound follows.

## A strictly wider open Haar class and its original-gauge relative gain

Choose marked links of one fixed orientation whose initial sites are in a four-dimensional periodic subgrid of spacing \(s=3^{\lfloor j/4\rfloor}\) when \(N=32\cdot 3^j\), deleting the finitely many that touch the chosen cut buffer; \(s^4\asymp N\) and the number \(M\) remaining is \(\asymp N^3\). In any graph ball of radius \(u\ge s\) their number is \(O((u/s)^4)\). A dyadic shell sum of the cubic kernel is therefore \(O(1+N/s^4)=O(1)\), uniformly over centers; balls \(u<s\) meet only boundedly many marks. Every product completion with marked-link chord at most a sufficiently small fixed \(\epsilon>0\), and all unmarked deviations at most \(c_1/N\), obeys the Coulomb assumption. The same is true with a harmless constant factor for the simultaneous shortest-link geodesic joining any thin and wide completions sharing unmarked links; choose \(\epsilon,c_1\) small enough for the margin. This is a true open set permitting large numbers of actual fixed-size deviations, not a claim about a frozen deterministic field.

Compare, conditional on each of the same unmarked link arrays in that product chart, the wide marked product balls of radius \(\epsilon\) and the old thin marked balls of radius \(c_1/N\), in the massless original vacuum. Pointwise on the geodesic between any such completions,
\[
 \left|\frac{d}{ds}\log p_0(U(s))\right|
 \le C\sum_{\rm marked}|\dot U_e(s)|.
\]
Indeed differentiating the same Wilson contour puts the differentiated local stencil between bounded exponentially localized resolvents, and the combined trace pairs with the uniformly cubic inverse. The trace contribution of one edge is \(O(|\dot U_e|)\) by absolute summation of its two exponential legs and the uniformly bounded inverse kernel. The original Pfaffian is positive on the entire path and the log-det derivative uses the ordinary real orientation. Thus \(|\Delta\log p_0|\le C\epsilon M\). On the plaquettes affected by a marked link, the thin chord is \(O(\beta^{-1/2}+N^{-1})\) and widening costs at most \(C\epsilon\) in chord; the Wilson action difference has upper bound \(C M(\epsilon^2+\epsilon\beta^{-1/2}+\epsilon N^{-1})\). The actual collar factors on this small fixed range are bounded below by a constant; untouched factors cancel. The ratio of conditional actual vacuum *integrals* of the wide marked chart to the thin marked chart is consequently bounded below by
\[
 \exp[-C M(1+\epsilon+\beta\epsilon^2+\epsilon\sqrt\beta)]
       \big[c(\epsilon N/c_1)^3\big]^M
 \ge \exp(c' M\log N)
\]
for a fixed sufficiently small \(\epsilon\) and all large \(N\); the Haar-ball volume ratio uses the true three-dimensional SU(2) Haar measure. The same lower comparison holds after integrating the same unmarked chart, and with the common original vacuum normalizer. This is an actual relative gain, not a claim that either chart has a cutoff-uniform or even polynomial probability in the unrestricted vacuum. Gauge transport of both charts by the same site frames is harmless, but averaging overlapping transported charts has not been used to claim additional probability.


## Exact adaptive tree transport and a disjoint union of marked positions

The preceding charts need not restrict redundant gauge coordinates. Choose the marked orientation spatial, say direction 1. A global rooted spanning tree can avoid the entire chosen temporal cut and all eligible spatial grid links: connect each fixed-coordinate-1 three-dimensional slice without that temporal cut, and join adjacent slices with one unmarked direction-1 bridge. The bridges can be placed outside the eligible grid cores, or deleted from their candidate subsets. In particular this tree \(T\) avoids every actual cut variable of the conditional source comparison, so its frames are fixed under that comparison.

Gauge fix the period-three reference and each actual configuration by their own original based tree transports, taking the root frame identity. In these coordinates all tree links are identity. The original product Haar measure factorizes exactly into the original tree link variables \(U_T\) and the independent product Haar on the gauge-fixed non-tree links: conditional on \(U_T\), transformation of each remaining link consists only of fixed left and right translations. The original Wilson/collar weight and full Pfaffian are independent of \(U_T\) in these coordinates by genuine gauge invariance and unchanged scalar AP signs. Impose the thin and wide chart on the gauge-fixed off-tree links relative to the tree-gauged rough center, with no condition on \(U_T\). These are therefore genuine gauge-transported original cohorts. For the same dressed off-tree chart, additionally restricting every original tree link to a ball of radius \(c/N\) multiplies its exact raw and normalized vacuum weights by the product of those Haar volumes, independently of coupling and exterior. Integrating all \(U_T\) instead yields the exact inverse-volume gain, of order \(e^{3(V-1)\log N+O(V)}\). This is a comparison to the **same off-tree** chart with narrow tree coordinates, not to an arbitrary fixed-frame product box. An optional residual global conjugation is not counted.

For an additional disjoint physical enlargement, put one eligible marked link anywhere in the central four-dimensional subcube of side \(s/4\) in each selected subgrid cell of side \(s\), rather than at its center. Skip cells touching the fixed local cut buffer. Distinct chosen marks remain separated by a fixed fraction of \(s\); the same uniform sparse Coulomb bound holds for every choice. There are at least \(c s^4\asymp N\) eligible non-tree direction-1 links per cell for sufficiently large \(N\), after removing the slice bridges (only \(O(s)\) within a core). For each assignment let its chosen links lie in fixed-radius annuli \([\epsilon/2,\epsilon]\) relative to the corresponding center link, and let every other non-tree link be thin. Distinct assignments then define disjoint original gauge charts: a link marked in one but not the other is required to be simultaneously in the annulus and in an \(O(N^{-1})\) thin ball. Haar annulus volume is a fixed positive fraction of the preceding wide-ball volume, so each assignment has the same true p0/Wilson/collar lower comparison to the all-thin off-tree chart, up to \(e^{-CM}\). Summing actual masses gives an extra factor \((cN)^M\) without overlap counting; all resulting exteriors satisfy the same original conditional four-row winding bound. This remains relative information only. Neither the exact gauge-coordinate gain nor the disjoint mark-position gain establishes a nonvanishing unrestricted pressure share.


## The entire fixed-center Coulomb class is still ambiently rare

The relative gains above cannot by themselves reach typical thermal exteriors. In the exact global tree-gauge coordinates, the Coulomb bound for the fixed transported center implies \(\sum_{e\notin T}a_e\le C N^3\) on the \(3V+1\) independent non-tree links, even without any product-ball or sparse-mark restriction. Exponential tilting with parameter \(N\) bounds its original Haar volume by
\[
 e^{C N^4}\prod_{e\notin T}\int_{SU(2)}
       \exp(-N\|U-U_e^{(0)}\|)\,dU
 \le \exp[-(9V+3)\log N+CV].
\]
The single-site bound \(C N^{-3}\) is the SU(2) radial Haar estimate, uniformly in the center by translation invariance. Tree gauge directions have already been integrated exactly. The stripped original Wilson/collar and massless Pfaffian weights are at most one, and true \(Z_0\ge e^{-CV}(1+\beta)^{-(9V+3)/2}\). At \(\beta=4\log N\) the full fixed-center Coulomb class thus has actual normalized original vacuum probability at most \(e^{-cV\log N}\) eventually. The proved conditional winding estimate applies on these enlarged open rough exteriors but cannot yield an ambient charged conclusion through them alone.
