# Global pure Wilson upper bound on the actual sixteen-chart complement

**Scope.** This is the global fixed-N=42 *pure gauge* volume estimate, plus any genuinely bounded insertion by absolute domination. It is not a signed physical Ward fit. Gauge normalizations: [source definition of the Wilson action](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9e1e1902bcf11ccf742f343225146f2ba6a837b8/n1/research/cliff40_20261126/13/coupled_physical_response.md#L26-L35), [original rooted Haar discussion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e369aa13006958f7e156467b556666ae04b7051a/n1/weak_coupling_measure.md#L16-L30) and the explicit central chart of [the rooted Haar chart](ward_rooted_haar_density.md). The gauge links are periodic; antiperiodicity stays in the fermion law and does not enter these gauge paths.

## 1. Exact tree word costs in the regulator's normalization

Represent SU(2) by unit quaternions, chord d(A,B)=|A−B|. The source's fundamental Wilson plaquette term is **2d(U_p,I)^2**, since tr_f U_p=2a_0 and d(U_p,I)^2=2(1−a_0). Thus S_W=2Σ_p d(U_p,I)^2. The alternate convention Σ_p d(U_p,I)^2/2 is S_W/4, not S_W.

For each site x∈{0,…,N−1}^4 use the root path P_x=0^{x_0}1^{x_1}2^{x_2}3^{x_3} with only positive steps and no wrapping. The parent removes the last nonzero direction (or the last step within that direction), so all these paths belong to a genuine tree. Trivialize this tree. Haar probability of the V−1 site gauge variables factors out exactly: one can integrate leaf by leaf and use left/right Haar invariance to get product Haar on the 3V+1 remaining links. Among those links, the four root-axis positive seam links are H_i, based Polyakov loops. For each other non-tree edge U_e set the reference R_e=I if off seam, H_i if it is a positive i seam.

Swapping adjacent steps i,j at prefix endpoint z changes a path holonomy by multiplication/conjugation with one physical elementary plaquette at (z,{i,j}), even across a seam. Unitary chord invariance and telescoping bound the endpoint chord by the sum of the plaquette chords used.

- To compare P_x i to P_y (off seam), move the last i left across rows j>i. In each plane {i,j}, the j coordinate of those plaquettes runs through distinct positions. Total ≤3(N−1).
- On an i seam, the same first moves give a contiguous i^N block. Move that block left across the lower rows. In each plane {j,i}, j<i, this is an N by x_j rectangle: move the t-th i from left to right of the i-run, passing each lower-axis step, so its prefix i coordinate is t=0,…,N−1 and its prefix j coordinate takes each of x_j distinct values. This proves distinct physical plaquettes even modulo N. The planes of this second sweep differ from those of the first. The resulting word is i^N P_y. In the tree gauge it reads H_i.
- The maximum number of swaps is \(P=3N(N−1)\); more precisely it is Σ_(j>i)x_j+NΣ_(j<i)x_j, attained for i=3 at x=(N−1)^4. The word i^N j^N→j^N i^N uses an N by N rectangle in one plane with distinct physical plaquettes, so costs N².
- Chord d([H_i,H_j],I) equals d(H_i H_j,H_j H_i) by unitary multiplication. Independently, if v_i are the imaginary quaternion vectors, the exact quaternion product rule gives d([H_i,H_j],I)^2=4|v_i×v_j|². This factor four is required.

Because each comparison uses distinct plaquettes, Cauchy–Schwarz pays **the word length, not its square**. Let M=3V−3 be the remaining ordinary non-tree links. Define

$$
 E=\sum_e d(U_e,R_e)^2+\sum_{i<j}d([H_i,H_j],I)^2,\qquad
 L_W=(MP+6N^2)/2 .
$$

The actual uniform inequality is **E≤L_W S_W**. Overlap between different words does not harm this use of the global summed S_W; distinctness is only asserted within each comparison. In particular N=42 gives M=9,335,085 and P=5,166.

## 2. Haar volume with noncentral holonomies

For any t>0, one normalized ordinary link integral obeys

$$
 \int e^{-t d(U,R)^2}\,dU\le A\,t^{-3/2},\qquad A=1/(2\sqrt\pi).
$$

This follows directly from chord radius r=2sin(theta/2) and Haar density (2/pi) sin² theta dtheta in the radial SU(2) angle. The chord density is (2/pi)r² sqrt(1−r²/4) dr on [0,2]; on extending the upper bound to infinity the Gaussian moment gives A. This is independent of the reference R(H).

With κ>0 in exp(−κ S_W), put t=κ/L_W. Write r_h=max_i |v_i|. On r_h>η>0, select the largest i (upper bound by summing its four choices), retain the three commutators involving it, and drop the others. Conditional on its vector, each of the other three Haar variables has its orthogonal two-coordinate projection b uniform on the unit disk: the unit S³ parametrization by these two Cartesian coordinates has normalized marginal density 1/pi. A single retained factor has exact integral

$$
 \int_{|b|\le1}e^{-4t |v_i|^2|b|^2}\,\frac{d^2 b}{\pi}
    =\frac{1-e^{-4t |v_i|^2}}{4t|v_i|^2}.
$$

Dropping the largest-row restriction for the other variables is safe for the upper bound once the selected root is restricted to |v_i|>η. Therefore the entire **holonomy-large** region contributes at most \(A^M/(16\eta^6)\,t^{-(3M/2+3)}\).

## 3. Finite inclusion for the coordinate-small region in the *actual* charts

This step is needed: a holonomy cutoff alone does not describe the complement of the actual gauge-saturated charts. At N=42 let R_c=10^(-11) be the verified sup-generator radius from ward_rooted_haar_density.md, and set

$$
 \eta=\frac{R_c}{16\sqrt{4V}}=\frac{10^{-11}}{16(2N^2)} .
$$

For each of the sixteen central sectors, divide off its chosen flat seam signs. In the root-gauge saturation map, use normalized W=ker G^T link coordinates and precondition the rooted gradient columns by (G^TG)^(-1/2). Its norm is <16168 by the rooted shortest-path estimate at N=42. The actual map in link logarithms on this center is the three exponentials exp(X_x) exp(a_e) exp(−X_y). For a generic parameter vector p=(whitened gauge,W), the sum of linkwise lengths of these three linear factors has link-L2 norm ≤K||p|| with K=4×16168+1=64673; incoming and outgoing edge repetitions each have norm two. For the principal-log map F near zero, the product rule and J(lie)^(-1) estimate give ||DF(p)−DF(0)||≤3K²||p|| (same direct derivative argument as in [the regular tube proof](ward_regular_tube_exponent.md), now with no flat angle variable). DF(0) is orthogonal. At parameter radius R_c, 3K²R_c<1/4. The map F therefore covers the entire centered link-log L2 ball of radius 3R_c/4: write F(p)=Qp+E(p) with E Lipschitz ≤1/4, and solve p=Q^T(y−E(p)) by contraction on the radius-R_c closed ball. A strict input inequality gives a strict interior solution and sup|a_e|<R_c. Thus this guarantees membership in the **same** open gauge-saturated charts used above, not a differently normalized cutoff.

If r_h≤η, each H_i is at chord distance ≤2η from its closer central sign: for imaginary norm r, the squared chord to that sign is 2(1−sqrt(1−r²))≤2r². If additionally every ordinary edge has d(U_e,R_e)≤η, then after removing the chosen center seams each link is within chord 3η of I (tree links already I). For such small chords its principal generator length is ≤pi times the chord, strictly less than four times. Thus the total link-log L2 norm is <12η sqrt(4V)=3R_c/4. The field lies inside one of the original sixteen charts. Consequently their entire complement is contained in the union of

1. the holonomy-large region r_h>η;
2. at least one ordinary link beyond chord η from R_e.

No claim is made that those two regions are disjoint or that each equals the complement.

## 4. Explicit global upper bound at the sharp fixed-period power

On the transverse-bad region the first sum in E exceeds η². Use half its t in that event bound and integrate the other half, discarding all commutators. The ordinary links give at most \(e^{-t\eta^2/2} A^M 2^{3M/2} t^{-3M/2}\). Since x³e^(−x)≤27/e³<27 for x≥0, this is ≤\(216\eta^{-6} A^M 2^{3M/2}t^{-(3M/2+3)}\). Adding the holistic holonomy-large region gives the global **actual-chart complement** estimate

$$
 \int_{\rm complement} e^{-\kappa S_W}\,dU
 \le A^M \eta^{-6}\left(\frac1{16}+216\,2^{3M/2}\right)
      \left(\frac{L_W}{\kappa}\right)^{(9V-3)/2}.
$$

This is finite for every κ>0 (for small κ, the trivial bound 1 can be better) and preserves original Haar and source action. For κ=g^(−2), it is O_N(g^(9V−3)), matching the lower order realized by the explicit positive regular-flat tube. Constants are intentionally conservative, not remotely uniform in N or useful as a numeric physical Ward threshold without verified central/source comparison. A bounded signed insertion can be estimated in absolute value by its verified sup norm times this pure measure. A scaled Ward numerator needs its own g-power and cancellation bounds, not this upper bound alone.

Initial tree/Haar route generated during independent background exploration; this packet independently derives the distinct-plaquette refinement, the original chart inclusion and constants. Human operator Shaoyang Guo, research and independent verification by OpenAI ChatGPT (Dot).

Reproduce: python3 -I -B ward_global_tree_haar_fixture.py

The fixture checks exact Wilson action and quaternion commutator normalizations, the word-sweep implementations and physical plaquette distinctness on all positive links for small periodic sides plus selected N=42 up to the attained maximum, independent commutator sweeps, and the exact chart inclusion radii. The length/distinctness arguments above are symbolic and do not rely on sampling. No finite-g Ward or fixed-output conclusion.
