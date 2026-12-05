# The native fine-link absolute perturbative chart has exponentially small probability

This is an obstruction to the direct reconstruction option in RG_NATIVE_FLOWED_CHART_COMPLEMENT, not to gauge-covariant blocking with an exact pushforward of physical sources. Work on the original four-dimensional periodic SU(2) torus, \(V=N^4\), \(\beta=4\log N\), and use the periodic adjoint gauge action so the actual AP fermionic seam is untouched. Let \(G\) be the event that some periodic gauge and envelope \(b_{xj}\ge\|\operatorname{Ad}U_j^g(x)-I\|\) satisfy the existing fine-link weighted smallness criterion
\[
 \sup_a\sum_{x,j} b_{xj}(1+d(a,x))^{-3}\le\alpha_*,
\]
where \(\alpha_*\) is constant. This also covers any nonuniform ribbon or flow/lift certificate of that form, even if the chosen gauge/exterior chart depends measurably on \(U\). We do not restrict the probability calculation to one chart.

## A gauge-invariant necessary event

For the cyclic maximum metric \(d(a,x)\le N/2\). Therefore the displayed bound forces \(\sum_{x,j}b_{xj}\le\alpha_*(1+N/2)^3=O(N^3)\). For each plaquette \(p\) write \(\kappa_p=\|\operatorname{Ad}U_p-I\|\), unaffected by the gauge. The elementary product difference of four orthogonal matrices gives \(\kappa_p\le\sum_{e\subset\partial p}b_e\). Each link occurs in exactly six oriented-positive plaquettes, including on the seam. Thus
\[
 \frac1{6V}\sum_p\kappa_p\le \frac{1}{V}\sum_e b_e \le \frac{C}{N}
\]
on every such chart. At least half of all plaquettes have \(\kappa_p\le2C/N\), so some fixed positive coordinate orientation has at least \(V/2\) such plaquettes. This condition concerns adjoint holonomy and is not evaded by center signs or by moving the coordinate origin.

## Actual Wilson conditional anti-concentration

In a fixed \(i,j\) orientation take the positive \(i\)-link at the plaquette origin as its private link. In that family it belongs only to its own plaquette and the neighbor origin displaced by \(-\hat j\). Of any \(V/2\) small plaquettes greedily select at least \(V/6\) sites with no two separated by \(\pm\hat j\); no selected private link then occurs in any other selected event. Condition on the full exterior of each such link in turn. Its true Wilson conditional density is bounded by \(C(1+s)^{3/2}\) relative to Haar at stiffness \(s\) of order \(\beta\), by a Haar cap at its actual staple maximizer of radius proportional to \((1+s|h|)^{-1/2}\), with six staples. Holding the other three plaquette links fixed converts its holonomy to a left/right rotation or inversion of the private link. For a unit quaternion \((q_0,v)\) the adjoint chord is \(2|v|\), so the condition is two center caps of volume \(O(N^{-3})\). The conditional small-plaquette probability is therefore at most \(C(1+s)^{3/2}N^{-3}\), regardless of the rest of the field. No independent pure-Wilson links or block product have been asserted.

Iterated conditioning on only the exclusive private links bounds any such selected conjunction by the product of these conditional upper bounds. Union over their possible sets costs at most \(2^V\) per orientation, and there are six orientations. Consequently for all sufficiently large \(N\),
\[
 W_s(G)\le 6\,2^V\,[C(1+s)^{3/2}N^{-3}]^{\lceil V/6\rceil}
 \le \exp[-cV\log N].
\]
This is an upper bound on the actual fine-field good-chart probability, not a statement about a blocked Wilson action.

## Physical reference and the next usable route

In the mass region where the existing signed endpoint pressure/absolute clipping comparison in LOG_MASS_CURVATURE_MASK_CROWDING applies, its explicit cutoff comparison for any event is
\[
 \frac{1}{Z_m}\int_G e^{-\beta E}H_r\,dU
 \le e^{C V\beta^{-1/5}}W_{\beta-C\beta^{4/5}}(G),\qquad |p_m|\le H_r .
\]
It preserves the physical numerator and signed normalization and uses \(s\) only as an upper comparison. Since \(Z_{\rm abs}\ge Z_m>0\), the physical absolute vacuum tilt also has exponentially small \(G\). Any actual absolute native source reference including the vacuum with its same positive coefficient, whose additional fixed-degree undivided rows satisfy the stated cofactor envelope by \(H_r\) times polynomial factors, inherits the upper bound; use its own normalization lower bound from that included vacuum, not a guessed phase. This last extension is conditional on the exact pressure and source-envelope hypotheses, and does not assert them for a new mark family or at a different mass.

Thus an \(\alpha_*\)-small **fine reconstructed field** cannot be the high-probability event in the proposed direct Neumann/complement route at this trajectory. A successful RG argument needs a genuinely coarse effective kernel and an exact source transformation/contact control, or a different native dominant norm allowing an extensive background; it cannot simply prove typicality of this fine-field envelope by a sharper correlated-shell estimate. This does not rule out gauge flow or a fluctuation-centered signed block proof. The replay verifies the finite incidence, periodic private-link packing and convolution lower identity in 158,028 exact combinatorial comparisons. No signed Ward gate is closed.

