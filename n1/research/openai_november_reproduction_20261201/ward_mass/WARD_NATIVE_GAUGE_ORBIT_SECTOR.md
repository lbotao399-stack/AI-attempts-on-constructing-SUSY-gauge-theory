# Enlarged native non-Cartan Ward sector with certified Wilson–Haar conditional mass

Keep the same original \(36^4\) AP Wilson–Majorana stencil at \(m=-1/2\), \(\beta=4\log36\), all source origins and lags 11–13, with the same two variable links on the direction-one bond at clocks 0 and 11 and all other links fixed to the identity. Use precisely the complete raw mixed-center and oriented-Pfaffian formulas of WARD_NATIVE_ORTHOGONAL_COMPLETE_STENCIL and WARD_NATIVE_INDEPENDENT_TWO_CHART_PAIR. The earlier very narrow two-chart result near orthogonal color axes is not extrapolated.

## Simultaneous gauge-orbit reduction

For each quaternion on the positive hemisphere write \(q_i=(\sqrt{1-r_i^2},v_i)\), \(r_i=|v_i|\). Simultaneous gauge rotation preserves the common flat exterior and conjugates every adjoint transport, native source/color pairing and oriented Majorana Pfaffian (the adjoint orthogonal gauge rotations have determinant one). For nonzero vectors with relative cosine \(u\in(-1,1)\) there is a common SO(3) rotation putting their pair at
\[
 v_0=(r_0,0,0),\qquad v_{11}=(r_{11}u,r_{11}\sqrt{1-u^2},0).
\]
Every orbit point has identical oriented cofactor readings; the angular integration below is exact, not a replacement by a Cartan exterior. Take the entire quotient rectangle
\[
 r_0,r_{11}\in[97/1000,103/1000],\qquad u\in[3/10,19/20].
\]
Both based plaquette holonomies remain noncommuting throughout: their commutator scalar is \(1-2r_0^2r_{11}^2(1-u^2)<1\). Along the radial path from the flat anchor \(\|\Delta D\|\le4(103/1000)<1/2\); the positive branch gives the true oriented sea in the original \(p(\mathrm{flat})\) units. Complete mixed clovers remain at the center time.

## Native directed sign replay

Partition the angular interval into 65 adjacent intervals of width \(1/100\) while keeping the **whole** radial range separately in each history. In each cell substitute the original quaternion formulas into the 24-dimensional selected AP matrix and source tape. Enclose every entry at 72 decimal digits. No angular grid evaluation is taken as a covering proof: every cell uses intervals for both radii and its full cosine range, including the interval square root in the canonical representative. Retain both ordered terms for each determinant and certify all 2,145 unordered pair cells, including self-pairs with independent variables. The worst upper P and worst lower orientation bound in common \(p(\mathrm{flat})^2\) units satisfy
\[
 \operatorname{sym}P<-4.09\cdot10^{-30},
 \qquad
 \operatorname{sym}\widehat\delta>1.15\cdot10^{-29}.
\]
The checker first runs both earlier aligned/orthogonal exact-center sign regressions, all-origin support and Clifford mixed-row sign checks. Symmetrization is legitimate for independent histories from the same law; it is not a substitute for the ordered determinant of different history laws.

## Positive mass in the exact conditional fiber

Normalized SU(2) Haar on the positive hemisphere in vector coordinates is \(d^3v/(2\pi^2\sqrt{1-|v|^2})\). Independently for both links, integration of their common orientation and azimuth gives the joint marginal
\[
 \frac{2r_0^2r_{11}^2}{\pi^2\sqrt{(1-r_0^2)(1-r_{11}^2)}}\,dr_0\,dr_{11}\,du.
\]
This is unconditioned full-link Haar mass, including the hemisphere restriction, not a measure normalized on the spherical cap. The physical two-link conditional has a positive Wilson weight, relative to the fixed flat exterior,
\[
 w=\exp[-6\beta(2-\sqrt{1-r_0^2}-\sqrt{1-r_{11}^2})].
\]
Every full-fiber weight is at most one. On the chosen sector the exponent magnitude is bounded by \(90\cdot 2(103/1000)^2/(1+99/100)<1\); thus \(w>1/3\). Using \(\pi^2<10\), the exact normalized conditional probability of the sector is at least
\[
 \frac{2}{30}(97/1000)^4(6/1000)^2(65/100)>1.38\cdot10^{-10}.
\]
The denominator of this true conditional probability is at most one. Unlike the older tiny chart, this cylinder sweeps the free color orbit and has a quantified conditional mass. For independent draws from the same full **two-link** Wilson law, the contribution where both draws are inside this sector has P strictly less than \(-4.09\cdot10^{-30}(1.38\cdot10^{-10})^2\), and orientation greater than \(1.15\cdot10^{-29}(1.38\cdot10^{-10})^2\), in the stated raw units (the probability already counts the Wilson weights). Alternatively, conditioning on the sector in each history yields the stronger pointwise margins directly for the restricted expectation.

These statements remain conditional on a frozen-flat exterior. They neither bound the complement even in this two-link fiber nor imply ambient probability, original full-ensemble heavy Ward signs, a thermal moment condition, or score closure. The next genuine step is exterior variation with quantified conditional mass, not comparison of fixed-field divided estimates.
