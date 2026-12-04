# Native mass matching, marked exterior action and heavy endpoint diagnostics

All statements below use the pre-existing Wilson–Majorana route. No assessment entry or criterion is changed. The near-pole tests and the heavy endpoint at \(m=-1/2\) concern different regimes.

## X2: a finite hard-shell threshold with a native error budget

Write the compatible pole coefficient in the native reference as
\[
 b_{\rm pole}=8\int_{\mathbb T^4}
 \left(\frac1{2W(k)}+\frac2{W(k)^2+S(k)^2}\right)\frac{d^4k}{(2\pi)^4}.
\]
Here \(W=\sum_i(1-\cos k_i)\), \(S^2=\sum_i\sin^2 k_i\). Jensen gives \(b_{\rm pole}>9/5\), since the respective mean denominators are \(8\) and \(20\). For \(q_i=2\sin(k_i/2)\), put \(Q=|q|^2\). The two denominators are \(Q\) and \(Q+(Q^2-\sum_iq_i^4)/4\ge Q\). On \(|q|\le r\le1\) the Jacobian is at most \((1-r^2/4)^{-2}\), because each of the four factors \((1-q_i^2/4)^{-1/2}\) is at most \((1-r^2/4)^{-1/2}\). The omitted contribution is at most
\[
 3r^2/[2\pi^2(1-r^2/4)^2].
\]
Thus the retained coefficient \(B=B_{\rm hard}(1)>9/5-8/(3\pi^2)>1.52\). Fixed-cutoff sums on the free AP mesh converge to this coefficient: away from the shell boundary the integrand is smooth and the intersected cells occupy \(O(N^{-1})\) volume. A smooth nonnegative cutoff equal to one on \(|q|\ge1\) preserves the lower bound.

To use this in the actual project, let \(D_N\ne0\) be the signed native Ward denominator in the mass ratio under audit and \(z_N\ge z_*>0\) its physical mass slope factor. A sufficient **one-sided** comparison on the original mass corridor is \(P_N/D_N\ge z_N(m+(B-3/4)/\beta)\). On \(m\ge-.77/\beta\) the right side is at least \(c z_N/\beta\), so \(N|P_N/D_N|\) cannot vanish there. This budget does not require an exact infrared contribution or a two-sided estimate. Matching free AP shell sums alone does not give the stated inequality for \(P_N/D_N\); it needs same-history source and determinant-normalized control. Taking \(r\downarrow0\) with a vanishing native error could attain the stronger \(\liminf(-\beta m_N)\ge b_{\rm pole}\); the leading coefficient alone cannot make that bound strict.

## X2: exact conditional source action on a single original exterior

Use the [native multidirectional grid](RG_NATIVE_MULTIDIRECTIONAL_GRID.md) with good exteriors for which every pivot completion is accretive. Partition the active pivots into edge groups, with physical positive onsite projector sources in \(O(1)\) neighborhoods of the corresponding active segments. Distinct groups have support separation \(\gtrsim\beta K\). Anchor all groups at admissible deterministic staple alignments. Connect link values by original group geodesics and nonnegative source values by real intervals inside the bounded parameter set. Between distinct groups, the first variations of \(D\) have bounded rank and norm, and the mixed second variation vanishes. Hence
\[
 |\partial_i\partial_j\log p|
 =\tfrac12|\operatorname{Tr}(D^{-1}\partial_j D\,D^{-1}\partial_i D)|
 \le C\beta^2e^{-cK}.
\]
This uses two native spatially weighted Green legs on the unchanged physical AP seam, and the positive oriented Pfaffian on the good fibers only. Sequentially toggle the edge groups, then replace each incremental log ratio by its anchored version; integrating the cross derivatives bounds the absolute log error by \(\varepsilon=C\beta^2(J+S)^2 e^{-cK}\), with \(J\) pivots and \(S\) marks. Gauge factors already factor over the pivots. Integration in the pivots therefore gives the exact exterior's partition ratio \(Z_u/Z_0\) within \(e^{\pm2\varepsilon}\) of the product of anchored one-edge ratios. The original unmarked good exterior tilted by that product, with the independently anchored conditional one-edge laws **given that same exterior**, approximates the marked joint law in total variation by at most \(e^{6\varepsilon}-1\). This does not replace the original exterior by independent exteriors. The good partition does not decrease for positive marks because \(\Re\operatorname{Tr}(D^{-1}\Pi)\ge0\). Any passage to the original signed full integral must apply the corresponding absolute bad cofactor estimate for the marked observable in question.

For distinct positive marks the conditional mixed derivative splits into a fixed-field Hessian and a conditional score covariance. Comparing each score with its anchored own-edge score changes it by \(O(\beta^2J e^{-cK})\); each score itself is \(O(\beta)\). Product comparison makes the cross covariance \(O(\beta^2\varepsilon+\beta^3J e^{-cK})\). After integrating the exterior the exact law of total covariance adds the covariance of the two **actual tilted-exterior mean scores**. The estimate locates the uncontrolled connected piece; it provides no decay or mass/wave slope estimate for that exterior covariance.

## Heavy cut: low rank and parity in the oriented reduced skew Pfaffian

In a norm-one complementary coordinate compression write the cross block as \(B\). The real cross-damping interpolation is a convex combination of the original skew contraction and its congruence by the side-sign matrix. Thus its operator norm is at most one for \(|z|\le1\). The derivative skew block has skew-Takagi pairs with nonnegative coefficients \(s_i(B)\). Differentiate in those canonical pair entries. Each first deleted Pfaffian has norm at most one; each second derivative is zero for repeated pin pairs and at most one otherwise. Hence the second derivative is bounded by \(2e_2(s(B))\). Matching parity with even coordinate counts on each side gives \(F'(0)=0\); with odd counts it gives \(F(0)=0\). Consequently
\[
 |F(1)-F(0)|\le e_2(s(B))\le \|B\|_1^2/2
 \quad\text{(even)},\qquad
 |F(1)|\le \|B\|_1\quad\text{(odd)} .
\]
Restore pin volumes, exact regular oriented multipliers and spill terms before integration. Rank one causes exactly zero change in the even sector; nearly rank-one bridges cost at most \(s_1\tau+\tau^2/2\), \(\tau=\sum_{j>1}s_j\). Both outcomes are compatible with a first-order odd two-pin transport signal. In two groups of two, with internal entries \(a,b\) and cross entries \(B_{11}=B_{22}=\epsilon\), \(\operatorname{Pf}=ab-\epsilon^2\), checking the even-order sign and showing why a small absolute bound need not preserve orientation near resonance.

For several cuts, setting powers of each crossing variable to zero and applying inclusion–exclusion isolates active-cut components. Every active odd cut requires at least one crossing; every active even cut requires at least two. Components omitting any odd cut vanish. This extends the bookkeeping in [multicut barriers](../majorana_elimination/WILSON_HEAVY_MULTICUT_RESONANT_BARRIERS.md) from absolute sizes to **differences**. The independent finite matching replay checked 8,192 exact cut components. Physical use requires integrating the pointwise phase-aware absolute difference against the original signed partition normalization; probability of the omitted chart alone is not enough. For two independent histories the product error is at most \(\epsilon_a A_b+A_{a_0}\epsilon_b\), where \(A_f\) is the original absolute integral divided by the original \(Z\), and \(\epsilon\) is the likewise normalized pointwise absolute error. No such physical budget is inferred from the matrix inequality.

## Heavy midpoint: higher integer clocks give an exact error width

For the positive matrix measure in the [midpoint clocks](../ward_mass/WARD_HEAVY_MIDPOINT_NATIVE_INTEGER_CLOCKS.md), put \(q=\sinh\omega\) on even periods, and \(q=\sinh(\omega/2)\) on odd periods with measure reweighted by \(\cosh(\omega/2)\). Set \(v=1-q^2/a^2\), \(a>0\), \(A_j=\binom{2j}{j}4^{-j}\). For odd \(n\),
\[
 U_n=1-\sum_{j=1}^n(A_{j-1}-A_j)v^j,\qquad
 L_n=(1-v)\sum_{j=0}^n A_jv^j.
\]
These bracket \(q/a\) on the **whole** half-line: the even-order Taylor remainder of the square root is nonpositive, while that of the inverse square root is nonnegative at \(q>0\), extending after multiplication at \(q=0\). Integrating with the actual positive matrix measure gives Loewner width \(A_n\int v^{n+1}\,dM\), multiplied by \(a\) (and the original odd-period factor where required). The moments are finite linear combinations of genuine higher integer-clock readings of the correct parity via the hyperbolic Chebyshev identities. No assumed support cutoff or fixed-field orientation enters; one must still certify the actual integrated moments at the required original current scale.

For multiple distinct positive pivots \(u_i\), let \(p,r\) be the degree \(\le 2k-1\) Hermite interpolants (values and derivatives) of \(\sqrt X,X^{-1/2}\) respectively, \(X=q^2\). The global Hermite remainder has the same sign everywhere on \(X>0\), so \(Xr(X)\le\sqrt X\le p(X)\). The exact width is \(-\operatorname{lc}(r)\prod_i(X-u_i)^2\), by the double roots at every pivot and the leading coefficient; its coefficient is positive by the inverse-root divided difference. Rational-square pivots give rational coefficients. Two pivots use the same fourth moment as the one-center cubic and allow a narrow enclosure when two bands are individually narrow but widely separated. The two-pivot formula passed 4,096 exact rational fixtures.

For the odd signed gamma remainder, expand \(\sqrt{1+y}\) at zero to order \(k\), denoting the polynomial by \(p_k(y)\). Values of \(2q p_k(q^2)\) integrate against the signed measure by triangular combinations of the native \(D_{1/2},\dots,D_{k+1/2}\). The pointwise difference from \(2q\sqrt{1+q^2}\) is bounded by \(2|\binom{1/2}{k+1}|q^{2k+2}\cosh(\omega/2)\). Domination of the signed measure by the positive matrix measure therefore bounds the remainder on both sides by that coefficient times the \((k+1)\)th reweighted moment. This is a certified width formula once the physical clock values are available, not an evaluated Ward sign.
