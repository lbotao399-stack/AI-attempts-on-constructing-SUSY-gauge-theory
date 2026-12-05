# Source-dressed two-cluster log-Pfaffian connector, with exact ordered contacts

The differentiation formulas below are exact skew-matrix identities. The quantitative triangle bound is conditional on a gapped AP comparison operator with an actual site Green estimate \(\|G_{xy}\|\le C e^{-c d(x,y)/\beta}\), \(G=D^{-1}\), and on additive localized variations. A gapped local Wilson strip may supply those inputs as a comparator; this packet does not identify that strip with the literal overlap operator. The nonlinear sign in the literal overlap generically couples disjoint link moves, so one must retain \(D_{12}\), the nonlocal tails of \(D_i\), and all original source contacts. No fixed-heavier endpoint, original overlap gap, or optimal signed normalized estimate is assumed.

For the additive localized comparator only, choose two independent compact link or cluster paths on the same good fiber, \(t_1,t_2\in[0,1]\), with endpoint-support projections \(P_1,P_2\) and no common active hops. \(D(t_1,t_2)=D_{00}+\Delta_1(t_1)+\Delta_2(t_2)\), so \(A_i=\partial_iD\) is actually supported on \(P_i\) and \(\partial_1\partial_2D=0\). The \(t_i\) are paths in the true fundamental-link group; don't interpolate the link matrices linearly. Let \(p(\mathbf z,t_1,t_2)\) be the oriented Pfaffian in vacuum charge units with the actual ordered bilinear source polynomial inserted, evaluated formally in commuting square-zero variables \(\mathbf z=(z_1,\ldots,z_r)\). On the good fiber \(p(\mathbf0)>0\), so \(\log p(\mathbf z)\) and division by \(p(\mathbf0)\) are formal finite operations. A fixed ordered \(2r\)-pin monomial can be represented by grouping its ordered factors into adjacent bilinears, and each bilinear in the Gaussian action is an explicitly oriented rank-two skew update \(K_a\), \(B_a=C^{-1}K_a\). Fix the exact Grassmann source sign so extracting \(\prod z_a\) produces the original ordered raw coefficient. This does not replace a coincident contact by a product of separately normalized rows; any true mixed-source term in the source polynomial must be retained. All statements extend by multilinearity over the stated finite source/spin sum.

Define the anchored mixed logarithm
\[
 R_{12}(\mathbf z)=\log p_{11}(\mathbf z)-\log p_{10}(\mathbf z)
                  -\log p_{01}(\mathbf z)+\log p_{00}(\mathbf z).
\]
Each coefficient is the integral of its true \(\partial_1\partial_2\) derivative over the compact path square. If the bilinear source coefficients are frozen on the exterior, \(D+\sum_a z_a B_a\) has no mixed matrix derivatives. For a subset \(I\) of source labels, fixing label 1 first in every trace gives
\[
 [z_I] R_{12}
 =\int_0^1\!\!\int_0^1
 \frac{(-1)^{|I|+1}}{2}
 \sum_{\pi\in {\rm Perm}(\{2\}\cup I)}
 {\rm Tr}(G A_1 G A_{\pi_1}\cdots G A_{\pi_{|I|+1}})\,dt_1dt_2 ,
\]
where \(A_a=B_a\) for source labels. This follows by differentiating \(\partial_1\log p=\mathrm{Tr}(G A_1)/2\) and using \(\partial G=-G(\partial D)G\); signs and the two directions of the connector are fixed. For \(I=\varnothing\) this is the exact signed vacuum connector \(-\frac12\int{\rm Tr}(G A_1 G A_2)\). For one local onsite source \(B\) at a site set \(S\), it is
\[
 \tfrac12\int {\rm Tr}(G A_1 G A_2 G B+G A_1 G B G A_2).
\]
Thus its magnitude is bounded by \(C\|B\|\,e^{-c[d(1,2)+d(2,S)+d(S,1)]/\beta}\) for bounded endpoint ranks, in the original charge and mark units. For a bilinear between distinct pins \(x,y\), keep the allowed oriented rank-one pieces: a source factor may jump from \(x\) to \(y\) and charge no Green decay across that jump. Each surviving route goes from one pin through both cluster supports to the other, e.g. \(d(x,1)+d(1,2)+d(2,y)\), with the reverse endings and cluster order from the actual trace. For higher marks the bound is the sum over the actual cyclic routes with all free propagating segments priced; no independence of the Pfaffian or imaginary-time arcs is used. A term with endpoint supports having \(s_j\) sites can be bounded directly by their finite site sums, or \(\|P_iGP_j\|\le C\sqrt{s_i s_j}\,e^{-c d(i,j)/\beta}\). The theorem does not hide these factors for macroscopic clusters.

Actual source dependencies must be included. For a general analytic signed skew source polynomial, let \(A_L=\partial_L D(\mathbf0,t)\) for each nonempty set \(L\) of distinct labels in \(\{1,2\}\cup I\), including local clover/transport derivative contacts if the marked variables touch the cluster. The exact log-Pf differentiation rule is the sum over set partitions \(\mathcal P\) of the labels and cycles on the blocks:
\[
 \partial_{\{1,2\}\cup I}\log p=
 \frac12\sum_{\mathcal P}(-1)^{|\mathcal P|-1}
 \sum_{\text{cyclic orders on }\mathcal P}
 {\rm Tr}(G A_{L_1} \cdots G A_{L_{|\mathcal P|}}).
\]
Fix the block containing label 1 as the initial block; no extra factorial. In particular at one source the two extra negative contacts are \(-\frac12{\rm Tr}(G D_{1z}G A_2 + G D_{2z}G A_1)\), and the one-block contact is \(+\frac12{\rm Tr}(G D_{12z})\) (the vacuum \(D_{12}\) vanishes). For exterior-supported fixed marks, derivatives involving the mark can vanish, but even then the literal overlap may have a nonzero vacuum \(D_{12}\). In particular the two-block term also contains \(-\tfrac12\operatorname{Tr}(G D_{12}G B)\) when the vacuum has a mixed derivative. The set-partition formula is the statement usable without the additive-locality assumption. A contact merges supports and must be priced with its actual geometry, not assigned an artificial separated Green factor.

The relation to a full raw marked coefficient is exact in the orientated nilpotent algebra. For \(P_{ab}(\mathbf z)=p_{ab}(\mathbf z)/p_{ab}(\mathbf0)\),
\[
 P_{11}(\mathbf z)=
 \frac{P_{10}(\mathbf z)P_{01}(\mathbf z)}{P_{00}(\mathbf z)}
 \exp(R_{12}(\mathbf z)-R_{12}(\mathbf0)).
\]
The physical scalar \(p_{11}(\mathbf0)\) is restored for the undivided marked numerator, and uses its actual signed vacuum connector \(R_{12}(\mathbf0)\), not its absolute determinant. Thus the linked logarithm can be dropped only with its explicit error: all products of one-defect responses already present in the ratio must remain. For example \(\partial_{12}\) of an ordered four-pin Wick polynomial includes products of a single-defect derivative on each of two distinct contractions; those need not pay the intercluster bridge. They are not part of the cyclic connector, and the exact exponential/ratio accounts for them without incorrectly calling them negligible. Fixed-degree coefficients of the linked error are bounded by the listed cycle sums and the finite product-rule factors, since \(P_{ab}\) are uniformly bounded in each fixed coefficient by the actual Wick polynomial/site bounds on the good class.

The comparison is same-history and at a fixed exterior or on a genuine common good class. Outside that class use the actual undivided complementary-cofactor controls, never the formal ratio; no bound relative to the propagated signed Ward scalar follows from the triangle by itself. An integrated positive mass-source marker can instead use the already proved native scalar denominator. No assertion about fixed-heavy source maps, the full UV Ward hierarchy, or score closure.
