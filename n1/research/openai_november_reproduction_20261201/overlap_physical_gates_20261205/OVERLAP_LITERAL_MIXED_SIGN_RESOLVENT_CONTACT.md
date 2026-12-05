# Literal mixed adjoint-overlap contact on the actual AP history

Use the admitted real gauge domain and numerical gap in n1/research/overlap_adjoint_20261205/marked_locality.md: \(H=H^\dagger,\ H^2\succeq g^2 I,\ g=1/\sqrt2,\ \|H\|\le13\), and the actual donor \(D_m=m+(1-m)(1+\mathrm{chir}\,\mathrm{sgn}(H))/2\). The fine Wilson kernel is nearest neighbor, with total forward/backward hop norm bound 8, on the original AP geometry. Only compare path rectangles remaining in this admissible domain. For independent physical link directions or disjoint link families, \(H_i=\partial_i H=P_i H_iP_i\) on their actual endpoint supports, \(H_{12}=0\). This follows from dependence of each hop on only its own adjoint link, with its inverse in the reverse direction; it is **not** true for the overlap \(D_m\). If the parametrization itself shares a link, retain its \(H_{12}\) term.

## Exact literal overlap contact with its distinct fast bridge

Let \(R_t=(H-itI)^{-1}\), \(\delta_t=(g^2+t^2)^{1/2}\). The sign is the symmetric principal-value \(\pi^{-1}\int_{\mathbb R}R_t\,dt\); differentiating once or twice has integrable norm, uniformly under the gap. Thus, at fixed \(m\),
\[
 D_i=-\frac{1-m}{2\pi}\mathrm{chir}\int R_t H_i R_t\,dt,\qquad
 D_{12}=\frac{1-m}{2\pi}\mathrm{chir}\int
 (R_t H_1R_t H_2R_t+R_t H_2R_t H_1R_t-R_t H_{12}R_t)\,dt .
\]
Adjoint color, AP seam and orientation are unchanged. The signs follow from \(\partial_iR=-R H_iR\). With the unit Lipschitz periodic graph distance \(f\), conjugation by \(e^{\kappa f}\) changes \(H\) by at most \(8(e^\kappa-1)\). Choose \(\kappa=\log(1+g/16)\). The conjugated \(R_t\) has norm at most \(2/\delta_t\) by a Neumann series. With \(f\) the distance from one endpoint set, this gives the explicit block bound \(\|P_X R_t P_Y\|\le 2e^{-\kappa d(X,Y)}/\delta_t\), with no volume factor. Inserting support projections in both ordered integrands yields, for disjoint directions,
\[
 \|P_X D_{12}P_Y\|\le \frac{8|1-m|\|H_1\|\|H_2\|}{\pi g^2}
  \sum_{(i,j)=(1,2),(2,1)}
 e^{-\kappa[d(X,P_i)+d(P_i,P_j)+d(P_j,Y)]}.
\]
The integral used here is \(\int\delta_t^{-3}dt=2/g^2\). The literal overlap contact retains the middle fast bridge even close to a physical massless zero. Its trace norm has the independent volume bound
\[
 \|D_{12}\|_1\le \frac{2|1-m|}{\pi g^2}
 e^{-\kappa d(P_1,P_2)}(\|H_1\|_1\|H_2\|+\|H_2\|_1\|H_1\|),
 \qquad \|D_i\|_1\le\frac{|1-m|}{2g}\|H_i\|_1 .
\]
Use weighted middle and unweighted outer resolvents. All finite-rank factors are at the actual Wilson endpoints, not an assumption of finite rank of the sign derivative.

## Massive actual Pfaffian and Wick transport

For \(0<m\le1\), \(G=D_m^{-1}\) obeys \(\|G\|\le1/m\) by the original unitary overlap spectral circle. Resolvent subtraction in the sign integral gives \(\|e^{\kappa' f}D_me^{-\kappa'f}-D_m\|\le (1-m)8(e^{\kappa'}-1)/g\) whenever \(\kappa'\le\kappa\). Thus \(\kappa_m=\log(1+mg/16)\) gives weighted \(\|G\|\le2/m\). In the native plus-exponent convention, ordered two-field Wick contraction is \(-G C^{-1}\), not \(+G C^{-1}\). The exact mixed inverse and vacuum responses are
\[
 G_{12}=GD_1GD_2G+GD_2GD_1G-GD_{12}G,\qquad
 \partial_{12}\log p_m=\tfrac12\operatorname{Tr}(GD_{12}-GD_2GD_1).
\]
The middle \(R_t\) in the literal term has fast rate \(\kappa\), while any segment containing \(G\) can be bounded at \(\kappa_m\). For example \(\operatorname{Tr}(GD_{12})\) has a bound \(C_g(1-m)m^{-1} \min(\operatorname{rank}P_i)\|H_1\|\|H_2\|e^{-(\kappa+\kappa_m)d(P_1,P_2)}\): cycle each integrand to \(\operatorname{Tr}(H_i R_t H_j R_tG\,\mathrm{chir}\,R_t)\) and price the two distinct off-site segments. In comparison \(\operatorname{Tr}(GD_2GD_1)\) has the same prefactors with \((1-m)^2/m^2\) and \(e^{-2\kappa_m d}\), cycling the double sign integral to two off-site \(R G\,\mathrm{chir}\,R\) segments. These are independent terms; the bounds do not identify their signs or force cancellation. Vacuum anchored inclusion–exclusion integrates the exact mixed trace over the actual path rectangle.

## Raw massless interpretation and the exact blocked source contact

At \(m=0\), retain physical zero sectors. The literal contact bound gives a raw cofactor insertion without using \(D_0^{-1}\): \(A=CD_m\), \(A_{12}=CD_{12}\) is skew and decomposes into skew Takagi pairs with sum of magnitudes \(\|A_{12}\|_1/2\). For an ordered \(2r\)-pin polynomial, differentiating the original Grassmann exponential at fixed pin coefficients inserts one literal bilinear \(A_{12}\), bounded by \(F_{r+1}\|A_{12}\|_1/2\) times the exterior volume of the actual pin rows (bound using the ordered complementary singular-value envelope from ordered_source_minors.md). The separate double insertion costs at most \(F_{r+2}\|A_1\|_1\|A_2\|_1/4\) times that volume. Both hold at a zero and include the original oriented raw coefficient as the object of the estimate; they do not divide by the vacuum. Do not claim a separation gain of the double insertion in a possibly singular full raw cofactor. Here products at excessive source degree vanish identically.

For actual blocked source transport (uv20_exact_blocking.md and axial_block_contacts.md), use \(\xi=\sum_j b_j^{-1/2}Q_{b_j}^{\mathsf T}\eta_j\), \(K=GC^{-1}\), and the actual block noise/contact \(N(U)\) **inside the same fine fiber**. At positive mass choose the original odd-source insertion \(e^{\xi^T\psi}\) with \(\xi\) anticommutes with \(\psi\). The source exponent from the plus Gaussian is \(\frac12\xi^T K\xi+\frac12\eta^T N\eta\), writing \(N\) with the sign appropriate to whichever exact raw or axial-adjusted source polynomial is under comparison. Its mixed derivative is exactly
\[
 \tfrac12\xi^T K_{12}\xi+\xi_1^T K_2\xi+\xi_2^T K_1\xi
 +\xi_{12}^T K\xi+\xi_1^T K\xi_2+\tfrac12\eta^T N_{12}\eta .
\]
This uses the Grassmann symmetry of the skew bilinear on two odd vectors. Apply the product rule also to the oriented vacuum and any genuine explicit source coefficients; use polynomial differentiation rather than Gaussian inverse at \(m=0\).

The full axial contact need not have microscopic exponential locality in the distance between pivot links. Its fine–coarse block is \(b^{-1/2}C^{-1}Q_b^{\mathsf T}\) for \(b=3^j\). At identity links take \(x=(b-1)e_1\) inside the root's cell whose actual iterated coordinate tree follows one straight spatial axis, using each successive fine link once. Its row has weight \(b^{-2}\). Vary two of those links distance comparable to \(b\) apart, both with a norm-one real adjoint infinitesimal generator \(X\). The mixed contact entry is exactly \(b^{-5/2}C^{-1}X^2\) up to path orientation and transpose, nonzero of norm \(b^{-5/2}\) (take a planar generator, \(\|X^2\|=1\)). This is compatible with block-scale locality; it is an obstruction only to assigning the fast kernel bridge to each *literal* transported contact. Same-depth \(Q_bQ_b^T=I\) and eventual physical axial cancellations are not contradicted. No claim that the complete marked observable has this as an uncanceled lower bound, or that any normalized infrared Ward error has been controlled.
