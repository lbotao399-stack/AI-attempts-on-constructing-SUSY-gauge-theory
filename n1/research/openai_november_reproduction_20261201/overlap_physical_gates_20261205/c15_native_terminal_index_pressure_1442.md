# C15: volume-order cavity variance lower for the invariant terminal index

Use the actual first-width positive terminal body \(p_A=|\operatorname{Pf}(CA)|\) with rooted \(b=3\) averaging and the AP overlap signs. The index \(I\) is the complex index of the fine overlap operator. Unlike the original microscopic massless vacuum, this terminal body is positive and has the uniform [C01 gap](../overlap/C01_FIRST_PHYSICAL_GAP.md). The result bounds the raw invariant mode, not the physical index-subtracted C15 susceptibility.

Choose \(M\ge c_LV\) fixed-size cavities, each separated by a sufficiently large fixed distance \(L\), with no plaquette or averaging block meeting two cavities. Use coarse-compatible translations away from the AP display seam if convenient. Let \(\mathcal E_i\) be the actual conditional heat bath on the entire cavity \(i\) (as a static conditional expectation), \(Q_i=1-\mathcal E_i\), and \(u_i=Q_i I\). These cavity operators need not be composed of admissible one-link moves and may jump index sectors. The one-link generator itself keeps the index invariant.

By [the compact surgery and terminal comparison](rg_c15_native_multicavity_index_tails_1412.md), outside a bad marginal of probability \(O(\beta^{-1})\), each cylinder has two exact index values separated by four and each has conditional probability at least \(p_\beta=e^{-C\beta}\). At least one value is at distance at least two from the true conditional mean. Thus
\[
 D_*=\sum_i\|u_i\|_2^2\ge cVp_\beta.
\]
In particular this lower bound is linear in the probability, not the product of the probabilities of the two index atoms. Simultaneous compatibility of all cavities is not assumed.

## Uniform two-cavity comparisons

With all other variables frozen, the actual collar support for the two selected cavities is Cartesian. Consider four genuine configurations obtained by mutually independent choices in the two cavities. The Hermitian Wilson kernel has no mixed link insertion across the two cavities, and its first changes have fixed-rank support near the respective cavities. The mixed resolvent difference is a sum of terms with one insertion from each cavity, joined by exponentially decaying resolvents. Integrate a fixed gapped contour to get a mixed signed trace at most \(C e^{-c d(i,j)}\). For \(L\) sufficiently large this is less than one index unit, so the mixed index difference vanishes **exactly**, uniformly in all four configurations. Therefore \(I(u,v)=a(u)+b(v)+{\rm const}\) on each two-cavity fiber, regardless of index disconnectedness.

For the terminal log Pfaffian the analogous mixed trace bound holds without quantization. The gapped donor contours give first differences of \(D\) exponentially anchored near the corresponding cavity and mixed differences exponentially small in trace norm. The rooted averaging projection has fixed range and vanishing mixed insertion across the two cavities. Forming \(A^\dagger A\) adds only mixed differences and products of the two separated anchored first differences. By C01 the positive \(A^\dagger A\) has a fixed spectral contour for its logarithm; its exponentially local resolvents give \(C e^{-c d(i,j)}\) for the mixed trace log by the same argument. Thus the exact two-cavity density differs from the product of its **own** true marginals by relative \(O(e^{-c d(i,j)})\). To see the normalization explicitly, anchor one allowed configuration in each cavity: the mixed log comparison gives a product of two one-variable weights times a factor \(e^{\pm C e^{-cd}}\), and integrating the rows and columns gives the same comparison to the true marginal product. Wilson and collar have exactly zero mixed log difference on this fiber.

Center \(a,b\) in the true cavity marginals. The density comparison implies \(\|\mathcal E[a(u)\mid v]\|_2\le C e^{-cd}\|a\|_2\) (integrate the centered variable against the conditional density minus its marginal), and similarly for \(b\). Also \(\operatorname{Var}(a(u)\mid v)\) is comparable below to the true marginal variance by the same relative bounds. Since \(u_i=a(u)-\mathcal E[a(u)\mid v]\) and \(u_j=b(v)-\mathcal E[b(v)\mid u]\), these statements and the product-marginal covariance zero show
\[
 |\langle u_i,u_j\rangle|
 \le C e^{-cd(i,j)}\|u_i\|_2\|u_j\|_2.
\]
This follows first on every genuine two-cavity fiber and then globally by Cauchy–Schwarz in the frozen exterior. Exponential packing and Schur's bound give \(\|\sum_i u_i\|_2^2\le C D_*\). On the other hand \(\langle I-\mathbb E I,\sum_i u_i\rangle=D_*\) by the orthogonal-projection identity. Hence
\[
 \operatorname{Var}_{p_A}(I)\ge c V e^{-C\beta}.
\]
No independence of cavity increments was assumed.

## Small index tilt of this same terminal law

On compatible even tori the [native curvature count](rg_native_curvature_clr_and_pressure_1542.md) at \(s=0\) gives \(|I|\le C(1+E)\), with \(E\) the total Wilson deficit. Form the diagnostic tilted law with density proportional to \(p_A e^{hI}\) under the same Wilson/collar/Haar weight. For \(|h|\le c_0\beta\) small enough, the uniform terminal upper/lower bounds \(e^{\pm CV}\) from C01, the matched bare thermal pressure at \(\beta/2\) and \(\beta\), and parity \(\mathbb E_{p_A} e^{hI}\ge1\) give a tilted action tail \(P_h(E>T V/\beta+x)\le e^{-cV-c'\beta x}\) for sufficiently large fixed \(T\). Indeed pay \(e^{C|h|} e^{\beta E/4}\) for the tilt, and on the tail peel a further \(e^{-\beta E/4}\) from the Wilson exponential, comparing the remaining partition to that at \(\beta/2\). Coarse translation then gives \(O(\beta^{-1})\) first moments for each fixed local plaquette in each represented translation orbit, preserving the good-exterior probability. A fixed cavity edit changes the index by at most a constant by trace-norm locality, so the target probabilities still cost at worst \(e^{-C\beta}\) on this tilt range. Its mixed log factor is precisely \(h\) times the vanishing mixed index difference, so the same innovation proof holds for the tilted law. In particular \(\partial_h^2\log\mathbb E_{p_A}e^{hI}\ge cV e^{-C\beta}\) throughout this range. Constants are not optimized, so at \(\beta=4\log N\) this does **not** assert a nonzero thermodynamic susceptibility. The existing index subtraction removes this invariant contribution; a bound for the remaining long-wavelength source is still required.
