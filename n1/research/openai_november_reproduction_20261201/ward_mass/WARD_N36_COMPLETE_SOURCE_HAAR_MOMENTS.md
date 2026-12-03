# Exact N36 physical source-link Haar elimination

Retain the bare physical crossing grading in [the degree and color projection](WARD_N36_PHYSICAL_BRIDGE_DEGREE_AND_COLOR_PROJECTION.md). Only \(z^3,z^5,z^7\) remain after the source Haar integral. Use the same single-bond compressed dressing as in [the N48 reader calculation](WARD_N48_PROMOTED_READER_EXACT_CUBIC_MOMENTS.md), with the actual **N36** compressed local free covariance \(d\). Set \(q=(t,rn)\), \(P_n=I-nn^\mathsf T\), \(J_n v=n\times v\) in the corresponding orientation, \(L=1+4d(1+d)r^2\). The local vacuum is \(p=L^2\); the oriented color dress is
\[
 \xi_\sigma=[2(1+2d)r^2P_n-2\sigma trJ_n]/L .
\]
The original fixed Majorana and Grassmann slot ordering defines the skew coefficient of this dress. On the exterior algebra of the crossing slots the marked source factor is \(p\,\ell_n\exp B_{\rm dressed}\), with \(\ell_n\) the original axis-parallel, \(r n\)-linear pin: all its contractions with the update vanish. This is a Gaussian polynomial identity continued through any singular local block by the original finite Wick polynomial.

For \(z^3\), exactly one dressed update contributes, with integrated color factor
\[
 E_n[p\, r n_i(\xi_\sigma)_{jk}]
   =-(2\sigma/3)t r^2L\,\epsilon_{jik}
\]
in the indicated generator convention, using \(E[n_i n_l]=\delta_{il}/3\). The symmetric \(P\) term vanishes. For \(z^5\) there are two dressed updates; only \(PJ,JP\) contribute, with common radial factor \(t r^4\). Angular moments have degree at most four. For \(z^7\) there are three dresses. In endpoint coordinates their coefficients are the \(3\times3\) minors of the active rank-four off-diagonal block (two spin copies of \(n^\perp\)); the complementary entries are those of \(\det(X)X^{-1}\) in the actual slot order. The product \(p\det X\) has radial magnitude \(16r^4\) because \(\det(\xi_\sigma|_{n^\perp})=4r^2/L\) on each spin copy. The inverse is \((1/2+d)P_n+\sigma tJ_n/(2r)\) on the plane. Each endpoint top form is even in \(n\) (two area forms, each linear in \(n\)). Thus only the \(J_n\) term survives against the pin, giving the same \(t r^4\) radial factor. It uses angular moments of degree at most six; all can be contracted by the usual sphere pairing formula \(E[n_{i_1}\cdots n_{i_{2k}}]=(2k+1)!!^{-1}\sum_{\rm pairings}\prod \delta\). Do not use an inverse at \(r=0\): the identity for the polynomial extends there.

For the independent \(q_0\) source law proportional to \(e^{bt}\) with \(b=6\beta_N\),
\[
 E_b[t r^{2k}]=(2k+1)!!\,b^{-k} I_{k+2}(b)/I_1(b)
\]
by differentiating the Haar radial integral with \((1-t^2)^k\). Thus the two means are \(E_b[t r^2L]=3I_3/(b I_1)+60d(1+d) I_4/(b^2 I_1)\) and \(E_b[t r^4]=15I_4/(b^2 I_1)\). The unnormalized coefficient has the common factor \(2I_1(b)/b\). This eliminates the complete source link, both angle and radius, before later sink integration. It neither replaces the coupled sink law by independent axes nor evaluates the resulting Ward signs.

For the unmarked source vacuum keep the even antipodal terms in the \(k=0,\ldots,4\) minors: \(L^2\), \(2(1+2d)r^2 L P\), the \(PP\) and \(JJ\) terms with radial factors \(r^4\) and \(t^2r^2\), the complementary \(P\) term at \(r^4\), and the \(16r^4\) top form. These need only the radial moments of \(1,r^2,r^4\), where \(E_b[r^{2k}]=(2k+1)!!\,b^{-k}I_{k+1}(b)/I_1(b)\). They are source factors in the full cross vacuum, not permission to drop cross bridges from its denominator.

An exact axial replay in \(\mathbb F_{65537}\) checked 1,224 odd parts of \(k=1,2,3\) minors using \(X=\operatorname{diag}(\xi_\sigma,\xi_\sigma)\), both \(\sigma\), the three \((t,r)=(3/5,4/5),(5/13,12/13),(0,1)\), and \(d=-1/32,1/5,0\). The complementary entry for omitted row \(i\), column \(j\) has the factor \((-1)^{i+j}8\sigma tr^4 J_{ji}\), in particular with the transposed indices. The replay tests the local axial algebra, not the full ordered sink pairing.
