# Pure-Wilson upper bound on preferred-center nonclosure, and a true tester transfer criterion

This follows RG_NATIVE_CENTER_SECTOR_OBSTRUCTIONS on the original periodic four-dimensional \(SU(2)\) link torus, \(\beta=4\log N\), \(N\ge36\). The new estimate is genuinely for the full pure-Wilson gauge law, with all links integrated and no flat exterior. It does not assume the center flag is reflection positive under the strict-strip Pfaffian/tag donor, nor identify the latter with the pure gauge law.

Let \(S=\sum_p(1-\mathrm{ReTr} U_p/2)\), \(\mu_\beta=Z_\beta^{-1}\exp(-\beta S)\,dU\), and \(B=\{db\ne1\}\) for the preferred center plaquette sign sheet. The earlier Bianchi and local patch argument implies that any field in \(B\) has a translated bounded four-edge dual defect path whose primal faces satisfy \(V=\sum_{p\in\mathcal P}(1-|\mathrm{ReTr} U_p/2|)\ge16/9\), leaving at most \(8^4N^4\) candidate patches. Choose a fixed integer block width \(b\), large enough to put each candidate patch strictly inside a block, e.g. \(b=12\). Neither \(\mathcal P\) nor the block count depends on the field.

## Native patch exponential moment by reflection doubling

For a reflection through an integer coordinate plane, use the complementary opposite plane or seam. On even \(N\) both cuts are through site layers. Condition on both layers' links parallel to the cut; the two sides' identical reflected factors are independent because each plaquette is contained in one closed side. Boundary-only factors stay in the positive conditional measure. On odd \(N\) the opposite cut is midway between layers. Its normal seam links are a matching. For gauge-invariant test functions on the sides, use a gauge change on one seam layer to fix those links to the identity, integrating out their independent normalized Haar. This is a product Haar change of variables on the remaining links (first condition on the crossing links); there is no change to the test functions. Each crossing plaquette then contributes \(\exp(\beta\,q(U)\cdot q(V))\) between the two reflected tangential links, up to a positive constant. The quaternion dot product is \(\mathrm{ReTr}(UV^\dagger)/2\). The exponential has a nonnegative sum of products of identical real coordinate monomials on the reflected sides. Thus after expanding crossing factors and, when present, conditioning on the site-layer links, the mixed form is positive semidefinite. It obeys reflection Cauchy–Schwarz; the same expansion also handles complex conjugation if needed. This elementary argument uses no signed Pfaffian in the gauge density.

For \(0\le\lambda\le1\), write \(f=\exp(\lambda\beta V)\). Compare one copy with its mirror using reflection Cauchy–Schwarz. Reflection invariance makes the two square factors equal, so \(\mu_\beta(f)^2\le \mu_\beta(f\theta f)\). The same step applies to a product of placed copies when all its support lies on one side. In direction \(i\), choose a site plane at the edge of the occupied stripe and grow that stripe by successive doubling of its width \(b\). With \(M\) the largest power of two such that \(bM\le N\), each pre-doubling width is at most \(N/2\) (or \((N-1)/2\) for odd \(N\)). Every placed patch lies strictly within its block. After four directions one has \(M^4\ge(N/2b)^4\) disjoint patch copies, and
\[
 \mu_\beta(f)^{M^4}\ \le\
 \mu_\beta\!\left(\prod_{\mathcal P'}e^{\lambda\beta V_{\mathcal P'}}\right)
 \ \le\ Z_\beta^{-1}.
\]
For the last inequality, each projective face excess is at most the corresponding fundamental excess; disjoint supports and \(\lambda\le1\) make the total unnormalized integrand at most one. This is a partial chessboard dissemination: exact divisibility of \(N\) by \(b\) is unnecessary.

For all links of angle \(\le\epsilon=1/(4\sqrt\beta)\), each plaquette angle is \(\le4\epsilon\) by the bi-invariant metric, and its excess is \(\le1/(2\beta)\). Normalized Haar angle density is \((2/\pi)\sin^2\theta\); \(\sin\theta\ge2\theta/\pi\) on the relevant cap bounds this single-link event below by \(1/(24\pi^3\beta^{3/2})\). There are \(4N^4\) links and \(6N^4\) plaquettes, hence
\[
 Z_\beta \ge \exp(-3N^4)(24\pi^3\beta^{3/2})^{-4N^4},
 \qquad
 \mu_\beta(e^{\lambda\beta V}) \le
 \exp\!\left((2b)^4[3+4\log(24\pi^3\beta^{3/2})]\right).
\]
The large fixed power is harmless asymptotically; this is not a useful small numerical upper bound at \(N=36\). Markov at \(\lambda=1\) and the earlier path count give
\[
 \mu_{4\log N}(B)\ \le\ N^{-28/9+o(1)}.
\]
This covers *local nonclosure*, not closed nontrivial center flux or low plaquette magnitude.

## Apply tester transfer to the global event, not to each patch

Let \(\Lambda\) be an actual normalized positive tester law, not an arbitrary proposal. For an augmented gauge/tag history, choose as reference \(\mu_\beta\) with its genuine normalized unweighted conditional primitive seed law; since \(B\) depends only on gauge links, that reference has the same bound. Write \(L=d\Lambda/d\mu_{\rm ref}\). With \(p>1\), \(q=p/(p-1)\), globally
\[
 \Lambda(B)\le \|L\|_{L^p(\mu_{\rm ref})}\,
     N^{-28/(9q)+o(1)}.
\]
Thus every one of the four necessary actual normalized positive testers is covered if its likelihood norm obeys this scale, e.g. subpolynomial at any fixed \(p>1\). One need not pay a second \(N^4\) union bound under \(\Lambda\). Alternatively binary relative entropy gives
\[
 \Lambda(B) \le
 \frac{D(\Lambda\|\mu_{\rm ref})+\log2}
      {\log[1/\mu_{\rm ref}(B)]},
\]
so \(D=o(\log N)\) suffices. For an event of reference probability zero use absolute continuity directly. Both criteria can use the marginal likelihood on link variables; conditional averaging over auxiliary seeds can only improve the \(L^p\) norm and entropy. No one has established these tester bounds for the actual extensive Pfaffian and flags. In particular uniform small marginal entropy per site is far too weak. If an exact likelihood bound is available only between one tilt and an already verified tester law, the transfer can be repeated at that stage with that tester's already proved nonclosure rate; it cannot skip the first pure-to-native comparison.

For the two separated mass tilts specifically, the strict-strip donor has the original heat-diagonal bound from RG_NATIVE_RELATIVE_MASS_COLLAR. Along an admitted mass path, writing \(A^{-1}=H_U^{-1/2} S H_U^{-1/2}\), \(\|S\|\le C\), gives \(|\operatorname{Tr}(A^{-1}B_v)|\le C'\|v\|_1\) because \(B_v\) is sitewise with fixed spin/color rank and \(\operatorname{Tr}(P_xH_U^{-1}P_x)\le C''\). Hence \(|\log X|\le C a\|v\|_1\) uniformly on that actual admitted path (similarly for Y). The likelihood of the normalized f, g, fg tilt relative to the same untilted donor is bounded by \(\exp[2C(a\|v\|_1+b'\|w\|_1)]\) using its positive normalizer, where \(b'\) is the other mass interval. This removes an extra tilt penalty for bounded compact-source norms if the true untilted donor nonclosure estimate is supplied; it cannot prove that estimate. It also does not control the broader swap-replica testers whose weights are not just these four mass tilts.

The 46,136 exact replay checks cover geometric count/coverage and half-side positioning, quaternion seam kernel identity via positive polynomial truncations, local probability exponent, and the benefit of global-vs-local Hölder in exact rational exponents. This does not certify the unrestricted strict-strip tilted bad mass, wrapping-flux probability, Ward sign, or any score.
