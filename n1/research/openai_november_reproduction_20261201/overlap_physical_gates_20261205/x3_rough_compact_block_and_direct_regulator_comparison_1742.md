# X3: a genuine rough compact block producing neutral ultrasoft slots, with a true conditional lower bound

This gives a deterministic, strictly admitted, rough-scale singular surgery on actual side-\(N\) AP overlap fields plus a weak but bona fide conditional probability under the positive \(G_N\) law. It does not estimate ambient prevalence or polynomial relative pressure. Relative limits use the native \(Z_0\) throughout; the block probability uses its own genuine conditional normalization and is not extrapolated to the \(u=0\) comparison.

## Literal compact surgery at rough thermal curvature scale

Take a divisor \(L=32\cdot3^\ell\) of \(N=32\cdot3^j\) with \(L\asymp\beta^{1/4}\), \(B=2\pi/L^2\), and \(W=A L\log N\) (round integer lengths appropriately). Choose a site-centered 4D cube far inside one AP chart, with a central plateau cube of side comparable to W, smoothly cut off to zero within a slightly larger cube having a flat shell. Prescribe ordinary diagonal fundamental SU(2) links with real angles
\[
 A_2(x)=B(x_1-c_1)\chi(x),\qquad A_4(x)=B(x_3-c_3)\chi(x),\qquad A_1=A_3=0,
\]
where \(\chi=1\) on the central cube, is zero near the outer boundary, and has discrete first differences bounded by \(C/W\). Links are \(e^{i A_\mu(x)\sigma_3}\), so the angle may be large but its finite differences give every compactly changed plaquette chord \(\le C B\). In the central cube the 12 and 34 chords are exactly the nonzero constant-flux plaquettes \(e^{iB\sigma_3}\), with magnitude comparable to \(\beta^{-1/2}\); this is not an \(\epsilon=o(\beta^{-1/2})\) cold pattern. The field remains well inside the genuine positive collar. Its gauge energy on changed plaquettes is \(O(B^2W^4)\), which is \(O((W/L)^4)\). The collar log loss is also \(O(B^2W^4)\) by smooth evenness near the identity. Exterior links are untouched. The actual construction can be done with any common bare exterior that equals identity on the outer collar shell so that the reference flat fill and this compact fill match it exactly and are both admissible. For the globally flat exterior, scaling the compact angles gives a collar-safe analytic path to the exact free AP field.

Within the central cube the actual links equal the compactly adjusted phases of the positive self-dual constant-flux reference from 16:12, whose seams can be placed outside this cube, and whose center offsets are harmless flat reference phases. Its charged zero projector P has rank \(q\asymp (N/L)^4\), a uniform native charged hard gap \(c/L\), and off-region projector bound \(C e^{-c\,{\rm dist}/L}\). The prior count proof used the true constant-flux continuum wrong-chirality lower bound, native covariant sampling/mollification at every flat Bloch angle, actual gap plus index, and Combes–Thomas. No change of thermal spin line is made here. Gauge-equivalent period-L tiling makes the trace of P in each complete L-cell equal.

Place a smaller cube \(A_0\), a union of whole L-cells, strictly inside the matching plateau. Then \(f=|A_0|/V\asymp (W/N)^4\) and
\[
 \operatorname{Tr}(P1_{A_0}P)=f q\asymp (W/L)^4.
\]
This fraction tends to zero, so one must not assume a fixed operator lower bound. Instead \(P1_{A_0}P\) is a contraction of rank at most q; its spectral subspace of eigenvalues \(\ge f/2\) has dimension at least \(c f q\). On it every \(v\) has representation \(v=P1_{A_0}v'\) with \(\|v'\|\le 2f^{-1}\|v\|\). Cut with the indicator of a larger cube \(B_0\), still inside the matching plateau and a distance \(c W\) from both \(A_0\) and the nonmatching exterior. Then
\[
 \|(1-1_{B_0})v\|\le C f^{-1}e^{-cW/L}\|v\|.
\]
The original true overlap of the compactly filled block differs from the constant-flux reference on inputs supported inside \(B_0\) by at most \(C e^{-cW}\), by the fixed-gapped Wilson sign resolvent identity and locality: its changed stencil lies a distance \(cW\) away. This conclusion needs no spectral assumption about an arbitrary admitted common exterior beyond the genuine Wilson gap. Consequently
\[
 \|D 1_{B_0}v\|\le C(f^{-1}e^{-cW/L}+e^{-cW})\|v\|
\]
on an almost-isometric subspace of dimension \(\gtrsim K=(W/L)^4\). Selecting the fixed A in \(W=A L\log N\) sufficiently large makes the residual \(N^{-a}\) for any specified a; the factor \(f^{-1}=O(N^4)\) was kept. Singular min–max yields \(cK\) actual microscopic positive-or-zero slots. For disjoint prepared blocks, chosen separated by fixed multiples of W, the cutoff trial subspaces have disjoint support. To infer a multi-block singular count one may allow the triangle factor \(\sqrt J\le\sqrt V\) in the residual for J simultaneous blocks and increase the fixed A; the same local cutoff argument then gives summed dimension \(\gtrsim J K\). Their action cost is additive \(O(JK)\).

With globally flat exterior the exact compact field and all its scaled versions have overlap index zero by native Wilson gap invariance (free AP is invertible), and the literal determinant is real analytic in the scaling parameter and nonzero at 0. Therefore choose a regular value arbitrarily close to 1. Weyl continuity preserves \(cK\) strictly positive \(N^{-a}\) singular slots. This is a **regular neutral** rough block example, not an exact topological zero sector. With arbitrary common admissible exterior one only claims the actual positive-or-zero ultrasoft count; no index-zero or regularity is assumed for it. With all touched links fixed within sufficiently small chord \(\varepsilon=N^{-a'}\) of the selected fill, \(a'>a\), strict collar and count persist by the literal Wilson sign operator estimate. A regular fill at each finite N also has some open regular neighborhood, though the uniform \(\varepsilon\) statement for counting need not imply every point is regular (and the positive G law does not need regularity).

## Direct finite-link comparison for the real growing regulator

Let U,U' be any two actual strict-collar fields differing on at most r fine links. The difference of the two Hermitian Wilson stencils has rank \(\le Cr\). Approximate the sign on their shared uniformly gapped spectrum by a polynomial of degree d with operator error \(Ce^{-cd}\). Such a polynomial exists explicitly by approximating \(H(H^2)^{-1/2}\) through its uniformly convergent positive-interval series in \(H^2\). The difference of the two polynomial evaluations has rank \(O(rd)\), not \(O(rd^2)\): by the telescoping \(H'^j-H^j=\sum_{i=0}^{j-1}H'^i(H'-H)H^{j-1-i}\), all their column ranges lie in the sum of the \(d\) shifted difference ranges \(H'^i{\rm Ran}(H'-H)\). Thus \(D'-D\) differs from an actual \(O(rd)\)-rank matrix by \(Ce^{-cd}\) in operator norm.

For the growing comparison \(k=N,m=1/N\) apply directly to singular values the single-slot spectral function
\[
 f_k(s)=\tfrac14\log[s^2 h_k(m^2(s^{-2}-1))],
\]
with its finite exact-zero limit. It is increasing: for \(x=m^2(s^{-2}-1)\), \(\partial_s f_k=(1/2s)[1-(x+m^2)I'_k(x)]\), and \((x+m^2)I'_k(x)\le1\), since the factor corresponding to j=1 is \((x+m^2)/(1+x)\) and the others are \(\le1\). Furthermore \(1-(x+m^2)I'_k(x)\le\sum_{j=1}^k(1+jx)^{-1}\). Using this below \(m/\sqrt{\log k}\) and \(1/(2s)\) above gives global Lipschitz \(C\sqrt{1+\log k}/m\). Its range length is \(O(\log N)\) for the growing k in question, by the exact zero factor \(c_k m^2\asymp m^2/\log k\). Extend it as a constant above 1 for the approximate matrices if needed. Take \(d=C\log N\) such that the remaining operator error times its Lipschitz constant and the matrix dimension is \(O(1)\). Comparing the singular empirical sums after the finite-rank part by rank interlacing costs at most its rank times the range (an integration of the counting-function shift). Weyl bounds the total remainder by \(O(1)\). Hence on any such admitted pair,
\[
 |\log G_N(1/N;U')-\log G_N(1/N;U)|\le C(r\log^2N+1).
\]
This handles true exact singular backgrounds, and avoids an exponentially large alternating-binomial bound from estimating positive mass determinants separately.

## Actual conditional comparison probability in a compatible common exterior

Fix the genuine compatible exterior of one block, and let M be the number of fine links varied inside its outer shell, \(M\asymp W^4\). Use the true flat interior admissible extension as reference. This determines a positive, nonzero \(G_N\) even if its full massless fermion determinant happens to vanish due to that exterior. Under the genuine block-conditional comparison law, the denominator is at most the reference \(G_N\) times \(\exp(CM\log^2N)\) after stripping the common untouched gauge factors: the preceding ratio is uniform over **all** admitted interior choices, link Haar total volume is one, and touched Wilson/collar ratios to their central normalization are ≤1. On the whole \(\varepsilon\)-tube about the actual rough compact fill, the opposite ratio lower follows from the same deterministic link estimate. Its touched gauge density costs at most \(\exp(-C\beta K)\), since the true curvature penalty is \(O(K)\), the collar is smooth and uniformly positive, and \(M\varepsilon^2\) is negligible; the tube Haar volume is at least \((c\varepsilon)^{3M}\). Therefore the actual positive conditional probability of \(cK\) true \(N^{-a}\) ultrasoft slots is at least
\[
 \exp[-C(M\log^2N+\beta K+M\log(1/\varepsilon))].
\]
For the chosen scales \(M\asymp K L^4\asymp K\beta\), so this lower bound is only \(\exp[-C K\beta^3]\). It is finite and physical, but **far too small** to imply that such events influence ambient pressure, and no lower ambient weight of the compatible exterior has been claimed. The low action cost \(O(K)\) alone cannot replace the entropy or the conditional hard determinant. No normalized \(Z_{G_N}/Z_0\) polynomial comparison, sign or score follows.
