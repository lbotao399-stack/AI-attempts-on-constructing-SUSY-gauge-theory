# Native absolute Ward mass of a gauge-orbit narrow exterior chart

Fix the original AP Wilson–Majorana theory with all link variables present, any bare mass (in particular \(m=-1/2\)), and the Wilson fundamental plaquette weight at \(\beta\). This statement concerns the *actual normalized absolute* vacuum or current-tape measure, including all native exterior links. In one history let \(F(U)\) be the oriented original Pfaffian, or any fixed scalar linear combination of complete undivided ordered two-clover marks (including the six native signed Ward components). In two independent histories the same conclusions hold for the absolute value of their **ordered bilinear** Ward kernel \(F(U,U')\), e.g. the native \(P\) or \(\widehat\delta\) kernel. Use the positive reference
\[
 \nu_F(dU)=\frac{e^{-\beta S(U)}|F(U)|\,dU}
                  {\int e^{-\beta S}|F|\,dU}
\]
if the denominator is nonzero, and include \(e^{-\beta S(U')}\,dU'\) in the two-history convention. When that denominator vanishes, the tape is already zero almost everywhere. This is a total-variation scale of the original *unnormalized signed mark*, not normalized by an unknown signed \(Z\) or \(P\). No positivity of the raw Pfaffian is asserted.

## Sharp degree reduction on one actual link, including Pfaffian zeros

For a fundamental quaternion \(q\) at a single link, anchor its skew Majorana precision at any other \(q_*\). The color rotation difference has rank at most two: \(\operatorname{Ad}(q_*^{-1}q)-I_3\) fixes its rotation axis (with rank zero when central). Each of the two directed Wilson half-spin hopping blocks therefore has rank at most \(2\cdot2=4\), and the full skew difference, including the original AP seam and fixed charge conjugation, has rank at most eight. Its entries are polynomials of degree at most two. The Pfaffian's exterior expansion uses at most four copies of this difference pointwise on \(S^3\). Discarding all the identically vanishing higher wedge terms gives a polynomial representative of degree at most eight, in its original orientation even at zero. A two-source border adds the two clover coefficients, each linear in a link that appears at most once per native leaf. The degree of the complete separated cofactor mark is consequently at most ten in each link separately. All ordered spin, mixed electric/magnetic, spatial and temporal sums are finite linear sums, so no degree grows. An independent-history polarized bilinear retains degree at most ten in every link *of each history*, since each summand is linear in one raw full mark per copy. This count does not apply to additional differentiated contacts without a new check.

## Uniform conditional density despite an arbitrary sign-changing exterior tape

Let \(d\) be the respective degree bound and freeze all other links in either copy. The original pure Wilson conditional factor on the selected link is \(e^{h\cdot q}\), \(|h|\le6\beta\), with no further assumption on the exterior. A conditional probability under \(\nu_F\) is exactly proportional to \(e^{h\cdot q}|p(q)|\,d\sigma(q)\), for a real polynomial \(p\) of degree at most \(d\) on \(S^3\); a zero-total conditional fiber has zero marginal measure. We claim its density against normalized Haar is uniformly at most
\[
 14K_d (12\beta+d+3)^{3/2},
 \qquad
 K_d=\sum_{i+2j+2k\le2d}
 (2i+1)(4j+1)(4k+1)
 \frac{\binom{2j}{j}\binom{2k}{k}}{4^{j+k}}.
 \tag{1}
\]
In particular this bound neither uses a point Pfaffian division nor pays an extensive likelihood ratio.

To prove this at any evaluation point \(x\in S^3\), rotate the stereographic coordinates so \(q(0)=x\) and the first tangent direction points uphill for the tangent component of \(h\). Write
\[
 q(u)=\frac{(1-|u|^2,\,2u)}{1+|u|^2},\qquad
 r=(12\beta+d+3)^{-1/2}.
\]
Here the displayed coordinates are in that rotated orthogonal frame. The box \(B=[0,r/2]\times[-r/2,r/2]^2\) lies within \(|u|\le r\), and \(h\cdot q(u)-h\cdot x\ge-2|h|r^2\) there, because the tangent contribution is nonnegative. The polynomial \(Q(u)=(1+|u|^2)^d p(q(u))\) has degree at most \(2d\), and normalized Haar is \(4[\pi^2(1+|u|^2)^3]^{-1}du\). Thus the *original* integral is bounded below by \(4e^{h\cdot x}/(\pi^2 e)\) times \(\int_B|Q|\), using \(2|h|+d+3\le r^{-2}\).

For completeness the product Legendre reproducing kernel on \(B\) for total degree \(\le2d\) bounds \(|Q(0)|\le(2K_d/r^3)\int_B|Q|\). Indeed the box volume is \(r^3/2\), its first evaluation coordinate is an endpoint and the other two are midpoints. In each product term the orthogonality weight is \(2n+1\); the basis absolute value is at most one throughout the interval, and the absolute midpoint evaluation is zero at odd order and \(\binom{2j}{j}/4^j\) at even order. Summing gives exactly \(K_d\). The standard Legendre bound \(|P_n(x)|\le1\) on \([-1,1]\) follows directly by averaging \((x+i\sqrt{1-x^2}\cos\phi)^n\) over \(\phi\in[0,\pi]\) (its generating function is the Legendre generating function). The lower integral estimate together with \(\pi^2 e/2<14\) proves (1). Notice that centering the box at the maximum of the full density is not needed: the uphill half is what makes the answer scale as \(\beta^{3/2}\), not \(\beta^3\), with no assumptions about the polynomial's zeros.

## Exponentially small coverage on \(N=36\), and on cofinal cutoffs

The geodesic projective angle of a plaquette \(U_p\) is \(a_p=\arccos(|\mathrm{ReTr}\,U_p|/2)\). Condition on its other three links. The law of the oriented fourth link is pushed by left/right isometries (possibly inversion) to \(U_p\). The Haar volume of the two polar caps \(a_p\le\theta\le\pi/2\) is
\[
 \frac4\pi\int_0^\theta\sin^2 s\,ds\le\frac4{3\pi}\theta^3<\theta^3 .
\]
The same bound holds for any geodesic projective cap of that radius with a fixed target matrix *in fixed gauge* (no target depending on the selected link). Therefore the conditional probability of \(a_p\le\theta\), uniformly in every other link, is at most
\[
 p_\theta=\min\{1,\ 14 K_d(12\beta+d+3)^{3/2}\theta^3\}.
 \tag{2}
\]
For even \(N\), choose direction-\((1,2)\) plaquettes of even base coordinates in those two directions, allowing every value of the other coordinates. These \(N^4/4\) plaquettes have pairwise disjoint edges, including across the seams. Remove plaquettes meeting the arbitrary \(L\) free links of a proposed restricted fiber (loss at most \(6L\) is sufficient; disjointness actually allows \(L\)). The remaining \(K\ge N^4/4-6L\) plaquette events have a distinct selected edge each. Use (2) iteratively: each other event is measurable with respect to the complement of the chosen edge. Thus for the simultaneous small-curvature event the native bound is \(p_\theta^K\); this is not independence of Wilson plaquettes, factorization of the Pfaffian or a mixing assumption. Moreover a binomial union bound gives \(\binom{K}{s}p_\theta^s\) for at least \(s\) of these events.

This estimates coverage of a **gauge orbit**, not just link coordinates in one arbitrary gauge. If there exists a common site gauge in which every exterior link is within projective angle \(\theta/4\) of identity, the bi-invariant triangle inequality on \(SU(2)/\{\pm I\}\) implies \(a_p\le\theta\) on every untouched plaquette. These angles are gauge invariant. No union over gauges or loss for the number of site transformations is needed. Every small thickening of the flat complement of the 26-link fiber in this sense is included, however large its permitted active/link-strip orientations. More generally a joint chart whose exterior link cap imposes just \(s\) of the disjoint curvature tests has that same bound with \(K\) replaced by \(s\).

At \(N=36,\ \beta=4\log36,\ L=26,\ \theta=10^{-4}\), the exact coefficient sums give \(K_8=16233\), \(K_{10}=43835\), \(p_\theta<1/1000\) for the original absolute vacuum and \(p_\theta<1/500\) for the original raw absolute marks. Here \(K\ge419748\). Hence this exterior chart covers **less than \(10^{-839496}\)** of the native absolute Ward-kernel mass (already with a chart in one history), and less than \(10^{-1259244}\) of the absolute vacuum. In particular the size of the allowed remote strips does not make an \(\ell^\infty\)-thickening of the near-flat exterior a bulk absolute-sign estimate. On cofinal even \(N\) the same bound is exponential in the unvaried plaquette count whenever \(\theta\sqrt{12\beta+d+3}\) is sufficiently small. The companion passes 3,237 exact checks of the degree/rotation and polynomial reproduction identities, conditional cap constant arithmetic, and the actual \(N=36\) edge-disjoint list. This is an obstruction on the correct original absolute mark scale, not a bound on cancellations away from the chart, the physical integrated heavy sign, or a score update.

## Native curvature floor on the same total-variation scale

This argument also gives *typical accumulated curvature*, not only the rarity of a tiny chart. For either \(d=8\) or \(10\), choose \(\theta_N=1/[128\sqrt{12\beta+d+3}]\). Then \(14K_d/128^3 < 3/10\), so (2) bounds each conditional small-cap event by \(3/10\). For a disjoint test list of \(K\) plaquettes let \(X\) count their small-cap events. Expanding the product \(2^X=\prod_p(1+\mathbf1_{\{a_p\le\theta_N\}})\) and applying the same conditional tower to every subset proves \(\mathbf E_{\nu_F}2^X\le(13/10)^K\). Hence
\[
 \nu_F(X\ge K/2)\le[(13/10)/\sqrt2]^K<(23/25)^K .
\]
On the complement, \(\sum_p a_p^2\ge K/[2\cdot128^2(12\beta+d+3)]\) on the chosen plaquette list. This uses real normalized \(|F|\), with neither an independence hypothesis nor a claim that the signed contrasts have a corresponding lower bound. In particular a coercive bulk error estimate must accommodate at least this much aggregate projective curvature; uniform small-mask Taylor estimates which require every plaquette to have an angle \(o(\beta^{-1/2})\) cannot cover typical fields on the absolute reference scale.
