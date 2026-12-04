# Extensive packed histories with macroscopic buffers at the original odd marks

Take the same native AP Wilson–Majorana setup, original reflected cubic marks, fixed-duration finite-support admissible clusters (arbitrary-strength palindromic or sufficiently small ordered clusters), \(m=\mu/N\), \(|\mu|\le1\), and free ratio \(r_0\ge c_0N^{-9}\) as in AP_NATIVE_PACKED_CLOCK_ODD_CLUSTERS. The distance between marked clocks is at least \(\alpha N\). Strengthen only the buffer from each cluster to **both** marked clocks to \(\alpha N\) (after bounded placement offsets), and weaken the cluster-to-cluster spacing assumption: it need only exceed a sufficiently large fixed \(g_*\), uniformly in \(N\). Then
\[
 \left|r/r_0-1\right|\le C_\alpha J/N^3=O_\alpha(N^{-2}).
\]
Here \(r\) uses the modified history's own AP vacuum. This permits \(J=\Theta(N)\) inside macroscopic bulk intervals when the two marked buffers leave such intervals. It is a deterministic theorem on the stated actual histories, not an interacting X3 or grading claim.

## 1. Weighted matching device and local cluster normalization

Divide each cluster by its original positive one-vertex thermal expectation, retaining its finite coordinate Clifford grade \(D\) and a uniform coefficient \(\ell^1\) bound. This is the scalar normalization from the growing-cluster lemma and cancels in the ratio. Each marked cubic has three cross stubs (its coincident color contractions vanish). For clusters \(i\ne j\), every individual free AP contraction in a Wick term is bounded by
\[
 W(i,j)=C(1+\operatorname{dist}_{\mathrm{cyc}}(i,j))^{-3},\quad W(i,i)=0,\qquad
 \sup_i\sum_j W(i,j)\le \rho=C'(1+g_*)^{-3}.
\]
Internal placement offsets are included in the constants. Clock packing proves the row bound by summing the convergent \(k^{-3}\) series. Each contraction incident to a marked source is bounded by \(L=C_\alpha N^{-3}\); summing from a fixed source to arbitrary cluster labels costs \(R=JL\). All bounds are on the actual AP covariance, including both images, not a modified propagator.

For fixed distinct cluster labels and a given set of unused cross stubs assigned to cluster–cluster contractions, their absolute weighted matching sum is at most \((D\rho)^k\) for \(2k\) stubs. Pair the first unused stub with any permitted second stub: the sum of the upper weights is at most \(D\rho\), irrespective of which stubs the preceding pairs used. Iterate. Stub subsets and intra-vertex Wick contractions cost only a fixed factor per vertex because grade is bounded. A tree/forest on that fixed-degree support can be overcounted by rooted plane shapes (at most exponentially many in the number of vertices), with endpoints chosen among the bounded stubs. The sum over injective cluster labels for a tree is bounded by dropping injectivity using leaf summation. The remaining matching bound was first applied on **distinct** labels; this is why dropping injectivity in the tree sum does not violate the \(D\rho\) estimate.

## 2. Vacuum deletion ratios without small \(J\rho\)

Write \(Z(S)\) for the ordered vacuum of the normalized clusters in a subset \(S\) of the actual history, still in the free AP thermal state. The exact cross-component regrouping gives
\[
 Z(S)=Z(S\setminus\{v\})+
 \sum_{T\subseteq S:\,v\in T,\;|T|\ge2} w(T)\,Z(S\setminus T).
\]
Here \(w(T)\) is the full signed connected Wick sum on the cluster vertices \(T\); the isolated normalized vertex contributes one. Components factor with their inherited time orders: they contain disjoint whole even-grade cluster monomials, so reordering by components inserts no sign. This is a Wick identity, not a statement of probabilistic independence. A connected graph with \(s=|T|\ge2\) active even vertices has at least \(s\) cross edges. Reserve a spanning tree rooted at \(v\); tree label summation costs \(\rho^{s-1}\). At least one leftover pair remains, controlled by the matching device above. The shape/stub/monomial cost is \(C_1^s\), proving the rooted bound \(\sum_{T\ni v,\ |T|=s}|w(T)|\le(C_2\rho)^s\) for \(D\rho\le1\).

Induct on \(|S|\) that all these vacuum values are positive and
\[
 \tfrac12\le Z(S)/Z(S\setminus\{v\})\le\tfrac32 .
\]
The normalized empty and single-vertex cases are one. For proper subsets, repeated deletion bounds \(Z(S\setminus T)/Z(S\setminus\{v\})\le2^{|T|-1}\). The sum of absolute corrections to the normalized recurrence is bounded by \(\sum_{s\ge2}2^{s-1}(C_2\rho)^s<1/2\) for a fixed small \(\rho\). In particular \(Z(S\setminus T)/Z(S)\le 2^{|T|}\). Neither absolute vacuum proximity to one nor small \(J\rho\) is required.

## 3. Full odd ratio in the same AP history

The two odd marked vertices always belong to the same Wick component, since each component has even total grade and all other vertices are even. Write \(b(T)\) for the signed Wick sum when precisely the clusters \(T\) participate in this source component. Detached vacuum components on its complement sum exactly to \(Z(S\setminus T)\), since their even vertices reorder without sign. Hence the ratio is
\[
 r=r_0+\sum_{\emptyset\ne T\subseteq S}b(T)\frac{Z(S\setminus T)}{Z(S)} .
\]
For a source graph with \(s=|T|\), let \(d\) be the number of direct mark-to-mark edges and let \(q\) be the number of connected components on the cluster vertices after deleting both marks. Every such cluster component has at least one edge to the marks by connectivity. Its number of edges to the marks is even by degree parity of its cluster vertices. Therefore \(1\le q\le 3-d\), since the number of mark-to-cluster edges is \(6-2d\).

In each cluster component, reserve an ordinary spanning tree and one incident edge from it to a mark, producing a two-source rooted forest. For fixed \(s,d,q\), there are at most \(C_3^s\) rooted plane/stub/monomial shapes for that forest and choices of source edges: the at most six source stubs can select remaining incident cluster stubs in at most \((Ds+6)^6\) ways, absorbed in \(C_3^s\). The root edge for each component sums over its cluster label with cost \(R\); the other forest links cost \(\rho\) each under leaf summation, for \(R^q\rho^{s-q}\). The remaining edges incident to marks number \(d+(6-2d)-q=6-d-q\ge3\), hence cost \(L^{6-d-q}\le C_\alpha N^{-9}\). Any remaining inter-cluster contractions sum by the matching device above. The absolute sum of these graphs over \(s\)-subsets is at most \(C_4^s N^{-9}R^q\rho^{s-q}\). The vacuum-ratio factor \(2^s\) is absorbed into the same exponential constant. For sufficiently large fixed clock spacing this is summable over \(s\ge q\) and \(1\le q\le3\), giving \(|r-r_0|\le C_\alpha N^{-9}R\), as claimed.

This gains extensive cluster count by relocating the difficulty to **macroscopic windows at both original marks**, not by changing either source or the gauge history. A dense interacting exterior inside the marked windows, extended cluster supports, and volume-averaged Pfaffian/OS remain open.


## 4. Submacroscopic marked buffers also suffice

Let the distance from every cluster to each marked clock be at least \(h\), still with fixed sufficiently large spacing \(g_*\) among clusters, and retain the marks' separation \(\alpha N\). Put \(H=1+h\) and \(R_h=C H^{-3}(1+h/g_*)\): the latter bounds the marked row sum by clock packing and the integral tail of \(x^{-3}\). The direct mark–mark edges still cost \(C_\alpha N^{-3}\) each; the remaining \(6-2d-q\) mark–cluster edges cost \(CH^{-3}\) each. The calculation above, after dividing by \(r_0\), now gives a bound by a fixed constant times
\[
 \sum_{d=0}^2\sum_{q=1}^{3-d} A^q B^{3-d-q},
 \qquad A=(N/H)^3 R_h,\quad B=N^3/H^6 .
\]
Indeed a fixed \((s,d,q)\) has relative factor \(N^{9-3d}H^{-3(6-2d-q)}R_h^q=A^qB^{3-d-q}\), times the summable \(C^s\rho^{s-q}\). Thus with fixed \(g_*\), even \(h/N^{3/5}\longrightarrow\infty\) is sufficient for relative stability at extensive \(J\); e.g. \(h=N^{2/3}\) gives \(O(N^{-1/3})\) relative error. If \(h\asymp N\), the sharper \(R_h\le C J/N^3\) recovers the first theorem. The \(3/5\) sufficient exponent is driven by the two-mark-edge channel with one connected cluster component and is not asserted optimal.

The committed stress replay uses five cluster vertices and passes 30,417,404 exact integer comparisons, covering signed vacuum deletion, the full signed Wick ratio identity, component parity, and the buffer exponents. Its finite fixtures do not substitute for the analytic packing estimates.
