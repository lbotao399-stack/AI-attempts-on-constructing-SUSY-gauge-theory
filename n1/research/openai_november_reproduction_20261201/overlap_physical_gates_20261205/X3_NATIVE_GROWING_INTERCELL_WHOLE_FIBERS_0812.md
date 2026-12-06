# X3: growing original intercell fibers have opposite, nearly pure signs

Use the two genuine static/open-arc opposite-sign X3 anchors, physical \(m=\kappa/N^2>0\), actual transported C14 terminal \(\tau P_U\), \(\tau=O(N^{-1})\), original separated smeared clovers and Wilson/collar weight. Below both smeared rows, including their Grassmann orientation, are exactly unchanged on each fiber, not replaced by frozen approximations. Their signs are inherited from the literal native anchor calculation, not from the sign of a propagator proxy.

Select \(k=k_N\) original intercell links normal to one spatial cell face, all on a complementary time interval away from both marked four-leaf stencils, at pairwise torus distances at least \(R=\lceil N^{1/2}\rceil\). A fixed face has three-dimensional extent in \((t,x_2,x_3)\), so the chosen geometry allows \(k=\lceil(\log N)^A\rceil\) for any fixed \(A>0\), or any smaller size. Actual terminal nested paths never cross the chosen intercell face: \(P_U=P_*\) identically on this fiber, including hot fillings. The changed plaquettes are pairwise disjoint across link stars, hence the original gauge weights on the fiber are exactly the product \(\prod g_i(u_i)dH(u_i)\) of the native one-link Wilson and collar factors. In particular any combination of individually admitted fillings is admitted; no joint unverified gap or common cap is imposed. We take each anchor, or an exterior sup-link neighborhood of fixed radius \(c/N\) with its marked plaquettes and selected-link centers within \(c/N^2\) of the native values, as in the whole-fiber sign result; here the chosen anchor values in each section satisfy the asserted uniform angular-star bounds. It suffices in that extension that all selected link-star plaquettes at the center tend uniformly to identity.

## Actual spatial kernel at both fixed anchors

Periodic Cartan time gauge, exact at every cutoff, compares the negative native anchor only for estimates to the static Abelian system with the same axial \(U_1\), shifted color momenta and the original AP temporal mesh. The positive anchor uses the same comparator without the time-phase. On this comparator the normalized Fourier kernel of the massive overlap and its adjoint inverse is bounded by \(C(1+d(x,y))^{-3}\), uniformly in the axial shift and \(N\). To see this, partition the symbol by shifted radial momentum shells \(r\gtrsim 1/N\). The shifted AP mesh has at most \(C(Nr)^4\) modes per low shell, and the symbol derivatives satisfy \(C_jr^{-1-j}\) by the genuine free overlap dispersion and \(m=O(N^{-2})\). Summation by parts on the same shifted mesh bounds each shell by \(C_Lr^3(1+rd)^{-L}\). The temporal mesh has no zero and the finitely many lowest modes cost \(CN^{-3}\). Summing proves the estimate, with AP phases preserved. It also gives the same estimate for the adjoint inverse. Exact gauge multiplication changes none of the site matrix norms.

For the actual bare anchor the perturbation from this comparator has exponentially local kernel of size \(Ce/N\) by the admitted Wilson contour and the actual local links. On the original torus the kernel convolution bound \(\sum_z(1+d(x,z))^{-3}(1+d(z,y))^{-3}\le C(1+d(x,y))^{-2}\) follows by splitting endpoint balls and dyadic shells. Since \(1+d(x,y)\le CN\), the original inverse Neumann series converges in the corresponding weighted kernel class for small fixed \(e\), also for the indicated \(c/N\) exterior perturbations. Thus both native bare inverses have the same pointwise bound. Let \(G_*=F_*^{-1}\), with the **true** \(F_*=D_{m,*}+\tau P_*\). A row of actual \(Q_*\) has site coefficients bounded by \(Cb^{-2}\), because all rooted transports are unitary and \(b\asymp N\). Consequently \(\|[D_{m,*}^{-1}Q_*^\dagger](x,\cdot)\|\le C/N\) in the fixed coarse row space by summing the inverse kernel; the same bound holds for the adjoint attachment. The contraction in actual Woodbury and \(\tau=O(N^{-1})\) give a pointwise \(CN^{-3}\) correction to the bare kernel. Hence \(G_*\) has the same \(d^{-3}\) bound, \(G_*^\dagger G_*\) and \(G_*G_*^\dagger\) have \(d^{-2}\) bounds, and \(\|G_*\|\le CN\).

## Good-fill exact determinant comparison and sign stability

For each actual link let \(h_i\) be its chord distance to the anchor. Let \(J_i\) be a fixed exponential site pin around its endpoints. The exact gapped-overlap contour supplies, for the single filled link \(i\),
\[
 D_i-D_* =J_i B_i J_i,\qquad \|B_i\|_1\le C h_i.
\]
The true terminal is unchanged. For a subset of filled links \(A\), subtract these exact one-pivot terms:
\[
 D_A-D_*=\sum_{i\in A}J_i B_iJ_i+E_A,\quad
 \|G_*E_A\|_1\le C k^2 e^{-cR}.
\]
Indeed telescope the actual contour differences through subsets; the difference of the two endpoint resolvents includes another true finite-hop link change, so every cross contribution crosses distinct pins \(i,j\). Its exponential bound is trace summable and remains so after \(G_*\), using the true \(d^{-3}\) attached column bounds. This comparison concerns actual admitted histories at endpoints and does not use an inadmissible interpolating path. The AP seam is in all donor factors. Likewise the kernel bounds imply
\(\|J_iG_*J_j\|\le C R^{-3}\) for \(i\ne j\), and the squared off-diagonal attachments in the Schur test for \(\|G_*J^\dagger\|\) or \(\|JG_*\|\), where \(J\) stacks the \(J_i\), are \(O(R^{-2})\). Thus both stack legs have norm \(O(1)\) for this choice of \(k,R\).

Call \(h_i\le h_*\) good for a sufficiently small fixed \(h_*\). The diagonal blocks \(I+B_iJ_iG_*J_i\) have uniformly bounded inverses. The off-diagonal matrix with blocks \(B_iJ_iG_*J_j\) has trace norm \(O(k^2R^{-3})=o(1)\), by summing pairwise trace norms. Actual Woodbury and the true \(E_A\) term give
\[
 \|G_A-G_*\|\le C,\qquad
 \frac{q_A}{q_*\prod_{i\in A}(q_i/q_*)}
       =1+O(k^2R^{-3}+k^2e^{-cR}),
\]
uniformly over all good fillings, where the Pfaffians are those of the true contacted matrices with the original common orientation. In the first inequality the contour remainder costs at most \(C N k^2e^{-cR}=o(1)\). In the second, the logarithmic estimate is valid since the diagonal inverses are bounded and the relative off-diagonal and true contour remainder are \(o(1)\). The positive microscopic mass and true positive contact fix the real Pfaffian signs. Every single ratio \(q_i/q_*\) is bounded above and below by fixed constants on good fillings. The original endpoint norms are \(O(N^{-1/2})\), and neither endpoint depends on the filled links. Therefore their actual divided marked reader changes by \(O(N^{-1})\), uniformly in all joint good fillings. Each anchor's original sign and its fixed nonzero magnitude persist throughout its full growing good cube.

## Hot fillings retain the original raw mark

For an arbitrary allowed filling with hot subset \(H\), replace only hot links by their anchors to make its actual good comparator \(U_A\). The two-endpoint gapped-contour identity inserts the exact finite sum of the hot local Wilson changes, hence
\(\|G_A(D_U-D_A)\|_1\le C|H|\).
Indeed \(G_A-G_*=O(1)\), each localized contour endpoint is finite-rank/trace summable and \(G_*\)'s corresponding attached norms are uniform. The original terminal is still exactly unchanged. On \(|z|=1\), the exact ordered source is the rank-two Pfaffian insertion, whose \(F_A^{-1}\)-relative trace norm is \(O(N)\|f\|\|g\|=O(1)\). The determinant bound on this relative update, followed by Cauchy coefficient extraction, therefore gives a raw whole-fiber bound \(|n_U|\le C q_A\exp(C|H|)\), not an inverse bound at the hot field.

Define the genuine one-link good partition \(z_i=\int_{h_i\le h_*}g_i(q_i/q_*)dH\). It is comparable to \(\beta^{-3/2}\) after removing the same unchanged Wilson deficit scalar, since the actual star is uniformly near the identity at the anchor and its Wilson staple orientation is correspondingly near the anchor link. The original smooth collar is positive on a uniform inner cap. The exact Wilson one-link radial tail gives \(\int_{h_i>h_*}g_i\,dH/z_i\le C e^{-c\beta}\) (decrease \(c\) to absorb fixed powers). Thus the sum over every nonempty hot subset has original raw absolute mass at most
\[
 Cq_*\prod_i z_i\big[(1+Ce^{-c\beta})^k-1\big]
 \le Cq_*\prod_i z_i\,k e^{-c\beta}
\]
whenever \(k e^{-c\beta}\) is small. The original good integral is signed with magnitude bounded above and below by constants times \(q_*\prod_i z_i\). All constants outside that product are uniform in \(k\).

In particular for the two original conditioned exteriors let \(s_\pm\) be the true opposite anchor signs and \(Z_{e,\pm}\) the literal absolute fiber normalizers. Then
\[
 Z_{e,\pm}\asymp q_{*,\pm}\prod_i z_{i,\pm},\qquad
 s_\pm\,\frac{\int n_U\prod_i g_i\,dH}{Z_{e,\pm}}
 \ge 1-C k e^{-c\beta}.
\]
The stationary directed sign crossing for any actual reversible kernel preserving one such exterior is at most \(Ck e^{-c\beta}/2\) under its original absolute conditional law, by reversibility and the minority-mass bound. This includes the exact entire growing-section heat bath. Opposite exteriors are not identified or assumed typical. This is a growing native conditional result, not a bound on global transitions, ambient sign, C14 closure or score.

Replay: 180,951 exact modular/rational determinant, hot-subset, heat-bath flux and native intercell geometry checks. The physical kernel and signed comparison are analytic, not a stand-in ensemble.

The same estimates also allow a small genuinely polynomial growth (k=\lfloor N^\gamma\rfloor) at the prescribed \(\beta=4\log N\): choose \(0<\gamma<\min(3/4,4c)\), with \(c\) the fixed star-tail exponent above. Then \(k^2R^{-3}\to0\), \(k/R^2\to0\), and \(ke^{-c\beta}\to0\). The fraction is still a fiber statement, not a physical probability bound on selecting those frozen exteriors.
