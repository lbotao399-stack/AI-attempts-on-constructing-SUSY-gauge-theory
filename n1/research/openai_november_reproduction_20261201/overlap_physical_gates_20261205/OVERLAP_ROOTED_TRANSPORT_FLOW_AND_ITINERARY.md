# Rooted overlap flow: exact incidence of slow transports and fast donor routes

Keep the actual ratio-three gauge/fermion map in n1/research/overlap_adjoint_20261205/uv20_exact_blocking.md, with straight lifts of coarse coordinate edges and the same AP history. A depth-\(j\) rooted fine cell has width \(b=3^j\), volume \(b^4\), and row \(Q_b(x)=b^{-2}R(\gamma_x)\), where \(\gamma_x\) is the actual composed coordinate-tree path and \(R\) is the adjoint transport. All matrices act on the complete spin and color row. \(\Xi_b=b^{-1/2}Q_b\) is the original physical source dilation.

## Exact native row incidence

The composed paths form one fine rooted tree in every cell. Induct: retain each disjoint child-cell tree; a coarse-tree edge lifts to the coordinate ray inside its source child and one final cross-child fine edge into the next child root. The ray is already in the child tree and only that cross-child edge is new. Contracting the child trees gives the coarse tree, so there are no extra loops. Every path from the lower-coordinate root to its vertex is monotone in original fine coordinates; its length is the fine \(\ell^1\) distance and it traverses each marked edge at most once. In particular \(\sum_x |\gamma_x|=2(b-1)b^4\) exactly.

For a set \(E\) of distinct fine marking edges, the rooted row derivative vanishes unless all edges of \(E\) are on one rooted branch. If so, let \(n_E\) be the number of descendants of its deepest edge and \(S_E\) that set of fine sites. It has no fine columns outside \(S_E\). The derivative operator norm is
\[
 \|Q_{b,E}\|\le b^{-2}\sqrt{n_E}\prod_{e\in E}\|X_e\|,
\]
for the true independent link Lie directions \(X_e\). For one edge and a norm-one direction this is equality: every contributing block is the same marked prefix, followed by a unitary path remainder, so the block-row Gram is \(n_E\) times the same prefix Gram. For a chain of multiple links the analogous exact formula uses the norm of their complete ordered marked prefix, which can be smaller than the product. Set \(S_\varnothing\) equal to the full cell and \(n_\varnothing=b^4\). In particular, for one selected norm-one direction per edge,
\[
 \sum_{|E|=r}\|Q_{b,E}\|^2
 \le b^{-4}\sum_x\binom{|\gamma_x|}{r}
 \le\binom{4(b-1)}{r},\qquad
 \sum_e\|\partial_e\Xi_b\|^2=2(1-b^{-1}).
\]
For the sum over a full three-direction norm-one basis multiply the last equality by three. This is a rooted operator-square budget for distributed derivatives, not a claim of cancellation of coherent simultaneous changes.

For \(b_i\le b_j\), \(Q_j=Q_{j\leftarrow i}Q_i\) and \(Q_iQ_j^T=Q_{j\leftarrow i}^T\) exactly; use the original contact from axial_block_contacts.md, not a fictitious independent copy of the two row matrices. The relative tree is a transpose row. In fine-link metric its mean monotone length is \(2(b_j-b_i)\); in coarse-\(i\) link metric it is \(2(b_j/b_i-1)\). The full axial-contact scalar coefficient \(\theta_{ij}=\tfrac12(1+b_i^{-1})\sqrt{b_i/b_j}\) therefore gives first derivative sum-of-squares at most \(2b_i\) in original fine-link metric, and at most 2 in coarse-\(i\) link metric. The metrics are not interchangeable. Same-depth contacts are exactly onsite constants after \(QQ^T=I\); unequal depths can carry the actual \(b_j^{-5/2}\) distant fine–coarse \(N_{12}\) entry. The rooted incidence controls this slow term without replacing it by microscopic exponential locality.

## Same-history native Wilson flow bound for the rooted transports

Let \(U_t\) be deterministic translation-equivariant gradient descent of the ordinary total Wilson deficit \(E_W\), started from the original normalized overlap **massless** gauge vacuum, which is nonnegative. This is observable transport, not new sampling or reweighting by the Pfaffian of \(U_t\). The massless overlap action-shell estimate in massless_source_action_range.md, equation (1) at degree zero, gives initially \(\mathbb E E_W\le CV/\beta\) because the action is bounded by \(12V\) and the normalized out-of-shell mass is exponentially small. Along the flow total \(E_W\) decreases. Spatial and temporal translations preserve the initial distribution (move the AP seam by the site rephasing), and the flow is equivariant. For each orientation, this bounds \(\mathbb E D_p(U_t)\le C/\beta\). The Wilson tangent speed \(X_e(t)\) is a sum of projected plaquette forces; \(\|X_e(t)\|^2\le C\sum_{p\ni e}D_p(U_t)\), since each projected imaginary part is bounded by a constant times the plaquette chord. Thus \(\sup_e\mathbb E\|X_e(t)\|^2\le C/\beta\) in the same original sample.

Pathwise Cauchy–Schwarz along the **actual** ordered path gives
\[
 \|\dot\Xi_b\|^2
 \le b^{-5}\sum_x\left(\sum_{e\in\gamma_x}\|X_e\|\right)^2
 \le4b^{-4}\sum_e n_{\{e\}}\|X_e\|^2 .
\]
Therefore \(\mathbb E\|\Xi_b(U_t)-\Xi_b(U_0)\|^2\le Ct^2 b/\beta\). Similarly a rooted unequal-depth contact row has mean-square flow variation at most \(Ct^2\theta_{ij}^2(b_j-b_i)^2/\beta\) by the same incidence and its unscaled normalization. These are true full nonlinear transport bounds, but they do not control order-one flow time of the slow source part at \(b=N/32\).

## Donor path terms and mixed rooted contacts

The donor part of the differentiated quadratic has a stronger estimate. For fixed root cells \(B,C\) of width \(b,c\) and the original \(D_m\), the exact one-link sign-resolvent derivative has kernel bound \(C|1-m| e^{-\kappa[d(x,e)+d(y,e)]}\|X_e\|\) on a certified \(H\) gap. On both row supports the amplitudes are at most \(b^{-2},c^{-2}\); summing \(x,y\) against the lattice exponentials bounds its rooted row contraction by \(C|1-m|b^{-2}c^{-2}e^{-\kappa'[d(B,e)+d(C,e)]}\|X_e\|\). Sum over \(e\) using \(\sum_e e^{-a d(B,e)}\le C_a b^4\) and the analogous smaller-cell bound, reserving half the exponent for \(d(B,C)\). Minkowski then gives
\[
 \|Q_b\,\dot D_m\,Q_c^T\|_{L^2}
 \le C |1-m|\,\beta^{-1/2}
       (\min(b,c)/\max(b,c))^2 e^{-a d(B,C)} .
\]
The physical sources add the two stated dilations. This applies to the fast donor derivative, not the massless inverse. A common short deterministic time window exists: all compact Wilson link speeds are bounded by \(M\), so \(\|H(U_t)-H(U_0)\|\le8Mt\); for \(t\le g/(16M)\) the spectral donor gap stays at least \(g/2\). This does not assert the hard admissibility collars themselves are flow invariant. The pushforward comparison still evaluates unmodified original expectations on \(U_0\).

Finally, for a mixed label set \(A\), use the exact product rule for \(Q_bD_mQ_c^T\). A term with partition \(A=A_L\sqcup A_D\sqcup A_R\) has left and right rooted incidence factors \(b^{-2}\sqrt{n_{A_L}}\) and \(c^{-2}\sqrt{n_{A_R}}\), and donor block
\(P_{S_{A_L}}\partial_{A_D}D_mP_{S_{A_R}}\). When \(A_D\ne\varnothing\), price this with the actual shortest marked donor walk between the descendant supports from the boxed Cauchy note. When \(A_D=\varnothing\), use ordinary unmarked donor locality with the onsite identity if the two supports intersect. The raw transported Gaussian contact is differentiated separately with its exact same- or cross-depth expression. Thus incomparable branches cannot both strike a single rooted \(Q\), but derivatives can still hit opposite source rows or the true nonadditive donor. No artificial all-fast mixed bound or normalized physical Ward error follows.