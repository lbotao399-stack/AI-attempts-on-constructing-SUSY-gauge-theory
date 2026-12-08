# Actual unrenormalized Wilson graph holonomies: Haar limit and bounded-source rotation recovery

D06 Issue #300 / PR #303; input 1307d87f3a6e597293e54b5b196a146b98314a51. Human operator Renko6626; native ChatGPT Astra parent, with independent proof_audit and fresh_scope_audit (source and mathematical scope) and astra_exact (finite algebra). Original Wilson–Majorana only. No Codex. This is an actual bounded gauge-cylinder subfamily result, including the bare-zero trajectory, NOT the physical mass-density covariance or an interacting hierarchy.

## 1. Native measure and hypotheses

Use the original physical time-AP signed Wilson–Majorana law (the proof also works for the other real seams), $p(U)=\operatorname{Pf}(CD_{m,s}(U))$ with its original real orientation, normalized by $Z=\int e^{-\beta E}p\,dU>0$. Pin PR #53, 548321c0d44bf166c895ad11d69bf25978425a54, `n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md` (blob f2f17d338387bba7ef075c905fcffe116fae9151), equations (1)–(5). In particular, for fixed K>0 and strict margin $b<b_{\rm pole}$, $-b/\beta\le m\le0,\ \beta=4\log N/K$, admitted tilings $\sqrt\beta\le L_0\le2\sqrt\beta,\ N/L_0$ even, there is a native event G on which p>0 and $\sigma_{\min}(D)\ge c/\beta$. The **original absolute** integral of its complement divided by Z is at most $\epsilon_N=C e^{-c\beta^2}$; total absolute mass divided by Z is at most $1+\epsilon_N$. No assertion on unlifted inverses at singular backgrounds. The gap is that of the original D on G, not merely the lifted D. All constants below uniform in the same mass window. Use the operator's complete bounded nearest-neighbor adjoint hopping and finite spin-color dimension 12/site, with the actual seam signs.

Let S be a deterministic set of J distinct positive-orientation lattice links whose endpoint sets are separated in periodic fine lattice distance by at least $r=\lceil\beta^3\rceil$ (increase by a fixed constant if needed). Thus no plaquette contains two of these links. Each selected link e has a two-endpoint projection P_e of rank 24 and D variation supported on P_e on both sides. J≤4N^4. Fix any nontrivial finite-dimensional unitary irreducible representation \(\pi\) of SU(2). Suppose a path reads each selected link once, forward or reverse, without any other occurrence of these links, and its other edges are fixed while integrating these links. Let $J_{\mathrm{ext}}(U)$ be any bounded measurable scalar spectator not reading S; it need not be gauge invariant. Then for any fixed matrix coefficient of the path holonomy in \(\pi\), or normalized trace,
\[
|\langle J_{\mathrm{ext}}\,\pi(\operatorname{Hol}(U))_{ij}\rangle|
 \le C\|J_{\mathrm{ext}}\|_{\infty}
 [\exp(-c_{\pi}J/\beta^2)+\exp(-c'\beta^2)].                 \tag{1}
\]
The same estimate holds for the normalized character. This is a many-link estimate on the **actual original fine-history law**, not an outgoing fresh-noise multiplier.

## 2. Symmetric auxiliary Haar balls, not conditioning on the native good set

Equip SU(2) with its unit-quaternion bi-invariant geodesic metric. Take \(\delta=c_0/\beta\) with c_0 fixed sufficiently small. Given all actual U, attach auxiliary centers B_e for e in S with independent kernels
\[
 K_\delta(U_e,dB_e)=
 \frac{\mathbf1_{d(U_e,B_e)<\delta}}{v_\delta}\,dB_e ,
 \qquad v_\delta=\operatorname{Haar}(B_\delta(1)).
\]
They integrate to one and are symmetric. The resulting **signed** joint integral has exactly the original U marginal, with denominator Z; it is not a substituted measure. A context consists of B and all unselected U. The center configuration U^B uses B_e at selected links. Conditional completion of this context reads product balls $B_\delta(B_e)$.

Choose c_0 so that a simultaneous perturbation of all selected links by distance ≤δ changes D in operator norm by ≤c/(4β). In fact the perturbation is block diagonal on disjoint P_e; the norm is the maximum of the individual O(δ) hopping perturbations, not a sum over J. Reverse hops included. The ball is geodesically connected; short paths to centers are all subject to the same operator bound. Thus any native good U yields a safe center configuration satisfying p(U^B)>0 and $\sigma_{\min}(D(U^B))\ge3c/(4\beta)$; the sign follows from continuity of the real oriented Pfaffian on the invertible path. Define safe contexts solely by these two properties. On a safe context every completion has p>0 and gap ≥c/(2β), by the same perturbation bound from U^B, regardless of whether its native mark is good. In particular no conditioning on the native event and no differentiation of its indicator. Unsafe-context joint absolute mass divided by Z is bounded by ε_N, because the preimage is contained in U outside G. We never divide by a signed unsafe conditional partition. On a safe context the joint conditional U distribution is exactly the normalized positive original e^{-βE}p on the product balls, with product Haar as reference. Total mass of safe contexts is at most 1+ε_N.

## 3. Uniform sparse factorization on every safe context

Write $D_B=D(U^B),\ G_B=D_B^{-1}$, and $D(U)=D_B+\sum_{e\in S} A_e$, $A_e=P_eA_eP_e,\ \|A_e\|\le C\delta$. Each A_e depends only on U_e and its center, including the complete forward/reverse adjoint block. G_B is a true original inverse on the safe context. The singular gap gives \(\|G_B\|\le C\beta\). For any two endpoint sets, the finite-range conjugation $D_{B,t}=e^{t d(\cdot,P_f)}D_B e^{-t d(\cdot,P_f)}$ changes D_B by ≤C t in operator norm by bounded row/column stencil (periodic distance is Lipschitz). With $t=c_1/\beta$ small, inverse norm stays ≤Cβ, yielding
\[
 \|P_eG_BP_f\|\le C\beta\exp(-c_1d(P_e,P_f)/\beta).
\]
No Hermiticity needed. Compress the determinant ratio by Sylvester to the direct sum of the P_e spaces, with block matrix $M_{ef}=\mathbf1_{e=f}I+P_eG_BP_f A_f$. Diagonal block $M_e=I+P_eG_BP_e A_e$ satisfies \(\|M_e-I\|\le C\beta\delta\le1/4\), so inverse ≤4/3. Factor out the diagonal block matrix. The remaining offdiagonal B matrix has norm ≤C J βδ e^{-c_1 r/β} by block row/column sums. For large N this is <1/2. Its dimension ≤24J, so the absolutely convergent trace-log series bounds
\[
\left|\log\left|
 \frac{\det D(U)/\det D_B}{\prod_e \det(D_B+A_e)/\det D_B}
 \right|\right|\le C J^2 e^{-c_1 r/\beta}=O(e^{-c_2\beta^2}).
\]
Here \(J\le4N^4\) and \(\log N=K\beta/4\), so reduce c_2 independently of J. All full and single-completion Pfaffians are positive; use their square-det relation to halve this real log bound. This supplies the exact determinant-ratio reduction for all completions, not just near a sampled configuration. Wilson plaquette weight ratios factor exactly since no plaquette involves two S-links. Consequently the normalized conditional density differs multiplicatively by exp(±C e^{-c_2β²}) from the product of its single-link **reference** densities relative to Haar balls,
\[
 \nu_e(dU_e)\propto
 e^{-\beta(E(U^B[e\leftarrow U_e])-E(U^B))}
 \frac{p(U^B[e\leftarrow U_e])}{p(U^B)}
 \mathbf1_{d(U_e,B_e)<\delta}\,dU_e .
\]
The product reference is computed in the original law with other selected links reset to B, not a new historical law. Normalization of the density comparison costs at most another factor exp(±same error). Thus replacing safe conditional readings of a bounded observable by this product has error $C e^{-c_2\beta^2}$ times its sup norm.

## 4. Nontrivial representation contraction

Every normalized reference density \(\nu_e\) dominates a fixed fraction \(\alpha>0\) of the uniform Haar probability \(\lambda_{B_e,\delta}\) on its ball, uniform over safe contexts, N and m. Indeed bounded plaquette gradient costs $C\beta\delta$ for the change of its real exponent; the compressed rank-24 determinant $I+P_eG_BP_e A_e$ costs at most $C\beta\delta$ in log via its norm <1/4 and the Pf square relation. Their product lies between fixed positive constants before normalization relative to the uniform ball.

At the identity the uniform ball is conjugation and inversion invariant. In the SU(2) irrep of highest integer weight n≥1, dimension n+1, the ball average is a real scalar $h_n(\delta)I$ by Schur's lemma. The normalized character at unit quaternion angle θ is
\[
 \frac1{n+1}\sum_{k=0}^n \cos((n-2k)\theta);
\]
the normalized angular Haar-ball density is proportional to \(\sin^2\theta\,d\theta,\ 0\le\theta\le\delta\). For fixed n, for sufficiently small δ each cosine is nonnegative; at least the weight n is nonzero. $1-\cos(n\theta)\ge c_n\theta^2$ on this interval, and the annulus δ/2≤θ≤δ contains a fixed fraction of the ball mass (sinθ comparable θ). Hence 0≤h_n(δ)≤1-c_n'δ². Left translation to B_e multiplies by a unitary, retaining its norm. Write \(\nu_e=\alpha\lambda_{B_e,\delta}+(1-\alpha)\widetilde\nu_e\); by the triangle inequality and norm≤1 under any probability of unitaries,
\[
 \Big\|\int\pi(U_e)\,d\nu_e\Big\|\le1-\alpha c_n'\delta^2
 \le1-c_\pi/\beta^2 .
\]
Inverting U_e gives the adjoint average, same norm. Along the path all other factors are fixed unitaries. Since the selected links occur individually once, independent integration replaces each in its original ordered product by its average (matrix order is retained). The resulting norm ≤(1-c_π/β²)^J≤exp(-c_π J/β²). Multiply by spectator norm, then restore the conditional product error and unsafe-context absolute bound from Sections 2–3. This proves (1), without invoking a physical gauge mixing or spectral-line hypothesis.

## 5. Fixed graphs, rotations and smeared limits

For definiteness consider a fixed finite embedded graph of straight physical segments in a guarded chart, merging identical overlaps and subdividing at all vertices/intersections (including partial overlaps), deleting zero-length parts. Choose an orientation on every segment g. Represent g by a fine lattice path of positive physical length, Hausdorff O(a) close to it, whose private fine links occur once. For axis-parallel rational vertices on the owner's grids this is the exact segment. For arbitrary rotated segments, round shared endpoints consistently and use a monotone digital straight path: order the coordinate-cell crossings along the line between rounded endpoints, then take the corresponding signed unit steps (ties given a fixed ordering). It stays O(a) from the segment and never retraces a fine link. An interior closed positive-length subsegment of g has positive distance from every other graph segment; sufficiently fine paths have ≥c_g/a private once-occurring fine links there. Shared paths near vertices are allowed. Every closed-loop label is a fixed word in those graph segment holonomies (use inverse on reversed traversals), so overlapping or retraced loops are represented without claiming independent loops.

From the private links of any one segment, greedily choose the required endpoint r-separated set S. Each chosen link rules out at most C(r+1)^4 lattice links (including periodic guard), hence J≥c_g/(a(r+1)^4) for sufficiently small a. On fixed P=Na or on P=a^{-1}/36 as in the joint sequence below, 1/a is a positive power of N, and exp(-cJ/β²)≤exp(-c/(aβ^{14})) is superpolynomial. More generally the estimate applies if private-link count is ≥N^η for any fixed η>0.

For any finite product of one chosen irreducible matrix coefficient on each graph segment, if at least one segment is nontrivial use (1) on that segment, with the other coefficients' bounded product as spectator independent of its private links. Constant all-trivial coefficient has expectation exactly 1. Thus every such finite coefficient word has the same limiting expectation as independent Haar graph segment variables, with superpolynomial errors for a fixed finite word. Peter–Weyl and its finite products (or Stone–Weierstrass using fundamental matrix-coordinate polynomials), and the total absolute bound 1+ε_N, give convergence of every fixed continuous graph-holonomy function H to
\[
 c_H=\int_{SU(2)^{|G|}} H(V_g:g\in G)\prod_g dV_g.
\]
This assertion is a statement about normalized signed integrals on the whole strict-subpole window; at nonnegative mass it is ordinary probability convergence. It includes normalized closed Wilson traces and continuous functions of finitely many such traces. The constant depends on the abstract graph and its words, **not** the angles, lengths or shape of its physical embedding. Rotating the graph and using the stated graph-respecting digitization gives the same limiting functional. Finite PW polynomials have the rate just proved; general fixed continuous H has convergence by uniform approximation, no claimed common rate.

For arbitrary finitely many independent spacetime positions of fixed graph-cylinder labels H_i, their translated graphs are pairwise disjoint for almost every position roster. Indeed the bad relative translations are contained in a finite union of difference sets of two straight segments, each a compact affine parallelogram/segment/point of dimension ≤2 in four dimensions. For each good roster the disjoint graphs have positive separation; lattice base positions converging to those positions eventually have private links in every segment. On these rosters the merged disjoint graph Haar integral is \(\prod_i c_{H_i}\). The original absolute law bound applied to all bounded products supplies an integrable common bound on compact physical tests. Therefore, identifying discrete sums with constant-cell cylinder functions and smooth test quadrature,
\[
 a^{4k}\sum_{x_1,\ldots,x_k} F(ax_1,\ldots,ax_k)
 \langle\prod_i H_i(x_i)\rangle
 \longrightarrow (\prod_i c_{H_i})\int F .
\]
Products prescribed at coincident positions are separate single labels on their merged graph, and obtain that graph's Haar constant rather than being inferred from independent-position limiting products. This bounded subhierarchy has actual continuous translation and arbitrary SO(4) rotation invariance (for simultaneous rotation of the shapes and positions with the same word graph). For fixed polynomial cylinders on such fixed finite graphs, excluding relative shifts within distance C a r of the difference sets costs at most $C_F(ar)^2$ in compact integration, because dimension ≤2 and cell shifts are O(a). Outside this excluded set private segments are available uniformly, so their finite PW errors are superpolynomial, and smooth sample-to-integral error can be paid to arbitrary order for the constant main term. This gives a quantitative $O_F((a\beta^3)^2)+O_F(a^p)$ polynomial-cylinder mixed moment error for any fixed p. No general smoothness rate for H required for the qualitative conclusion.

## 6. Consequence on the owner's exact bare-zero sequence, limited scope

Source pin: owner Issue #270, `n1/research/november_majorana_transfer_20261201/wilson_equation_distributions_dec07.md` @0ae1ee7f77a6c5c5fa0fa2c26223755685f58e26 (blob 3e30c28545f76b2563ca8681e35fe39fafca7275), §§2,4–5, equation (7):
\[
 a=(36\cdot3^n)^{-1},\quad P=3^n,\quad N=36\cdot3^{2n},\quad m=0,\quad\beta=4\log N .
\]
The native rare theorem applies here: take $L_0$ the smallest of {3^j,2·3^j:j≥0} ≥√β. Consecutive ratios ≤2, and $N=4\cdot3^{2n+2}$ is divisible by these L_0 with even quotient for large n (j=O(log n)). This is exactly the owner's original bare-zero measure, no change of regulator, mass or subsequence. Fixed compact graphs fit its growing physical box. The owner input uses the bounded continuous cylinder functions of normalized fundamental polygon-loop traces with rational-grid vertices and independent physical base positions, including a separate label for each prescribed coincident product. The theorem above gives their explicit (unrenormalized) limiting graph constants. In particular by the actual m=0 marginal positivity and the two independently smeared label moments, every such bounded smeared cylinder \(H(f)\) has
\[
 E H(f)\to c_H\int f,\qquad E|H(f)-c_H\int f|^2\to0 .
\]
This applies to spatial cylinders in the owner's D08 note `wilson_gauge_history_reconstruction_dec07.md` @9372242928191a9cb2a8d0b2c59df24850197ad7, §§2–3, equation (6) and the named positive-time finite products. Their smeared bounded source variables are all deterministic in that existing subsequence, so every finite history is a constant and its reflected OS form is the rank-one vacuum form (the completion of that restricted algebra is one-dimensional since 1 has norm one). This does not contradict the proved existence of its time generator, which on this subspace is zero. It clarifies that this restricted dictionary alone cannot witness nontrivial excitations. It does NOT conclude that the complete physical theory is trivial: perimeter-renormalized Wilson loops, field-strength/physical local sources, ordinary gluino rows, tuned trajectory and full source mixing are not these bounded marks.

D06 remains partial; actual physical qpoly far matched covariance in ternary_cylindrical_alias.md is not estimated by this proof. In particular (1) uses a nontrivial representation on a long path with many private single-use links; qpoly is a scalar local sum of closed words of shrinking physical extent, and trace products can contain trivial-representation channels. Nor is this an arbitrary renormalized Wilson-loop rotation theorem. No change to D04/D08 owner's files, scientific score, acceptance criterion or G register. The earlier D06 `scalar_sparse_elimination.md` (blob 6753794decb0f58d185037c60808f5c98240e329 at the input) established full-fiber product approximation via Wick cross matches; the present symmetric auxiliary-ball argument gives a uniform positive minorization sufficient to accumulate nontrivial representation contraction, not a second proof of induced exterior scalar mixing. The prior owner `OUTGOING_WILSON_LOOP_COVARIANCE_TRANSPORT.md`, `RG_NATIVE_STAPLE_LOOP_RELATION.md`, and `PHYSICAL_SPATIAL_LOOP_INNOVATION_CONCENTRATION.md` concern outgoing fresh-noise attenuation or one-edge/elementary innovation bounds, not this original signed fine-history sparse estimate.
