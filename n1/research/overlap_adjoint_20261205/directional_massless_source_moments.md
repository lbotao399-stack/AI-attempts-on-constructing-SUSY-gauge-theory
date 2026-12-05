# Vacuum-unit comparisons using only directional first inverse moments

Issue #305, C14, input main 5a620493a0e5f4989ec6ce00855f7a285c111afc. Li Botao, operator. OpenAI Codex, derivation. The [many-mask source bound](multiple_charged_fillings.md) used a global fine-gluino gap and local squared inverse moments on the incoming neutral field. The following sufficient conditions involve one inverse power of its singular values, tested only on specified rows.

Keep its neutral reference $U_0$ with invertible $D_0=D(U_0)$, reference-energy assumptions, and original gauge and terminal source. Write $|D_0|=(D_0^*D_0)^{1/2}$, $H_0$ for its Hermitian Wilson kernel and $R_0(z)=(z-H_0)^{-1}$. Use the positively oriented circle $\Gamma$ of radius $7/2$ around $4$; it encloses the positive Wilson band and is uniformly separated from both real bands. For the $M$ variable edges, with $P_e$ projecting onto both endpoints, require
$$
 \sum_{\substack{e\\\mathrm{variable\ edges}}}
 \sup_{z\in\Gamma}\operatorname{Tr}
  [P_e R_0(z)^*|D_0|^{-1}R_0(z)P_e]\le A M .                          \tag{1}
$$
Cut the variable edges of every terminal averaging tree. On each remaining component take the image of the reference terminal mean adjoint restricted to its fine sites in that cell; explicitly this is the range of the component site projection applied to $Q_b(U_0)^*$ on that terminal cell's twelve spin-colour coordinates. Let $P_{\mathcal W}$ be the orthogonal projection onto the direct sum of those ranges. Require
$$
 \|P_{\mathcal W}|D_0|^{-1}P_{\mathcal W}\|\le AN.                    \tag{2}
$$
Here $A$ is fixed independently of the lattice. Conditions (1) and (2) replace both inverse hypotheses in the original **vacuum-unit** bounds for [one mask](charged_fillings_vacuum_units.md) and [arbitrarily many separated masks](multiple_charged_fillings.md), with identical exponents and the same unrestricted outgoing fields. The reference remains neutral and invertible at the given cutoff. No lower bound on its global least singular value is assumed. The earlier smooth neutral reference families satisfy (1) by Cauchy–Schwarz and their marked squared-inverse estimate, and (2) by their global gap.

## The physical source subspace

The row weight of $Q_b^*$ on a fine site in its block is $b^{-2}$ times inverse parallel transport from the terminal root, with the original scalar seam sign. On each component after the tree cut the discrepancy of the root-to-site product of a new filling from its reference, multiplied on the right by the reference inverse, is constant. Indeed the two products append the same factor on every uncut tree edge, including a reversed traversal. Thus on each component $Q_b(V)^*$ belongs to the reference range restricted there, with a constant rotation of its terminal colour argument. All of its columns lie in $\mathcal W$. Each removed tree edge increases the total component count by one. Consequently $\operatorname{rank}P_{\mathcal W}\le r+12M$, with $r$ the fixed terminal rank. The span depends only on the uncut tree links, since choosing another reference changes each component map by a constant rotation on its input. Components in distinct cells or separated components in a cell have disjoint fine support. The actual terminal row map stays coisometric. [Tree structure](fixed_block_data_charge_insertion.md)

## Put half an inverse on each side of the changed stencil

The overlap is normal. Conjugation by its chirality grading sends $D_0$ to $D_0^*$, so chirality commutes with $|D_0|$ and with $B=|D_0|^{-1/2}$. In the polar decomposition write $D_0=U|D_0|$ with unitary $U$. For any additive perturbation $Y$ of this finite matrix,
$$
 \frac{|\det(D_0+Y)|}{|\det D_0|}
 =|\det(1+U^* B Y B)| .
$$
This follows by multiplying $D_0+Y$ on both sides by $B$; $B D_0 B=U$ by normality.

Let $\Delta H=H(V)-H_0$, $\delta$ the largest changed link chord and $P$ the projection on all their endpoints. Then $\Delta H=P\Delta H P$ and $\|\Delta H\|\le C\delta$. Two uses of the resolvent identity give
$$
 D(V)-D_0=(2\pi i)^{-1}\int_\Gamma
 \mathrm{chir}\,R_0(z)[\Delta H+\Delta H(z-H(V))^{-1}\Delta H]R_0(z)\,dz .
$$
The middle matrix is supported on $P$ and has norm at most $C\delta$, by the outgoing Wilson gap and $\delta\le2$. The same formula and norm bound hold on the complex rays in the low integration cubes of the many-mask proof, by uniform small perturbation of the Wilson resolvent and $\|\Delta H\|\le C\beta^{-1/2}$ there. By (1) $\|BR_0(z)P\|_{\rm HS}^2\le AM$. The right factor $P R_0(z)B$ has the same bound by taking adjoints at $\bar z\in\Gamma$. Chirality can be moved past $B$ on the left. Schatten Cauchy–Schwarz gives
$$
 \|B[D(V)-D_0]B\|_1\le C A M\delta .                                  \tag{3}
$$
For the source part at any admitted real $V$, using $P(V)=Q_b(V)^*Q_b(V)$ and positivity,
$$
 \|B\,t P(V) B\|_1
 =t\operatorname{Tr}[Q_b(V)|D_0|^{-1}Q_b(V)^*]\le t r A N .
$$
Here $t=(bc_b)^{-1}$, $b=N/32$, $c_b=(1-b^{-1})/2$. Hence the full terminal source is at most $p(U_0)\exp[C_A(M+r)]$ on every filling. On the lower complex rays (3) gives the normalized ordinary vacuum Pfaffian upper bound $\exp(C_A M/\sqrt\beta)$ used by the real-ray lower integral. The [ray inequality and gauge energy comparison](multiple_charged_fillings.md) now apply unchanged, even at $J=1$. This proves the stated vacuum-unit estimates including all terminal words. The definition of exterior eligibility remains measurable: exhaust the invertible references by closed sets $\sigma_{\min}(D_0)\ge1/n$, take compact projections at each $n$ and their countable union. The component projection is continuous there since each component map has Gram matrix equal to its fixed positive site fraction times identity.

## Integrating all fillings of a growing box

For the box of side $L$ in [the local normalization theorem](massless_box_source_normalization.md), impose (1) and (2) using **all** of its closed-box edges, even fixed ones, and assume $E_{\rm box}(U_0)\le c_A L^{-10}/4$. Whenever $L^{14}\log\beta=o(\beta)$, the conditional full terminal source integral divided by the ordinary vacuum integral is bounded by $C_{A,r}$ for every qualifying exterior.

Use a boundary-fixed tree with a bounded number of coordinate runs on each root path. At a boundary vertex having a zero coordinate, decrease the first nonzero coordinate until it is zero; repeat to the origin. At a boundary vertex with no zero, keep its first maximal boundary coordinate (value $L$) fixed and decrease its first other coordinate until a zero is reached. These rules specify parents consistent along each run, stay on the boundary, and strictly decrease coordinate sum. Attach interior vertices by first decreasing coordinate one to zero. Every root path now uses at most five straight runs. Each tree loop for a non-tree edge has a bounded number of runs. Sorting these runs by coordinate, commuting whole consecutive runs of different axes at a time, uses a bounded number of rectangles. An interchange of two runs stays in the box and sweeps a rectangle of at most $L^2$ distinct faces. Runs of one axis at the same location concatenate or backtrack. Equivalently process the runs successively into the ordered coordinate path to the current endpoint, so each intervening rectangle stays between coordinates of the root, the start and the end of that run. This also handles signed steps. The bounded number of rectangles bounds the multiplicity of any face by an absolute constant. Thus Cauchy–Schwarz bounds the sum of face chords in the filling by $C L\sqrt{E_{\rm box}}$. Tree frames agree on the boundary for $V$ and $U_0$. For $E_{\rm box}(V)\le c_A L^{-10}$ the resulting relative gauge changes links only in the box, with maximum chord $\delta\le C L\sqrt{c_A L^{-10}}$. Since $M\le C L^4$, (3) gives $\|B[D(V^g)-D_0]B\|\le C A\sqrt{c_A}<1/2$ for the chosen $c_A$. Therefore
$$
 D(V^g)^{-1}=B\,[U+B(D(V^g)-D_0)B]^{-1}B,\qquad
 \|Q_b(V^g)D(V^g)^{-1}Q_b(V^g)^*\|\le2AN .
$$
The same terminal subspace bound applies after this gauge since all changed tree edges are included in the cut. Gauge covariance preserves the scalar densities. The determinant lemma on the $r$ terminal rows bounds $T_b(V)/p(V)$ by $c_b^{r/2}(1+2ANt)^{r/2}$. For higher energies use the arbitrary-filling upper bound and the preceding ray lower estimate on the true mask; its summed mark costs at most the full box allowance $C A L^4$ even if that mask is smaller. Exactly as in the box theorem the log ratio of the high contribution to the full denominator is at most
$$
 -3c_A\beta/(4L^{10})+C_{A,r}(1+L^4\log\beta)
       +C\sqrt{\beta L^4 E_{\rm box}(U_0)} .
$$
The last positive term divided by $\beta/L^{10}$ is at most $C_A L^7/\sqrt\beta$, which tends to zero. This proves the uniform bound.

If a measurable set of qualifying exteriors for one chosen box has probability at least $\delta_*>0$ under the complete terminal measure, integrating the conditional inequality gives $Z_{\rm top}/Z_0\le C_{A,r}/\delta_*$. The same implication holds for a box translated independently and uniformly by averaging the integrated inequalities. The [marked spectral estimate](typical_marked_first_inverse.md) controls the part of (1) above a shrinking singular-value threshold under the actual laws. A positive-probability supply of neutral references with the remaining low-mode bounds is open.
