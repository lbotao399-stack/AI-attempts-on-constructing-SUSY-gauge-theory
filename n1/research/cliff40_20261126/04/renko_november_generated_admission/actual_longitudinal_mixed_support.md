# Ordered terminal gauge-star responses of the integrated Majorana quadratic

Issue #138, C15, Wilson–Majorana. Input PR #274, `27703e60f87b0c81f45105b621154eae2a89afbb`. Issue assignee Renko6626. Local calculation by OpenAI Codex. Use arbitrary real terminal fields and arbitrary nonempty finite compatible histories of the exact untruncated push, with the given changing ratios, patch parameters and positive noise strengths. The quantitative theorem assumes positive bare mass. It prices an arbitrary number of simultaneous **site gauge rotations** and, optionally, one **individual physical bond derivative incident to either endpoint**, in the same mixed response. This tests the true conditional law after all fields and tags are integrated.

## Physical inputs

* October `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`, `YM/RG/Block.lean` 36–53,58–72 (frames, original two kinds of tag, noise and Haar normalizer), `YM/Branch/Covariant.lean` 56–72 (same-tag likelihood and prediction covariance under the restricted fine gauge, calendar). Assume the stated original branch hypotheses.
* Recipient `cfdabc5d342474f46eaf425c24367afaa7c2d2e3`, `n1/research/october_recovery_20261125/ROUTE.md` §§0–1; `dcca26f87e9dd50114da3be53f0aa06591ec14cc`, `n1/research/cliff40_20261126/01/composed_kernel_and_gap.md` (4)–(8),(11)–(13); W5 `a901387556ac578738baa8c5e0c5360bcc865656`, `n1/research/october_route_20261125/w5_soul_step/conditional_measure/body_gauge/normalized_conditional_gauge_derivatives.md` (1)–(8). The single-stage formulas fix the source contacts and ordered noise derivatives. At the input head, `actual_massive_history_tube.md`, lines 14–49,75–97, supplies the fixed-history normalization, positivity and cell-block bounds for the actual multistage integral.
* November `yang-mills-group/OpenAI-QCD-20261104@53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`, `proof/YM/QCD/Runnel/Token.lean` 31–35 (`Crop`) and 69–78 (`Pack`, `Heritage`). The source requires complex differentiability and a uniform bound, real dependence on the entire declared support, endpoint covariance and both row and column budgets. Here only the **dependence on the gauge rotations and on the location of the differentiated marks** has a localized budget at general real fields. The value at the unrotated background can still depend on every terminal link. The earlier `all_active_haar_star_20261201.md` §§5–6 uses a single-stage flat-base Ward lower and constructs a path reference. Its transverse derivatives away from that orbit are a separate issue.

## The real-history law and its symmetries

Let terminal sites be denoted by capital or lower-case site letters and let $\iota$ be their nested embedding into the initial lattice. Final centered cells group the initial indices. On a held actual history use $q,c,D,M$ of the massive-history pin, with $L=\prod_i b_i$ over the executed gauge stages. In the original logarithm of the normalized conditional moment the canonical quadratic terms are
$$
 -\chi^TC_c\langle G\rangle\chi/2
 +\eta^T\langle H\rangle\chi+\eta^T\langle T\rangle\eta/2,
\quad H=M^{-1}q^Tc^{-1},\quad T=-M^{-1}C_f^{-1},\quad
 G=c^{-1}-c^{-1}qM^{-1}q^Tc^{-1}.
$$
All brackets have the same normalized history weight: the original bare gauge weight, all actual likelihoods and Haar-normalized noise factors, and $\det(c)^{1/2}\mathrm{Pf}(C_f M)/\mathrm{Pf}(C_f)$. The terminal field $V$ occurs in that weight only in the last noise. For the displayed canonical kernels the held insertion is independent of $V$. All other original source powers are retained in the raw functional before extraction; the theorem below gives constants for these three kernels. The quadratic of the negative logarithm flips all the displayed exponent signs. Terminal Berezin integration retains its original charge normalization.

Write $g\cdot V_b=g_w V_b g_v^{-1}$ for $b:w\to v$. Given a terminal site gauge $g$, lift it to the **original** sites by assigning it on $\iota$ and taking identity off $\iota$. Use the successive restrictions of this one lift at all intermediate centers, including substeps of each fermion block. These are legal periodic site rotations with the unchanged antiperiodic seam. Paths telescope at each intermediate endpoint, so all $Q$'s intertwine the two successive rotations. Covariance on the same gauge tag, orthogonal conjugation of $c,D,M$, invariance of Haar, and unit-determinant color transformations of all the Berezin variables give the following exact statements. The Pfaffian congruence preserves its orientation as well as its square. The scalar body obeys $D_0(g\cdot V)=D_0(V)$. Each integrated cell block $K_{xy}(V)$ of $\langle G\rangle,\langle H\rangle,\langle T\rangle$ obeys
$$
 K_{xy}(g\cdot V)=R_x(g_x)K_{xy}(V)R_y(g_y)^{-1}.                    \tag{1}
$$
On a terminal fiber $R$ is the spin-trivial adjoint; on an original cell fiber it applies that adjoint on the embedded site and is identity on the other sites. The transpose on a contact agrees with the inverse because the adjoint color representation is orthogonal, also after complexification.

In particular, rotate just one original site off $\iota$, restricting that fine gauge at each subsequent embedded grid. Its terminal restriction is identity even if the site persists for several stages. Haar averaging a lone canonical adjoint slot there gives zero. Thus the physical mixed $H$ vanishes on every nonembedded original row. A contact $T$ with a nonembedded site vanishes unless both fine sites coincide there, where the color tensor is proportional to $I_3$ for each spin pair. This follows from invariance under every rotation at that site and the scalar commutant of the three-dimensional rotation representation. The diagonal contact may vary with gauge-invariant terminal data. This projection acts on a complete monomial in the raw numerator. Applying it to factors separately would incorrectly delete some higher-source contractions.

## Mixed scores, including overlapping marks

For unit-norm $A_j\in\mathfrak{su}(2)$ in defining operator norm, choose sites $u_j$ (repetitions allowed) and act by
$g(\mathbf z)=\exp_{u_k}(z_k A_k)\cdots\exp_{u_1}(z_1 A_1)$.
Here each elementary gauge is identity away from its indicated site. Define $D_{\mathbf u}$ as $\partial_1\cdots\partial_k$ at zero of the function evaluated at $g(\mathbf z)\cdot V$. It is an ordered composition of site flows, including right multiplication by the inverse on incoming bonds. Let $a_j$ be the differential of $R$ in its indicated fiber. In Hilbert norm $\|a_j\|\le2$ by the commutator on complex traceless $2\times2$ matrices with Hilbert–Schmidt norm. Differentiating the group representation (1) gives exactly
$$
 D_{\mathbf u}K_{xy}=\mathcal A_k\cdots\mathcal A_1 K_{xy},\qquad
 \mathcal A_j B=1_{u_j=x}a_{x,j}B-1_{u_j=y}Ba_{y,j}.              \tag{2}
$$
Any remote site mark kills the whole ordered response. No commutation of two generators at the same site is used.

There is also a true single-bond marked tensor
$J_b(V)[B]=\partial_s K_{xy}(e^{sB}\!\cdot_b V)|_{s=0}$, where only $V_b$ is left multiplied, $B\in\mathfrak{su}(2)$, $\|B\|\le1$. Put $t=\beta_{\rm last}\,\mathrm{penalty}_{\rm last}$ and let $P_b$ be the last actual tagged prediction. For $K=\langle K^{\rm held}\rangle$ this is the bilinear covariance
$$
 J_b(V)[B]=\operatorname{Cov}_{\nu_V}
  (K^{\rm held}_{xy},\ t\,\mathrm{tr}(BV_bP_b^{-1})/2).
$$
The real score is bounded by $t$. Moving this left insertion through $g$ in (1) gives
$$
 J_b(g\cdot V)[B]=R_x(g_x)J_b(V)[g_w^{-1}B g_w]R_y(g_y)^{-1}.    \tag{3}
$$
On $J_b$ each $\mathcal A_j$ thus has the two endpoint actions in (2) and the additional action $-1_{u_j=w}J_b[[A_j,B]]$. Its norm contribution is at most $2\|J_b\|$ in the unit tangent supremum norm. A site outside $\{x,y,w\}$ annihilates the mixed response. This assertion for a fixed $b$ also holds when $b$ is arbitrarily far away.

For clarity these identities describe cancellations among true physical scores. In (2) evaluate the native terminal noise at $V(\mathbf z)=g(\mathbf z)\cdot V$. In (3) set $V(s,\mathbf z)=e^{sB}\cdot_b(g(\mathbf z)\cdot V)$ and mark $s$ too. For every nonempty subset $I$ of parameter marks set $h_I=\partial_I[t\sum_e\mathrm{tr}(V_e(s,\mathbf z)P_e^{-1})/2]_0$. The full mixed derivative of the normalized average equals
$$
 \sum_{\pi\ \text{partition of all marks}}
     \kappa_{\nu_V}(K^{\rm held}_{xy},(h_I)_{I\in\pi}).             \tag{4}
$$
Indeed it is the coefficient linear in a probe $v$ and multilinear in the marks in $\log\langle\exp(vK^{\rm held}_{xy}+\Delta\log K^{\rm noise})\rangle$. Do this entrywise with independent square-zero markers. The cumulant expansion groups the derivatives of the noise exponent into exactly the displayed partitions; normalized expectation supplies the subtraction. This includes every direct score contact on overlapping or repeated bond supports. Same-tag predictors remain held in every summand. Thus (2)–(3) price the grouped physical derivatives of the actual integrated coefficient, not independent absolute values of the terms in (4).

## Weighted row and column bound

Use terminal maximum-coordinate distance $r=d(x,y)$, $\alpha=\log(1+m/16)$ and the three constants from (3) of the massive-history pin,
$$
 C_G=3+18/(mL),\qquad C_H=6/(m\sqrt L),\qquad C_T=2/m.
$$
The pointwise held block bound is $C_K e^{-\alpha r}$ in cell operator norm. Positivity then gives $\|K_{xy}\|\le C_K e^{-\alpha r}$ and $\sup_{\|B\|\le1}\|J_b[B]\|\le2t C_K e^{-\alpha r}$ by the covariance formula. Spin charge has norm one. For fixed $x,y$ summing over **all ordered site lists** of length $k$ after taking the supremum over unit generators costs at most $4^k$ in (2): each stage pays $2(1_{u=x}+1_{u=y})$, with coincident sites counted with multiplicity. In (3) the corresponding sum costs at most $6^k$, using $2(1_{u=x}+1_{u=y}+1_{u=w})$. If summing three basis directions rather than taking their supremum, insert $3^k$.

Charge a genuine connected terminal marked hull $Y$ formed from a chosen shortest axis path from $x$ to $y$, all eight incident bonds for every distinct site mark, and the bond $b$ when present. In the bound with $J$ sum $b$ over all positive oriented bonds incident to $x$ or $y$ (at most 16). The path length is at most $4r$. In a nonzero term all marked stars have centers among at most three sites, with the possible third joined to an endpoint by $b$; hence $|E(Y)|\le4r+25$. For $0\le4\sigma<\alpha$, let $S_{\alpha,\sigma}=\sum_{r\ge0}(2r+1)^4 e^{-(\alpha-4\sigma)r}$. For $\tau\ge0$ the sum of the following quantities over $y$ at fixed $x$, or over $x$ at fixed $y$, obeys
$$
 \sum_{\rm other\ endpoint}\sum_{k\ge0}\frac{\tau^k}{k!}
 \sum_{\mathbf u}
 \left[
 e^{\sigma|E(Y_0)|}\sup\|D_{\mathbf u}K_{xy}\|
 +\sum_{b\ni x\ {\rm or}\ y}
 e^{\sigma|E(Y_b)|}\sup\|D_{\mathbf u}J_b\|
 \right]
 \le C_K e^{25\sigma} S_{\alpha,\sigma}
       (e^{4\tau}+32t e^{6\tau}).                                     \tag{5}
$$
Zero terms may have disconnected marks and contribute zero with any finite connecting paths. The proof sums the nonnegative estimates above using the volume-independent shell census. If charging the full terminal-site set instead of edges, a connected graph has at most one more vertex than edges. The weight prices the differentiated physical target bonds, both endpoints and a connecting path. On held fields each noise mark additionally reads all its predictor links/frames, original site and bond tags and branch footprint at the last incoming scale, as prescribed in the W5 pin. Equation (4) uses all such reads. It does not convert the integrated coefficient at the base $V$ into a function of the bonds of $Y$.

Orbit identities (1)–(3) also follow for arbitrarily large complex site rotations by holomorphic uniqueness on the compact real form, first for unnormalized raw tensors and the scalar, then division at a nonzero scalar. Indeed the terminal raw noise is entire in the matrix entries and its finite compact integral converges locally uniformly; algebraic inverses are entire on $SL_2(\mathbb C)$. In each Lie direction the real identity extends by the one-variable identity theorem, and real Lie basis directions complexify to local coordinates generating the connected site group. For a sparse admissible complex base with the massive-history bound (2), the same argument at that base follows by holomorphic continuation in the base as well. For the scalar $D_0$, its zero-free set therefore contains the entire site-gauge saturation of the sparse domain, also at $m=0$. In particular real-base orbit motions may affect every link, with correlated left and right factors. This statement supplies neither a uniform-width independent dense bond tube nor a uniform total-variation estimate on complex orbits.

Canonical $\eta$, $\chi$ and the signs of their contact were kept above. A covariant physical linear source row with a site-anchored transformation uses its actual external representation in (1) and its own weighted two-sided envelope, including all source radii, multiplicities, path and clover reads. A scalar contracted physical row has zero generator on that leg. For general inserted source monomials the original simultaneous gauge action rotates all slots together; explicit terminal insertions undergo their own derivatives in (4). No estimates for the size of such an arbitrary dictionary are needed or asserted for (5). At $m=0$ the normalized canonical tensors can be defined by the original Berezin minors and the positive scalar, so the exact symmetry and elimination statements persist; (5) uses $m>0$. The critical trajectory and the unrestricted sum over distant independent bond marks require additional estimates.
