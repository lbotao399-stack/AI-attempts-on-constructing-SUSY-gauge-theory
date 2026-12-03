# Removing the Pfaffian sign at masses approaching zero

Wilson–Majorana B08/C14, [Issue 107][issue], input [61ae3e00][input]. The November QCD lemma `push` keeps the full inserted polynomial across a Schur integration with invertible eliminated block. The chiral lemma `rate` transfers a bounded test between two normalized readings under its admissibility and comparison hypotheses. We establish a comparison for the actual Majorana cofactor on the original thermal links. [QCD proof][qcd] · [Chiral proof][su5]

Use the physical clock $t=N/3$, $3\mid N$, $\beta=4\log N$, and the original four-leaf clovers and spin projections. Fix $C>0,\alpha>0$ and put $d=C N^{-\alpha}$. For all sufficiently large admitted periods, uniformly in $-d\le m\le0$, the change from the signed to the absolute sea, keeping the original valence mass and all original source factors, changes each of the six normalized Ward rows by at most
$$
 \exp[-c N^{\min(2\alpha,4)}\log N].                                      \tag{1}
$$
Both independently integrated determinants satisfy (1), with a possible reduction of $c>0$. For $\alpha\ge1/2$ the same bound holds **after dividing the errors by the signed positive current Wronskian**. In particular at $|m|\le C/N$ the exponent is $-cN^2\log N$.

**A necessary gauge event.** Write $W=\operatorname{Re}D_0$ for one real color copy of the covariant half-Laplacian, and $p_m$ for the oriented Pfaffian. By [mass-zero positivity](zero_sea_mass_boundary.md), outside a Haar-null set $p_m<0$ entails a singular Wilson operator at some intermediate mass. Thus $\lambda_{\min}(W)\le d$. Take
$$
 l=\left\lfloor\min(N/2,1/(16\sqrt d))\right\rfloor .
$$
Partition each coordinate circle into intervals of lengths between $l$ and $2l$, with the temporal seam on a boundary. Dropping the positive squared differences between boxes leaves a direct sum of Neumann forms. In at least one box a real color mode $\phi$ of norm one has energy at most $d$. Write $v$ for its site count, $g_x=\sqrt v\,|\phi_x|$, and use uniform site averages. The scalar Neumann gap is at least $1-\cos(\pi/(2l))\ge1/(2l^2)$. The scalar modulus costs no more bond energy than the color vector. Consequently $\operatorname{Var}(g)\le2l^2d$ and $\mathbb E g^2=1$. Since $\mathbb E(g-1)^2=2(1-\mathbb E g)\le2\operatorname{Var}(g)$, the fraction of sites with $g<1/2$ is at most $16l^2d\le1/16$.

There are at least $(4-4/l)v$ internal bonds. Deleting bonds incident to bad sites removes at most $8v/16$. Thus at least $3v$ bonds with both ends good remain for $l\ge8$. Write $n_x=\phi_x/|\phi_x|$ at good sites. The identity
$$
 |g_x n_x-g_yR_e n_y|^2=(g_x-g_y)^2+g_xg_y|n_x-R_e n_y|^2
$$
for an internal adjoint rotation $R_e$ bounds the sum of squared direction errors on the retained bonds by $8vd$. Round each such direction within chord $\sqrt d$ using at most $C_1/d$ points of the unit sphere. The rounded sum is at most $2(8vd)+8d(4v)=48vd$.

For prescribed good sites and rounded directions, keep any fixed $3v$ of their retained bonds. Under product Haar each squared chord is uniform on $[0,4]$, independently across bonds. The probability that their sum is at most $48vd$ is at most $(12vd)^{3v}/(3v)!\le(4\mathrm e d)^{3v}$ by simplex volume. Taking the union of all site subsets and direction assignments costs at most $2^v(C_1/d)^v$. This gives the box probability $(C_2 d^2)^v$ in product Haar.

**The original source weights.** To retain the undivided rows at a singular field, use $H_a=\prod_{j\;{\rm singular\ pairs}}\max(a,\sigma_j(D_m))$ with $a=c_b/\beta$ from the [all-period clipped normalization](all_period_clipped_normalization.md) for a fixed $0<b<77/100$. Eventually $d<b/\beta$ and its partition satisfies $Z_{\rm clip}/Z_m\le2$, with $Z_m=\int p_m e^{-\beta E}\,dU>0$, $dU$ product Haar and $E$ the original Wilson plaquette energy.

Under the probability proportional to $H_ae^{-\beta E}$ the density on any given $j$ bonds, also conditional on the exterior, is at most $[C_3(1+\beta)^3(9/a)^4]^j$ relative to their product Haar. For one bond the Wilson exponent is $C_4\beta$-Lipschitz on the fundamental group, since only six plaquettes use it. Integrating over a chord ball of radius $1/(1+\beta)$ at its maximum bounds the Wilson conditional density by $C_3(1+\beta)^3$. Varying this bond changes the Wilson matrix by rank at most eight. Each of the two hops uses a rank-two spin projector and a difference of two adjoint rotations of rank at most two. Singular-value interlacing integrated against the clipped logarithm on $[a,9]$ gives the factor $(9/a)^4$ since each paired singular value is counted once. Conditioning on fewer bonds averages the bounded conditional density. Iteration gives the displayed estimate for $j$ bonds. Apply it on the selected $3v$ bonds before taking the union of nets, so the additional factor is at most $\exp(C_5v\log(2+\beta))$. There are at most $N^4$ boxes and $v\ge l^4\ge c_C N^{\min(2\alpha,4)}$ eventually. The $\log(1/d)$ from the Haar estimate absorbs the cost in $\log(2+\beta)$. This proves (1) for the clipped probability of $\lambda_{\min}(W)\le d$.

Let $p_R$ be an original undivided row and $Z_{\rm abs}=\int |p_m|e^{-\beta E}\,dU$. Its signed reading is $\int p_R e^{-\beta E}\,dU/Z_m$. With the absolute sea the very same valence contraction $p_R/p_m$ gives $\int\operatorname{sgn}(p_m)p_R e^{-\beta E}\,dU/Z_{\rm abs}$. The analytic Pfaffian zero set is Haar-null. For the original clocks $t,t\pm1$, [the full source estimate](physical_ward_heat_baths.md) gives $|p_R|\le C H_a/a$ in the source normalization there. Polynomial factors from the original sums do not affect (1). Also
$$
 0\le (Z_{\rm abs}-Z_m)/Z_m\le 2(Z_{\rm clip}/Z_m)
             \Pr_{\rm clip}(\lambda_{\min}(W)\le d).
$$
Subtracting the two readings therefore proves (1) in signed-vacuum units. This argument applies to any fixed number $2j$ of inserted gluino rows with polynomial total products of row norms, using the exterior cofactor bound $a^{-j}H_a$ in place of $a^{-1}H_a$. It includes the ordered electric and magnetic entries and the original saturated source at zero modes. Telescoping the two independent factors of each determinant proves (1) for their complete normalized readings.

For the positive signed current Wronskian at this physical clock, the [lower bound on the full current matrix](physical_clock_signed_low_overlap.md) is $c g^4R^{-17}\exp[-64(t-R)/R]$ with $g^2=4/\beta$ and $R=2\lfloor c_*\beta^{1/64}/2\rfloor$. The inverse costs $\exp[O(N/R)]$ times powers of $\beta$. For $\alpha\ge1/2$ this is absorbed in (1). This relative estimate also holds on $d=C N^{-1/2}(\log N)^s$ for fixed $s<65/128$, with error at most $\exp[-cN(\log N)^{1-2s}]$. Indeed $l^4\log(1/d)$ is bounded below by a positive multiple of $N(\log N)^{1-2s}$, whereas $N/R$ is bounded above by a constant times $N(\log N)^{-1/64}$. The positive-measure expectation of the mixed source determinant still needs a sign or a controlled residual. The fixed lower endpoint $-1/2592$ lies outside this shrinking-mass estimate for large $N$.

[Exact geometric and normalization checks](check_mesoscopic_ward_sign.py). Human operator Li Botao. OpenAI Codex calculation. Distinct internal OpenAI Codex reviewers `scope_review` and `transfer_review` checked the Neumann constants, the uniform one-link conditional comparison, the six cofactor rows, the signed Wronskian units and the logarithmic endpoint range.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/61ae3e005b902f56a500f1e7ded044610a01d4cf
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L57-L78
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L50-L60
