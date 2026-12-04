# Quadratic source insertions below the one-loop coefficient

Use the actual signed Wilson–Majorana integral and the mass interval of the [all-period comparison](all_period_subpole_conditional_boxes.md). The November QCD [polynomial source transport][qcd] retains the whole insertion. The chiral SU(5) [marked integral][chiral] requires its own normalization. Here both can be computed on the same gauge fields after exponentiating a quadratic insertion.

Fix a strict mass margin. For the exponent $e^\alpha=1+m+c_*/\beta$ with $b<c_*<b_{\rm pole}$, choose $C\ge1$ as in the coordinate bound of the all-period comparison. For an ordered list $R$ of $2k$ fine spin-color coordinates, $L_*(R)$ is its least total periodic matching distance. The distance $d(i,j)$ is the maximum-coordinate distance between the two sites, including distance zero for distinct coordinates there. Write $p_R$ for the undivided coefficient and $Z_m$ for the original signed vacuum. Thus
$$
 \int e^{-\beta E}|p_R|\,dU\le Z_m C^k e^{-\alpha L_*(R)}
 \qquad (k\ge1).
$$

In the existing order of independent Grassmann coordinates $\psi_i$, multiply the physical integrand by
$$
 \exp\left(\sum_{\substack{i<j\\\mathrm{coordinate\ pairs}}}
                         K_{ij}(U)\psi_i\psi_j\right).
$$
Here $K_{ij}(U)$ is the actual coefficient of the ordered monomial, possibly complex and gauge dependent. Denote the resulting undivided source by $p_R(K)$ and its integrated vacuum by $Z(K)$. For measurable coefficients use the deterministic bound
$$
 S=\sum_{\substack{i<j\\\mathrm{coordinate\ pairs}}}
             e^{\alpha d(i,j)}\|K_{ij}\|_\infty .
$$
Then, for $k\ge1$,
$$
 \frac{\int e^{-\beta E}|p_R(K)|\,dU}{Z_m}
 \le C^k e^{-\alpha L_*(R)} e^{CS},\qquad
 \left|\frac{Z(K)}{Z_m}-1\right|\le e^{CS}-1 .
 \tag{1}
$$

Indeed the even pair monomials commute and square to zero. Their exponential is the product of their individual affine factors. Terms sharing a coordinate with $R$ or another selected pair vanish. Join any minimizing matching of all remaining external and selected coordinates to the edges of the selected pairs. The multigraph has degree one at the original external coordinates and degree two at the inserted coordinates. Its paths pair all original endpoints and its cycles have nonnegative length. The triangle inequality gives
$$
 L_*(R)\le L_*(R\cup\{\text{selected coordinates}\})
                       +\sum_{\substack{(i,j)\\\mathrm{selected\ pairs}}}d(i,j).
$$
Each added pair therefore costs at most $C e^{\alpha d(i,j)}\|K_{ij}\|_\infty$ after taking the absolute integral. Summation over subsets costs at most $e^{CS}$. For the vacuum difference subtract the empty term before applying the bound so only positive source degrees enter. Division by the perturbed vacuum in the joint domain $CS<\log 2$ costs at most $(2-e^{CS})^{-1}$. This also gives a zero-free domain and holomorphy for analytic finite families of coefficients there, by finite Grassmann expansion (with locally bounded envelopes for gauge integration).

For site mass increments $w_x$, the six charge pairs at each site have coefficient modulus $|w_x|$ and zero length. Thus $S=6\sum_{x\;\mathrm{sites}}|w_x|$. A common increment $w$ on every site has $S=6N^4|w|$. On $|w|\le\log(3/2)/(6CN^4)$ the perturbed normalized marked reading is bounded by $3 C^k e^{-\alpha L_*(R)}$. Cauchy's estimate at the center gives
$$
 \left|\partial_m^j\left(\frac{\int e^{-\beta E}p_R\,dU}{Z_m}\right)\right|
 \le 3 C^k j!\left(\frac{6CN^4}{\log(3/2)}\right)^j e^{-\alpha L_*(R)} .
$$
The same calculation for a mass supported on a set of sites replaces $N^4$ by its number of sites and differentiates its common amplitude. It applies also to fixed bounded gauge spectators, with their supremum as a prefactor. The radius for a homogeneous shift shrinks with volume. A shift to an independently determined critical mass requires estimates along that trajectory.

Human operator Li Botao. OpenAI Codex, issue [107][issue], input 49df6aeb. Internal OpenAI Codex reviewer scope_review checked the path decomposition, complex gauge-dependent coefficients and normalization by the perturbed vacuum.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L57-L78
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
