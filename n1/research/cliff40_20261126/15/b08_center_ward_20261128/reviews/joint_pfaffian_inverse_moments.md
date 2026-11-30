# Full inverse moments under the joint Majorana Pfaffian and source comasses

Issue 149, Wilson–Majorana B08/C15. Independent calculation by OpenAI Codex for Li Botao, 30 November 2026. Input `1015a85f4b7992342546e25f5847a181864a6283`. Keep the original bare fields through the second lift. Fix a fine field $U$, take the genuine October tag law and sample its outgoing field $V$. Multiply by $F_0$, the absolute oriented joint fine/intermediate Majorana Pfaffian divided by its fixed charge normalization, or by $F_k$, the comass of its full raw $2k$-row alternating source coefficient. Normalize after this insertion. The terminal gauge field is integrated. At $z=4\kappa\log N$ with fixed $\kappa>0$, fixed patch order and any fixed viable cutoffs with a [closed uniqueness margin](compact_october_predictor.md), every $r>0$ satisfies
$$
 \sup_{\substack{N\ \mathrm{sufficiently\ large},\ U,\ m\ge0\\
                       k\ \mathrm{allowed\ source\ orders}}}
 \mathbb E_{F_k}\big[\|L_2(U,V;m)^{-1}\|^r\mid U\big]<\infty .
$$
For $m\ge0$ the joint oriented Pfaffian is nonnegative: at positive mass the Hermitian joint form is strictly positive, and the sign at zero follows by mass continuity. The result concerns the matrix inverse under the indicated positive source laws. Extra fixed outgoing gauge observations or divided source coefficients would change those laws. [Original augmented joint Pfaffian and degrees][degree] · [Raw complementary comass definition and degrees][source]

**Cap and Haar comparison on a cell.** Hold the fine field, the complete October tag and all outgoing bonds exterior to a chosen set of $b$ variable cell bonds fixed. The remaining density, before normalization, is
$$
 F_k(V)\prod_{\substack{e\ \mathrm{variable}\ \mathrm{bonds}}}
       \exp[-z\,\mathrm{price}(V_eP_e^{-1})]
$$
against product probability Haar, with predicted bonds $P_e$. In each varying fundamental quaternion each coefficient of the undivided tensor is a polynomial of degree at most $d=24$. The augmented skew matrix gives this bound because a varying intermediate link uses one of twelve auxiliary slots and each adjoint entry is quadratic. Deleting slots to form any complementary coefficient preserves the degree bound. The tensor comass may be used throughout the following comparison.

Let $\rho=(1+z)^{-1/2}$, so $0<\rho\le1$. For any scalar polynomial of degree at most $d$ in one quaternion, the [source cap interpolation][degree] bounds the integral over the angle-$\rho$ cap about any prescribed group element from below by $c_d(\rho)$ times the full integral of the absolute polynomial. With $n=2d$ and $\Delta=\rho/[4(n+1)]$ its explicit constant is
$$
 c_d(\rho)=\frac2\pi\sin^2(\rho/2)\,\Delta\, n!
                           \left(\frac{\Delta}{2\pi}\right)^n
 \ge c_d\rho^{2d+3},\qquad c_d>0 .
$$
Here $\sin(\rho/2)\ge\rho/\pi$. The same inequality holds for the norm-valued tensor using the source interpolation, with constant independent of its dimension. Applying it successively at the $b$ fixed predictions gives a product-cap fraction of at least $[c_d\rho^{2d+3}]^b$. On these caps $z\,\mathrm{price}\le z\rho^2/2\le1/2$ per link. If $dV$ is product Haar on the $b$ links, their unnormalized conditional partition is therefore at least
$$
 e^{-b/2}c_d^b(1+z)^{-b(2d+3)/2}\int F_k\,dV .
$$
For fixed $b,d$, scalar polynomial restrictions to the product of $b$ unit-quaternion spheres form a finite-dimensional space. The Haar $L^1$ norm is a norm on these continuous restrictions. Consequently their supremum is bounded by $C_{b,d}$ times their Haar $L^1$ norm. At a maximizing point of a tensor norm, a norm-one linear functional attains that norm. Applying the scalar inequality to this functional yields $\sup F_k\le C_{b,d}\int F_k\,dV$ with the same constant for every tensor order and dimension.

**The separate fixed-gap estimate.** For one bond ($b=1$) whose fundamental noise chord exceeds $\tau>0$, its Wilson price exceeds $\tau^2/2$. Keeping this exponential in the numerator and using the one-link denominator above gives
$$
 \mathbb P_{F_k}(\mathrm{chord}>\tau\mid U,\mathrm{tag},\mathrm{other\ bonds})
 \le C_d(1+z)^{51/2}\exp[-z\tau^2/2] .
$$
For the numerical path cutoffs use $\tau=1/128$. For a general closed uniqueness margin take a fixed $\tau>0$ small enough for the zero-noise compact cell estimate to retain at least half its joint lower coefficient. In either case a cell in which all 216 bonds pass provides a fine-spinor anchor. Union over the cell's 216 edges and condition on the exterior of that cell. At $z=4\kappa\log N$ the probability of cell failure given this exterior is at most $N^{-\kappa\tau^2}$ eventually. For distinct cells these conditional bounds multiply for simultaneous failures: the indicators of all other failed cells are measurable in the chosen cell's exterior, so integrate one indicator at a time under the same original tilted law. Any zero-density exterior can be omitted; the underlying inequalities hold before division.

Choose an integer $A$ with $A^4\kappa\tau^2\ge p+4$, partition the final torus into rectangles having sides between $A$ and $2A$, and union over at most $N^4$ rectangles. Each rectangle has a passing cell except on an event of probability at most $N^{-p}$. The [deterministic propagation and Schur test](sampled_superbox_gap.md) give a fixed $g_p>0$ such that $\mathbb P_{F_k}(\sigma_{\min}(L_2)<g_p\mid U,\mathrm{tag})\le N^{-p}$ for all sufficiently large $N$. The nonnegative bare mass term improves the joint lower form for every $m\ge0$. All constants are uniform in the tag, fine field and allowed source order.

**Small singular values.** Let $S$ be the cell's $3\times3$ color test matrix obtained by joining its 81 rooted intermediate averaged paths to the fine tree. Its product-Haar probability of $\sigma_{\min}(S)<t$ is at most $C t^{1/4}$, uniformly in the fine tree, by the [two-endpoint determinant calculation](two_endpoint_inverse_moments.md). With $b=216$ use the product-cap partition estimate, $F_k\le C_{216,24}\int F_k\,dV$ and the upper bound one on the outgoing exponentials. At every exterior of positive mass,
$$
 \mathbb P_{F_k}(\sigma_{\min}(S)<t\mid U,\mathrm{tag},\mathrm{exterior})
 \le C(1+z)^{5508}t^{1/4},\qquad 5508=216(2\cdot24+3)/2 .
$$
The same conditional peeling now bounds the probability that every test in a rectangle fails. If one test passes per rectangle, the deterministic massless joint form has lower bound $c_A t^2$, with $c_A>0$ depending only on $A$. For $m\ge0$ the actual lift has at least that singular floor. Hence for $0<s\le c_A$,
$$
 \mathbb P_{F_k}(\sigma_{\min}(L_2)<s\mid U,\mathrm{tag})
 \le N^4\left[C(1+z)^{5508}(s/c_A)^{1/8}\right]^{A^4}.
$$
Both this and the fixed-gap bound are uniform in the tag and survive its actual $F_k$-weighted marginal. The singular event has zero probability. The normalized full-comass fibers at each $U$ are nonzero for all sufficiently large $N$: under the unweighted kernel the same small-$s$ proof ensures that $L_2$ is almost surely invertible for every positive tag, and the first lift is invertible at $m\ge0$. The joint skew matrix is then nonsingular. The exterior powers of its inverse skew form are nonzero at each allowed order, so every full complementary comass is positive there.

Choose $A^4/8>r+4$ and take $p>r$ in the independently obtained fixed-gap bound. Integrating the small-$s$ estimate against $r s^{-r-1}$ from zero to $N^{-1}$ costs at most $C_{A,r}(1+z)^{5508 A^4}N^{4+r-A^4/8}$, which tends to zero. From $N^{-1}$ to $g_p$ the integral is bounded by $N^{r-p}$. The remainder is at most $g_p^{-r}$. This proves the full moment claim.

The small-$s$ estimate alone is independent of all predictor cutoff values. For the original joint Wilson–October integrals in which the fine field is also integrated and the terminal links are integrated, the [published rare-block estimate][global] and its [simultaneous complementary-comass extension][source] give the requisite separate fixed-gap estimate at the original viable choices, with $\beta/\log N$ tending to a finite positive value and $z/\beta$ fixed positive in the cited regime. Combining that estimate with the uniform-in-$U$ small-$s$ bound proves every inverse moment there, in particular at $m=0$. This differs from the every-fine-field estimate above. A running negative mass subtracts from the fine form; its exceptional fine fields are outside this proof.

[degree]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/joint_pfaffian_boxes.md#degree-of-the-full-joint-pfaffian-in-one-link
[source]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/logarithmic_joint_sources.md
[global]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/logarithmic_joint_sign.md
