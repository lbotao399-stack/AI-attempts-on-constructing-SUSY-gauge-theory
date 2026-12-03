# One positive sampling law for the entire signed Ward mass search

Wilson–Majorana B08, [Issue 107][issue], input [fbbc584b][input]. Human operator Li Botao. OpenAI Codex calculation. Work on the original $N^4$ thermal torus, $N=3t\ge36$, with the physical four-leaf clovers and both independent histories. Let $\mu$ be normalized pure Wilson probability at the prescribed stiffness, in particular $\beta=4\log N$. The November QCD [mass calibration][qcd] requires the marked density of the same run and the chiral [normalized source comparison][su5] uses a common vacuum. Here the same positive proposal covers every sea and valence mass $|m|\le1/2592$ together. All signed factors are included before the two independent gauge integrations.

**A mixture of physical sea masses.** The oriented Pfaffian $p_m(U)$ is a polynomial in $m$ of degree $D=6N^4$. Write $L(m)=\int |p_m|\,d\mu>0$. Choose $D+1$ masses $m_0,\ldots,m_D$ in the closed search interval maximizing
$$
 \frac{\prod_{i<j\;{\rm nodes}}|m_i-m_j|}
      {\prod_{j\;{\rm nodes}} L(m_j)} .                                    \tag{1}
$$
This continuous function has a positive maximum, hence the nodes are distinct. For each $U$, interpolate the polynomial $p_m(U)$ at those nodes. The coefficient of $p_{m_j}(U)/L(m_j)$ in $p_m(U)/L(m)$ is the signed determinant ratio in (1) after replacing node $j$ by $m$. Its modulus is at most one. Therefore the density $h$ of the equal mixture of those $D+1$ normalized absolute-Pfaffian laws relative to $\mu$ satisfies
$$
 \frac{|p_m(U)|}{L(m)}\le(D+1)h(U),\qquad
 \int\frac{|p_m|^2}{L(m)^2 h}\,d\mu-1\le D .                               \tag{2}
$$
Thus all physical absolute sea laws share this finite second-moment comparison even though [direct negative-mass reweighting can have infinite second moment](absolute_sea_mass_crossing.md). The [physical mass bridge](physical_sea_mass_bridge.md) instead samples adjacent physical sea laws and recovers their partition ratio.

**The signed insertions.** Include the mass coefficients of $p_m$ and all six undivided real Ward rows in one real vector space $E$ of functions of $U$. Each two-fermion cofactor has degree at most $D-1$ by Grassmann saturation. The original clovers, centered time differences and orbit averages are independent of $m$ in the bare convention. Consequently $r=\dim E\le (D+1)+6D=7D+1$. Equip $E$ with $\|f\|_1=\int |f|\,d\mu$, identifying zero functions. Continuity of the rows and full support of $\mu$ then give pointwise identities on link space.

In a fixed basis choose $r$ unit vectors $f_1,\ldots,f_r$ maximizing the absolute determinant of their coefficient columns. Their determinant is nonzero by compactness and the existence of a basis. Replacing one by any unit vector and using Cramer's rule bounds each of its coefficients in this maximizing basis by one. Define a new probability density relative to $\mu$ by $h=(1/r)\sum_{j\;{\rm basis}} |f_j|$. For every linear combination of the original rows, including differences of two masses, derivatives and any cancellation between currents,
$$
 |f(U)|\le r h(U)\|f\|_1,\qquad
 \mathbb E_{h\mu}[(f/h)^2]\le r\|f\|_1^2 .                                 \tag{3}
$$
The leading mass coefficient of the charge-normalized Pfaffian is the constant one. Applying (3) to that coefficient gives $h(U)\ge 1/r$ everywhere. The proposal uses absolute values only for its density, and returns the original oriented row divided by $h$. Its mean is the signed integral in pure Wilson units.

Let $K(U,V)$ be the exchange-symmetrized undivided physical numerator, denominator, or any linear combination of their coefficients across masses. Each slice in either argument belongs to $E$. Its total variation here is $\|K\|_1=\iint |K(U,V)|d\mu(U)d\mu(V)$. Apply (3) in $U$ at fixed $V$, then in $V$ at each point of the remaining $U$ integral. This yields the full signed-pair bound
$$
 |K(U,V)|\le r^2h(U)h(V)\|K\|_1 .                                         \tag{4}
$$
The absolute value in $\|K\|_1$ is taken *after* forming the determinant contrast. Neither Pfaffian signs nor cancellations between its two products have been omitted.

Draw two independent groups of $n$ independent fields each from $h\mu$. Average $K(U_i,V_j)/(h(U_i)h(V_j))$ over all $n^2$ cross-group pairs. For the Ward determinants this needs only the two sets of single-history row means. Call the weighted pair reading $Y$ and its expectation $\theta$. Its two conditional means have second moments at most $r\|K\|_1^2$ by (3), since the integrated one-history slice has $L^1$ norm at most $\|K\|_1$. The pair has second moment at most $r^2\|K\|_1^2$ by (4). Covariances vanish between pairs sharing no index. Those sharing exactly one index have covariance equal to the corresponding conditional-mean variance. Thus the estimator is unbiased and
$$
 \operatorname{Var}\left(\frac{1}{n^2}
   \sum_{i,j\;{\rm cross\ group\ pairs}} Y(U_i,V_j)\right)
 \le \frac{r^2+2r(n-1)}{n^2}\|K\|_1^2
       -\frac{2n-1}{n^2}\theta^2 .                                        \tag{5}
$$
This gives a field count linear in $r$ at fixed accuracy relative to the true total variation. A relative bound in units of the **signed mean** also needs control of $|\theta|/\|K\|_1$. Normalizing a Ward ratio uses the same proposal in numerator and denominator and requires its original nonzero denominator.

**Finite construction and selection cost.** Equations (1)–(5) use exact maximizers. A certified determinant within a factor $1+\epsilon$ of its maximum replaces $D+1$ or $r$ in the corresponding domination inequality by $(1+\epsilon)(D+1)$ or $(1+\epsilon)r$. In (4) the adjusted factor occurs once per history. In (5) the pair second moment uses the square of the adjusted factor and each conditional second moment uses its first power. Such a choice can be obtained by finite approximation for each prescribed cutoff. For (1), the physical mass interval is compact and $L(m)$ admits certified uniform positive lower bounds at fixed cutoff, for example from the flat thermal field and a product link ball. For (3), identify an independent real basis of the mass coefficients using their Haar Gram matrix. They are finite polynomials in real quaternion coordinates with rational or algebraic coefficients in the bare convention. The exact single-link Haar moments determine this matrix, and positive Wilson density preserves its null space. Parameterize each candidate column by a Euclidean unit direction divided by its $L^1$ norm. These norms have a strictly positive minimum on the compact sphere. Refining a finite net with certified lower and upper integral bounds and the coefficient norm Lipschitz bound certifies a positive lower bound and then a relative determinant gap. No volume-independent cost for finding these columns is claimed.

In detail, for a certified $|f|\le B$ and $J$ binomial trials with success probability $(1+f/B)/2$, let $X$ count successes. The positive polynomial $B\,\mathbb E|2X/J-1|$ lies between $|f|$ and $|f|+B/\sqrt J$ by Jensen and the binomial variance. The [Wilson polynomial and Haar cubature](running_stiffness_ward_cubature.md) encloses its integral, including the pure Wilson normalizer. Finite nets can be taken with rational or real algebraic coordinates. The ordinary polynomial, determinant and norm bounds are uniformly continuous on these compact domains. Exhaustive refinement terminates for every positive tolerance. The cost of this preprocessing can be very large.

One can sample the exact mixture by selecting a basis index uniformly and accepting a pure Wilson proposal with probability $|f_j|/B_j$ for any known bound $B_j\ge\sup|f_j|$. An unnormalized representative of that basis direction suffices for this acceptance. Evaluating $h$ for reweighting uses the individual integrals of the absolute columns. A fully specified alternative fixes rational positive approximations to these integrals within factors $1+\epsilon$ on both sides, forms the corresponding unnormalized sum, and draws from that sum by rejection. Its normalized density differs from the exact equal mixture by factors at most $(1+\epsilon)^2$. Using the unnormalized sum in both histories changes all mean determinants by the same positive factor and preserves their signs and ratio. These constructions do not provide fast independent draws at physical volume.

At one fixed trial mass the [absolute pair estimate](ward_absolute_pair_rank.md) bounds the second moment by four in total-variation units and gives a signed estimator using only one-history integrals for preprocessing.

[Exact finite replay](check_joint_mass_proposal.py). Distinct internal OpenAI Codex reviewer `transfer_review` checked the extremal-basis construction, both conditional variance bounds, weighted mass interpolation and the absolute-polynomial quadrature.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/fbbc584be2d1fafa08311858cb1c562321fceddb
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Smokestack.lean#L22-L29
