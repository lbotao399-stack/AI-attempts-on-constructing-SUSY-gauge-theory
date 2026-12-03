# Center integration for the two physical Wilson clovers

Wilson–Majorana B08.3.3, [Issue 15][issue], Li Botao with OpenAI Codex. Input [PR 298 at 165abd75][input]. On the periodic gauge torus of side $N=3t\ge36$, keep spatially periodic and temporally antiperiodic gluinos, the probe $\chi(0)$, the two original traces and the centered sinks at $t-1,t+1$. The assessed interval starts at $m=-1/2592$. PR 292 also studies $m=-1/2$ on a wider auxiliary interval. The following identities hold at both masses, including fields where the oriented Majorana cofactor must be evaluated as a minor. The coupling for the endpoint test is $\beta=4\log N$. [Ledger, common interval][ledger] · [Auxiliary endpoint][aux]

The November QCD lemma `push` transports a marked Grassmann insertion assuming an invertible eliminated Dirac block. The chiral lemma `paid` retains the transported partition function under its stated test-family and transport hypotheses. Here we integrate a finite subgroup of the original gauge variables by Haar invariance, leaving the adjoint Majorana matrix identical on every summand. [QCD source][qcd] · [Chiral source][su5]

## Which clovers two active links can produce

Freeze all but two links to identity. If the two links hit opposite insertions, precisely one of them can contribute to the sink. A temporal link contributes only to electric curvature. For a spatial link in direction $j$ at time $r$, every magnetic contribution is at $r$. In the electric plane $(0,j)$ the two leaves containing the link at either of its endpoints on slice $r$ traverse it in opposite directions. Their contributions to the clover cancel. At other spatial sites on slice $r$ neither leaf contains that edge. The surviving electric contributions are on slices $r-1,r+1$. Since the two shifted sink slices differ by two, a link producing magnetic curvature there produces zero electric curvature on **both** shifted slices. These statements follow by tracing the four based words in the [original clover, Eq. (4)][clover].

The mixing current $T_0=\gamma_0\chi^E$ contains only the electric term. The supercurrent is $S_0=\gamma_0(\chi^B-\chi^E)$, with $\chi^B$ the magnetic term. Thus the two conditional columns satisfy either $\tau=0$ or $s=-\tau$ pointwise on each such fiber. The relation is fixed by the link location, so also holds after fiber integration. If both links miss one insertion, both columns vanish. Consequently no four strict signs in the [conditional certificate][certificate] can be obtained with a common two-link active set. For three links the curvature obstruction already fails. For the source take direction 1 at $\hat 2$, and put $x=(t+1,0,0,0)$, where $\hat\mu$ denotes the positive unit lattice step. Use direction 1 at $x+\hat 2$ and $x+\hat 0$ with respective link values $U,V$. These last links share no plaquette. At $x$ one obtains exactly
$$
 F_{12}(x)=-\frac{U-U^{-1}}{8},\qquad F_{01}(x)=\frac{V-V^{-1}}{8}.
$$
This tests the two curvature rows. The rank of the integrated spin projections requires the cofactor.

There is a stronger obstruction with arbitrarily many distant active links. Suppose exactly one active link meets the source clover footprint, all other active links avoid its six incident plaquettes, and the remaining active links are disjoint from the source footprint. Freeze the other source-footprint and staple links to center elements. For the selected link in direction $j$ choose the parallel opposite edge displaced by $+\hat\mu$ in each of the three transverse axes $\mu$ to be $-I$, and the remaining frozen links to be $I$. Each flip changes exactly one of the six staples, giving three of each sign. The Wilson density is independent of the selected link. A source leaf missing it vanishes, and a leaf hitting it changes sign under its center flip. The sink is separated, and the entire adjoint cofactor is invariant. Fiber integration therefore gives zero for each full column. This applies also to the three-link example. The [conditional extremal theorem][certificate] excludes a global strict certificate using just these derivative directions.

## An exact calculation on unrestricted exteriors

Expand the source and shifted sink clovers in fundamental plaquette leaves. For a marked pair $p,q$ no plaquette meets edges of both leaves. For $p$ choose any lift of the four edge signs and hold all other links fixed. Write $q_p$ for its fundamental half-trace on this lift and $B_e$ for the sum of the other five incident plaquette half-traces at an edge $e$ of $p$. Changing its four edge signs to $\epsilon_e\in\{-1,1\}$ multiplies the leaf matrix by $z_p=\prod_{e\in\partial p}\epsilon_e$. The Wilson weight on this orbit is proportional to
$$
 \exp\!\left(\beta q_p z_p+
     \beta\sum_{\substack{e\in\partial p\\\mathrm{edges}}}B_e\epsilon_e\right).
$$
The five-plaquette sets for distinct edges are disjoint. Under the product of the four one-edge tilts the mean of $z_p$ is $\prod_{e\in\partial p}\tanh(\beta B_e)$. Reweighting by $1+z_p\tanh(\beta q_p)$ gives the exact conditional mean
$$
 \mathbb E z_p=
 \frac{\tanh(\beta q_p)+\prod_{e\in\partial p}\tanh(\beta B_e)}
      {1+\tanh(\beta q_p)\prod_{e\in\partial p}\tanh(\beta B_e)}.       \tag{1}
$$
For $p,q$ the eight edge signs factor into these two four-edge laws. Multiply the two original lifted matrices by their respective means (1), retain the full cofactor and integrate with the original orbit-summed weight. The result is the original reading term by term. This factorization conditions on the exterior of **eight edge signs**. Conditioning on all adjoint links leaves a further correlation between the two ends. [Full center-replica comparison][replica] · [Previous four-element probe-vertex orbit][vertex]

Suppose the chosen local lift has $q_p\ge c>0$ and $B_e\ge5c$ for its four edges. In each odd tuple at least one $\epsilon_e=-1$. Flipping it increases the exponent by $2\beta(q_p+B_e)\ge12\beta c$. For a specified edge the map is injective into even tuples. Summing over the four edges bounds the odd-to-even weight ratio by $4e^{-12\beta c}$. Consequently, if both leaves satisfy the hypothesis, their conditional parity mean differs from one by at most $16e^{-12\beta c}$. For every exterior, monotonicity of the hyperbolic tangent and $|q_p|\le1$, $|B_e|\le5$ give the following absolute upper bound for the separated pair, including after the remaining center signs are integrated at fixed adjoint links:
$$
 |\mathbb E(z_pz_q)|\le
 \left(\frac{\tanh\beta+\tanh^4(5\beta)}
 {1+\tanh\beta\,\tanh^4(5\beta)}\right)^2 .
$$
Any change of representative contributes only a sign to this conditional estimate.

## The first correction on a complete center orbit

Choose a fundamental lift in which every plaquette half-trace satisfies $q_r\ge c>0$. Vary **all** link signs and let $z_r$ denote the resulting face sign. The conditional weight is the Wilson weight on this entire orbit. The existence of the lift can be tested whenever all $|q_r|\ge c$. Relative to any representative the face signs of its negative half-traces must have positive product on every cube and on the six coordinate two-tori. These conditions say that the binary face cochain is exact, using the six product-circle generators of the second homology of the four-torus. A lift satisfying them has the same positive half-traces as every other such lift.

Put $w=e^{-2\beta c}$. For $80w<1$ write $L=80^9 w^{10}/(1-80w)$ and $U_*=4w^6+L$. At any face $p$, let $e$ range over its four boundary edges and retain the six actual half-traces incident to $e$. Then
$$
 \left|\Pr(z_p=-1)-
       \sum_{\substack{e\in\partial p\\\mathrm{edges}}}
       \exp\!\left(-2\beta\sum_{\substack{r\ni e\\\mathrm{plaquettes}}}q_r\right)
 \right|\le 504w^6 U_*+L.                                            \tag{2}
$$
For a separated clover pair the corresponding signed result is
$$
 \left|\mathbb E(z_p z_q)-1+
     2\sum_{\substack{e\in\partial p\cup\partial q\\\mathrm{edges}}}
       \exp\!\left(-2\beta\sum_{\substack{r\ni e\\\mathrm{plaquettes}}}q_r\right)
 \right|\le 8L+2032w^6 U_* .                                         \tag{3}
$$
All estimates are independent of the bare gluino mass. The original spin, color, spatial sum and orientation factors multiply each term before the remaining orbit integral.

**Proof.** Every attainable set of negative face signs has the same number of link-sign preimages. Draw its dual plaquettes and join faces sharing a dual edge. Each connected component is a closed binary surface by cube parity. To bound a specified component $\Gamma$, remove it. Its local weight divided by the weight without it is $\prod_{r\in\Gamma}e^{-2\beta q_r}$. The resulting face set may be in a twisted sector. For any fixed binary face twist $\eta$, its partition function $Z_\eta$ satisfies $Z_\eta\le Z_0$. Indeed expand each exponential in the link-sign sum as $\cosh(\beta q_r)[1+(-1)^{\eta_r}z_r\tanh(\beta q_r)]$. The link sums kill terms having an odd boundary edge. Each surviving product has nonnegative coefficient before its twist sign, so replacing all twist signs by $+1$ gives the bound. The normalized removal inequality is therefore $\Pr(\Gamma\text{ is a component})\le w^{|\Gamma|}$ for every homology class.

Each dual face has at most twenty neighbors. A rooted plane spanning tree of $k$ faces has at most $4^{k-1}$ shapes, with at most twenty choices per tree edge. There are at most $80^{k-1}$ connected supports through a fixed face. A nonzero homology class uses at least $N^2$ faces, since a nonzero projection onto one coordinate two-torus covers each of its $N^2$ squares modulo two. Every smaller closed surface is a boundary and has an even number of faces, since each three-cube has six. A root face requires a distinct neighbor at each of four edges, so the minimum is six.

Through size eight exactly four surfaces occur, the boundaries of the four cubes containing the root. Here is a geometric proof due to the independent internal reviewer. A connected support with at most eight faces has at most 32 edges. Every simple loop in its edge graph has length less than $N$, so the support lifts to the integer lattice. Along any coordinate direction, each intermediate half-integer slice through its bounding box meets it in a nonempty finite binary one-cycle. Connectedness ensures the intersection is nonempty, and it has at least four edges. Summing slice lengths counts every square twice. The sum of coordinate widths is therefore at most four. A finite plane supports no nonzero two-cycle, so at least three widths are positive. With three active axes the box contains at most two cubes. Its cellular complex is contractible, so the cycle bounds one cube or their union, of area six or ten. With four active axes the box is a unit four-cube. The cycle bounds a selection of its cubic facets. Taking the complement if necessary leaves at most four facets. For $k$ selected facets the area is at least $6k-k(k-1)$ since each pair shares at most one square. At $k=2,3,4$ this exceeds eight. Thus only a single cube can occur. The [independent executable enumeration][check] grows faces from the root by closing the first odd edge; it finds the same four cubes. Size nine is excluded by parity. The total probability of larger rooted components is at most $L$, and $\Pr(z_p=-1)\le U_*$.

A dual cube through $p$ is the set of six primal faces incident to one boundary edge $e$. Removing this elementary component gives an exact bijection with configurations free of defects on the component and its neighbors. Conversely insert it by one link-sign flip. The closed neighborhood has at most $6(1+20)=126$ faces. The probability of the component differs from its six-face weight by at most $126w^6U_*$. The four choices and the larger-component bound give (2). For defects at both $p,q$, the component through $p$ either has size at least ten or is elementary and misses $q$. Removing the latter leaves the defect at $q$ and gives a bound $\Pr(z_p=z_q=-1)\le L+4w^6U_*$. Finally $\mathbb E z_p z_q=1-2\Pr(z_p=-1)-2\Pr(z_q=-1)+4\Pr(z_p=z_q=-1)$ gives (3).

At the first cutoff $N=36$, take $c=3/4$. Then $w=N^{-6}$, so the eight explicit edge terms have individual size at most $N^{-36}$. The error on the right of (3) is less than $N^{-36}/1000$ at $N=36$ and every larger $N$ (the [exact rational check][check] evaluates the largest ratio). This is an additive bound. Integrating over the remaining adjoint fields requires their signed readings on compatible and frustrated orbits and their relative weights. The negative numerator at the physical coupling, including its finite prefix, remains open.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/15
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/165abd75ef967af499a9ee8d538078473f2d9ddf
[ledger]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/milestones/ledger.json#L14293
[aux]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d43738025b4c6b7a4e8691e8e89e557bfacc2a07/n1/research/november_b08_ward_sign_20261202/compact_mass_domain_and_current_positivity.md
[certificate]: fixed_coupling_sign.md
[clover]: ../stage30_20261124/wilson/ward/current_and_ward.md
[check]: verify_local_center.py
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L57-L78
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[replica]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/separated_center_ward_covariance.md
[vertex]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/fixed_probe_ward_center_signs.md
