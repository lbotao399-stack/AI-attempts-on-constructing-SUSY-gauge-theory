# A local Ward prescription for coincident Wick sources

Here we fix the SUSY **and** translation current contacts for the hierarchy in [Coincident products](wick_products.md). The result covers one designated current against any list of the indicated Wick labels on a joint test. It includes a compact-lattice implementation. One obtains a rigid covariance identity at every list length and a local identity even when some or all of the supports overlap. We distinguish varying a renormalized label from varying the polynomial and then keeping its old unvaried subtraction.

The input is the actual Gaussian limit in [Fields](higgs_fields.md) and the independent microscopic action and equation comparisons in [Higgs Ward](higgs_ward.md). Work first at fixed $q$ on the regular cone or at zero. All calculations are in the retained physical fields. Use no inverse powers of the masses in the kernels. This permits the final averaging over $q$ and also the single-orbit case.

## 1. The identities and what gets varied

Write $\mathcal T_q(A_1,\ldots,A_v)$ for the numerical ordered distribution of Wick products constructed in Coincident products, with unit empty coefficient. Take jets of the **physical** slots, including covariant tensor contractions. At a single vertex replace one slot by its transformation in [Higgs Ward (1)–(3)](higgs_ward.md#1-domain-and-table) in continuum units, acting on the full profile **inside** any derivatives of that slot. Wick-order the resulting label with the changed slot. $q$ and its functions are inert. The hit on a product is the graded sum of these operations. We use
$$
 \begin{array}{c|c|c|c}
  \text{operation}&\text{profile}& J_\mu &\text{dimension increase }b\\\hline
  Q&\zeta^\alpha&j_{\mu,\alpha}\text{ in Charges (7)}&1/2\\
  P&T^\nu&\mathcal T_{\mu\nu}\text{ in Higgs Ward (7)}&1 .
 \end{array}
$$
Take components one at a time and denote the profile by $\omega$. A slot of dimension $d_i$ replaced by a term multiplying $\partial^\alpha\omega$ has assigned dimension $d_i+b-|\alpha|$, by the expressions for these transformations. Include the indicated dimension of any undifferentiated background multiplying a lower order slot. The current is given dimension $3+b$ across its summands. The rule is compatible with derivative slots by Leibniz expansion.

**Result.** With the deterministic contact correction of sections 3–5 there is a current insertion $\widehat{\mathcal T}_q(J_\mu(y),A_1,\ldots,A_v)$ with the usual separated values, satisfying
$$
 \boxed{\qquad
       \widehat{\mathcal T}_q\left(\int(\partial_\mu\omega)J_\mu,
                                  A_1,\ldots,A_v\right)
          +\mathcal T_q\big(\delta_\omega(A_1,\ldots,A_v)\big)=0 .
          \qquad}                                                      \tag{1}
$$
All test variables on the right, including derivatives of the profile, are kept in their original places. The identity extends by linearity and continuity to joint smooth tests, using diagonal restriction and differentiation in the current argument for its contact with a slot. Supersymmetry polarizations are independent commuting coefficients with exterior signs for odd fields and variations. Additional labels can themselves be composites such as the unmarked Wick current. The statement distinguishes the **designated** insertion. It is not a simultaneous choice of every permutation of a set of several independently protected current insertions.

For a constant profile the second term in (1) vanishes **on its own**. This is immediate even at collisions. Consider a fixed pairing of all external Gaussian legs in different vertices. In the hit expansion, group the two possible hits on the ends of each edge. Their sum vanishes as a single contraction distribution by free covariance invariance. The weights assigned to the two readings of the marked edge coincide. By the multilinearity and limit property in [Products section 4](wick_products.md#4-induction-including-proper-subcollisions) the whole extended graph cancels as well. In the SUSY identity the two endpoints before a hit have opposite statistics, with the sign of the second term fixed by moving the variation past the first. The local Wick rule excludes a pair within a single label in both readings. This proof uses full two-point distributions and all the equation contacts, including (5) of Charges. An off-origin identity alone would not suffice.

## 2. The elementary current kernel and the one possible obstruction

Keep the other paired legs fixed with graph $G$ on the $v$ external vertices. There are two remaining specified legs $i,j$ at vertices $a,b'$ respectively, which can coincide. We use $b'$ for a vertex, distinct from the dimension increase $b$. Retain orientations, indices and signs of the indicated contractions. Let $L_\mu(y;x_a,x_{b'})$ be the two-leg pairing of $J_\mu(y)$ onto these slots, including both assignments of the current legs. When the external variables are independent this is a tensor product in the two relative coordinates. With $a\ne b'$ the elementary Ward identity reads
$$
   L_\mu(\partial_\mu\omega)
        +\sum_\alpha (\partial^\alpha\omega)(x_a)K_{i,\alpha}
        +\sum_\alpha (\partial^\alpha\omega)(x_{b'})K_{j,\alpha}=0.     \tag{2}
$$
Here $K_{i,\alpha}$ pairs the changed slot with $j$, and the other term has the reverse hit, with the full signs as above. This is precisely [Charges (6)](higgs_charges.md#2-a-local-current-including-the-massive-term) or [Higgs Ward (7)](higgs_ward.md#3-the-translation-action-mark-and-its-possible-vacuum-contraction) on two elementary slots, followed by the derivatives defining the slots. Thus it holds as a distribution **also** at $y=x_a$ or $y=x_{b'}$. The root profiles can be chosen in a lifted box, then enlarged in four-space. For $a=b'$ the two legs in the same Wick vertex cannot pair after the hit. In that case the desired right-hand insertions in (2) are absent.

For fixed spectator graph $G$, use the following prescriptions as a first try at (1).

* On the current side apply the numerical construction of Products to the graph on $v+1$ vertices consisting of $G$ and the two new edges in $L$. Sum all current-leg assignments with the original signs.
* On the hit side if $a\ne b'$ add the edge $K_{i,\alpha}$ or $K_{j,\alpha}$ to $G$ and apply the same construction on $v$ vertices. Multiply by the indicated profile jets after this operation. Use zero if $a=b'$.

Off the subspace $y=x_a=x_{b'}$ the sum is zero. If $y$ is separated from both endpoints use (2) away from the endpoints, with the other graph distributions as spectators. If $y$ meets just one endpoint, its connection to that endpoint in the corresponding separated cluster is a **leaf**. By Products section 4 the leaf kernel is unmodified, in an independent relative coordinate $y-x_a$ or $y-x_{b'}$. The other added edge is smooth there. Thus (2) against this smooth kernel and any spectator distribution gives exactly the hit formula on that patch. In detail one may first integrate the leaf variable on a smooth profile. This gives a smooth function of the external positions on the separated patch, where the hit edge to the opposite endpoint also is smooth. Only then apply the other graph distributions. Derivatives with respect to $y$ therefore never differentiate the spectator distributions. When $a=b'$ and $y$ is disjoint, the same conclusion follows by using (2) at separated $y$ and taking the regular values $x_a=x_{b'}$ in the two smooth kernels.

It remains to extend the differentiated identity at a joint collision of $y$ and both its ends. If the current insertions were extended separately by an arbitrary Taylor convention, such a contact could remain even when the global Ward equation holds. The next construction fixes it with local finite counterterms.

## 3. Preparing a current with spectator vertices

The procedure is inductive on the number of external vertices, for each $G,i,j$. A correction at a smaller cluster containing $y$ and both ends is a finite sum of derivatives of deltas on its entire diagonal, with a tensor coefficient on the legs contracted inside it. It treats any uncontracted slots as spectators. Here are the full rules to put it into a larger graph. They also specify precisely how derivatives act through an overlap of several clusters.

For each proper subset $A$ of external vertices containing $a,b'$, use the already computed **new total-diagonal correction** for $G[A]$ and the marked legs. Keep $x_a$ as the common root and take relative derivatives in $y-x_a$ and $x_l-x_a$ for $l\in A\setminus\{a\}$. Act on the joint test and the kernels crossing from $A$ to its complement by the ordinary product rule, before setting the relative coordinates to zero. Edges entirely within $A$ have already been used in that correction. Derivatives landing on a crossing kernel are derivatives of the appropriate endpoint, with the dimension increased by their order. Replace $A$ by the one merged vertex with the remaining open slots. Apply the ordinary product prescription of Products to this smaller graph, including the differentiated crossing edges. This is a well-defined distributional operation. It never evaluates a singular crossing kernel pointwise at zero. Equivalently the open slots at the merged point are one jointly Wick-ordered tensor with the indicated jets.

Add these terms to the ordinary numerical current side of section 2. Use **one** smaller correction at a time since each has already consumed both marked legs. Denote the result by $\bar L_{G,\mu}$. Multiple disjoint ordinary subtractions and all nested ones on the remaining graph are contained in its ordinary product rule. There is no change to the hit side.

On any patch separating the vertices into two nonempty clusters, with $y$ and both endpoints in the first, $\bar L_{G,\mu}$ factors as the already corrected insertion on that first cluster, the ordinary product on the second, and all smooth cross kernels. Indeed (8) of Products gives this for the uncorrected term. A previously corrected subset must lie entirely in the first cluster. When its derivatives are distributed on the full graph they act on the smooth cross factors just as on a smooth multiplier of the test. The ordinary products on the collapsed graphs themselves obey (8), also for the differentiated crossing kernels. Summing these terms gives exactly the correction on the first cluster, including the correction on that cluster as a whole. This argument includes isolated vertices and disconnected induced subgraphs. If either endpoint is separated from $y$, no smaller correction contributes there and the leaf argument applies.

This proves that after preparation the error
$$
       \mathcal E_G(\omega)=\bar L_{G,\mu}(\partial_\mu\omega)
                               +\text{the hit terms of section 2}       \tag{3}
$$
is supported on the **entire** diagonal. We regard (3) as a functional of a joint test $f(y,x_1,\ldots,x_v)$, so that a hit means replacing $\partial^\alpha\omega$ by $\partial_y^\alpha f$ restricted to the corresponding endpoint. The proof is by induction starting with no proper correction. It uses neither an inverse of a derivative on spacetime nor a choice of values of a singular field on a diagonal.


## 4. Finite jet solution at the entire diagonal

Use $t=y-x_a$ and $u=(x_l-x_a)_{l\ne a}$. Translation invariance allows us to work in these relative coordinates. Write
$$
           \omega_J=W_G+d_i+d_j+(3+b)-4v .                              \tag{4}
$$
Here $W_G$ is the sum of the dimensions on its paired legs, and $d_i,d_j$ are those on the marked legs. This is an integer for a nonzero pairing with the current. With fixed $q$, (3) has the form
$$
        \mathcal E_G(f)=
           \sum_{|\alpha|+|\beta|\le \omega_J+1}
                   c_{\alpha\beta}(q)
                       (\partial_t^\alpha\partial_u^\beta f)(0,0).     \tag{5}
$$
When writing the formula with the common position retained, integrate these jets over that position. The assertion includes the empty sum if the upper bound is negative.

Here are details of the degree bound. The current distribution has the estimate (6) of Products with exponent $\omega_J$. Differentiating the test costs one. A hit of profile order $r$ on the two specified ends has edge dimension $d_i+d_j+b-r$ and one fewer vertex, giving exponent $\omega_J+1-r$ before applying that test jet. For a smaller correction of derivative order $j$, let $j_1$ derivatives land on crossing kernels and $j-j_1$ on the external test. In collapsing $y$ and $A$ into one vertex we remove the internal weight $W_{G[A]}+d_i+d_j+3+b$ and $4|A|$ relative dimensions. The remaining graph exponent is therefore $\omega_J-\omega_{J,A}+j_1$, where $\omega_{J,A}$ is (4) on that cluster. Adding $j-j_1$ costs at most $\omega_{J,A}$ in total with the kernel derivatives, since $j\le\omega_{J,A}$ by the previous step. Thus the prepared current has the same bound up to fixed powers of logarithms. This proves the claimed scaling bound on (3).

For completeness, a distribution supported at zero with such a bound depends only on jets through degree $\omega_J+1$. Subtract those Taylor jets with a cutoff equal to one near zero. Restrict the remainder to a ball of radius $\epsilon$ by another smooth cutoff. Its scaled seminorm is $O(\epsilon^{\omega_J+2})$ for $\omega_J+1\ge0$ by Taylor's formula. The distributional estimate times this bound tends to zero, and restricting has not changed the reading. A negative degree bound already gives zero without subtracting. Thus the coefficients in (5) are obtained by testing on compactly cut off monomials $t^\alpha u^\beta/(\alpha!\beta!)$. They are polynomially bounded in $\|q\|$ with constants at the fixed test, by the same estimates and induction.

The crucial property is
$$
                                 c_{0\beta}=0 .                          \tag{6}
$$
Use tests constant in $y$ on a growing neighborhood of the external compact support. The hit terms cancel by the same edge identity as in section 1, with the two equal weights, or are absent for a common vertex. Each smaller correction has bounded diagonal support and sees no profile derivative for large enough neighborhoods. On the distant transition annulus the current term factors into $R_G$ times two smooth cross kernels. For each fixed background every kernel and required spatial derivative there decays at least as $|y|^{-3}$ by the free scalar and spin formulas, with exponential decay on massive lines. A massless tangent field in this calculation is differentiated. Integration against an annular derivative $O(1/R)$ costs $O(R^{-3})$ after the volume factor, even after applying the fixed-order distribution $R_G$ in bounded external positions. The limit of (3) is zero. Since (3) is supported on the entire diagonal, the distant cutoff had no effect on its value after it reached the bounded support. This proves (6) for every remaining external test. Equivalently one can use relative tests constant in $t$ near zero, with the cutoff sent to infinity.

For the new total-diagonal correction choose
$$
     C^J_{G,\mu}(f)=-
        \sum_{\substack{\alpha,\beta\\\alpha_\mu>0}}
             \frac{\alpha_\mu}{|\alpha|}\,
             c_{\alpha\beta}(q)
          (\partial_t^{\alpha-e_\mu}\partial_u^\beta f)(0,0).         \tag{7}
$$
Summing $C^J_{G,\mu}(\partial_{y_\mu} f)$ gives exactly $-\mathcal E_G(f)$, since (6) holds and $\sum_\mu\alpha_\mu=|\alpha|$. This is of order at most $\omega_J$, as required by the induction. Formula (7) uses coefficients of jets acting on tests, with no extra sign for the derivative of a distribution. In homogeneous components in $t$ it is the rotation-equivariant symmetric splitting of one derivative. One can average the two choices of marked endpoint as root, and relabel the slots with their exterior signs. These operations preserve (1). They fix a convention without asserting uniqueness among divergence-free current contacts.

Define the corrected insertion to be $\bar L_{G,\mu}+C^J_{G,\mu}$, then sum the ordered contractions. Every current pairing has its two attached external legs. Every possible hit pairing either changes one end of an edge joining two external vertices or is absent by Wick ordering. These are exactly the terms in (3), with the sign of each ordered contraction. This proves (1) at all lengths. For a graph with no spectator edges and distinct endpoint vertices the numerical current graph is a tree, and (2) already gives zero defect with no correction. The construction therefore keeps the elementary equation contacts established independently on the compact regulator.

## 5. A finite prescription for the extra terms

The preceding construction can be used without evaluating a continuum distribution as a function of an off-cone lattice field. Here are detailed instructions to generate the **numbers** used on each finite box.

1. For each marked graph compute (3) on the finitely many compact monomial tests used in (5), using the discrete $R_{G,a}$ of Products, the first-limit linear field table and the uncorrected lattice representatives of the Wick currents. For the hit terms use the displayed continuum derivative rule on the smooth test with the indicated linear stencils on fields. For example one can evaluate ordinary derivatives of the known smooth test and sample their values. For the previous corrections use the already generated numbers and the collapsed-graph rule of section 3. There is no support or jet identity assumed for this lattice version of (3).
2. Retain the Taylor coefficients so obtained **only** in the range of (7). Use them in (7), increasing the derivative order of any remaining slot that receives a derivative in a larger cluster. Use ordinary nearest-neighbor covariant stencils for those new jets and the declared dimension increase. Apply the Leibniz expansion before discretizing. Test derivatives and diagonal restrictions in a correction can be taken on the original smooth test. These are local jets in the cluster coordinates, with derivatives on the remaining measured fields represented by the specified finite stencils.
3. In each insertion of this rule take its coefficients at the common root value $q_x$ as in [Products section 5](wick_products.md#5-implementation-without-access-to-the-limiting-random-scalar). Use one jointly Wick-ordered tensor of the remaining slots at the collapsed vertex and the same full ordinary product extension on the collapsed graph. Equivalently insert the new tensor in the product of Wick labels, then take its ordinary extension, summing over the choices of contracted slots. The coefficients use the kernels of the internal graph only. They are independent of the open slots and of the test outside that cluster.

To verify convergence, first restrict to the conditional reference at a constant $q$. The numerical test coefficients in step 1 converge to (5) by Products sections 2–4, also along converging backgrounds. By induction this holds with all the previous corrections, and the bounds are polynomial in $q$. Inserting a coefficient in a collapsed graph multiplies a distribution already bounded on the joint test, so no rate relative to a divergent bare kernel is needed. The continuum product rule in step 2 is exactly the one used in section 3. The Wick implementation of step 3 follows from the induced-graph argument of Products. Additional constants from the zero modes vanish by the same polynomial bounds. At each fixed box the off-cone reference inputs are smooth and polynomially bounded with constants allowed to depend on the box. Thus the additional insertions can be placed on the same finite selection by including the entire generated local coefficients. This realizes (1) by canonical lattice **observables**. They include finite changes of the marked current products. They do not require the unmodified microscopic density to have exact supersymmetry at fixed spacing.

The result distinguishes three operations. A derivative of a complete distribution is defined by duality. A jet of a single field inside a Wick vertex has its assigned extension as a field. A hit of a current on an incident group of vertices has the additional contact (7). Equating the three prescriptions without their contact differences would not give the proof. For constant ghosts, the slotwise algebra on the elementary fields has exactly [Charges (3)–(5)](higgs_charges.md#1-linearized-bv-with-the-background-retained). Its equations against an elementary standalone spinor retain the signed delta since that endpoint is a leaf. On a collision of several composites the specified product extension must also be used on any equation-slot product. No identity with a deleted equation slot on every composite diagonal, or a quantum master equation for every independently marked multicurrent insertion, is inferred.


## 6. A nonzero contact from a massless scalar

Here is a test within this hierarchy, on one real massless tangent scalar in a fixed regular fiber. For example choose the pinned Abelian vacuum in [Selection section 3](higgs_selection.md#3-physical-consequences), where the stabilizer is trivial, and use an orthonormal tangent direction. Write $u_\mu=\partial_\mu R$ and $O=\frac12\sum_\rho :u_\rho^2:$. Its translation-current reading involves just
$$
             J_{\mu\nu}=-:u_\mu u_\nu:+\frac12\delta_{\mu\nu}
                                                      \sum_\rho:u_\rho^2: .
$$
All other fields are independent and have no contractions to this vertex. At $y=r\theta\ne0$ relative to $O$ the one-line kernel and the two-line product are
$$
    K=\frac{c}{r^4}(1-4\theta\theta^T),\qquad
    L=-K K^T+\tfrac12\operatorname{tr}(K K^T)1
         =\frac{c^2}{r^8}(5\cdot1-8\theta\theta^T),\qquad c=\frac1{2\pi^2}.
$$
They follow by differentiating $1/(4\pi^2 r^2)$ and using the two Wick pairings. The divergence of $L$ vanishes away from zero. Yet the degree-four Taylor extension of $L$ on this two-vertex graph need not have zero divergence. There is no external hit pairing since $O$ is the only Wick label.

Use a radial cutoff $\chi(r)$ as in Products. If $T_5$ denotes **the polynomial only** through fifth degree, applying the uncorrected current to $\partial_\mu f$ integrates $L_{\mu\nu}$ against $\partial_\mu f-\chi\partial_\mu T_5 f$. The part $\partial_\mu(f-\chi T_5 f)$ integrates to zero by the divergence and the vanishing inner surface term, bounded by $C r^3 r^{-8}r^6$. Thus the leftover is
$$
 \begin{aligned}
      \mathcal E_\nu(f)
          &=-3c^2\int r^{-5}\chi'(r)
                       \int_{S^3}\theta_\nu T_5 f(r\theta)\,d\theta\,dr\\
          &=-3c^2|S^3|\sum_{j=1,3,5}
             b_j\left(\int r^{j-5}\chi'(r)\,dr\right)
                             \partial_\nu\Delta^{(j-1)/2} f(0),\\
      (b_1,b_3,b_5)&=(1/4,1/48,1/1536).
 \end{aligned}
$$
The Laplacian here is the sum of ordinary second derivatives. For the angular factors the integral of a product of $2k$ coordinates is the sum of pairings divided by $4\cdot6\cdots(2k+2)$ times sphere area, by the radial Gaussian moment formula. In particular for $f(y)=y_\nu|y|^4$ near zero the result is
$$
                             \mathcal E_\nu(f)=\frac{3}{8\pi^2}.
$$
Indeed $\partial_\nu\Delta^2 f(0)=384$ and $\int\chi'=-1$. Even changing the transition radii cannot remove this highest-order jet. The local addition (7) for each symbol proportional to $p_\nu(p^2)^{(j-1)/2}$ is the negative $p_\mu$ derivative of that symbol divided by $j$, using formal derivative variables. Its contraction with $p_\mu$ cancels exactly by Euler homogeneity. [Symbolic checks](check_wick_graph.py) verify these tensors. This example is a contact in an extended current product and is consistent with translation invariance of the vacuum.
