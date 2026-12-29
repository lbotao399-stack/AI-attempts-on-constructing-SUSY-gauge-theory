# Integrating the white fields out of coincident sources

The Gaussian completion of [Off shell (3)](off_shell.md#2-exact-transfer-of-the-whole-weighted-equation) is exact for the conjugate spin sources. For general composite labels it matters **when** the auxiliary integrations are made relative to the contact subtractions. Here we compute the local map from [the strict off-shell source equation](off_shell_sources.md) to physical Wick coefficients, including a nonzero three-source example.

Fix the conditional scalar $q$. Write $\mathcal T_{\rm ext}$ and $\mathcal T_{\rm phys}$ for the extended and physical products from [Coincident products](wick_products.md), respectively, with and without the real and conjugate white columns $\beta$. Use the same cutoff function of the square root of the sum of squared pair distances in every number of variables. A white contraction is $G_b\delta$ or an indicated derivative, and all mixed elementary contractions between $\beta$ and the other fields vanish.

## 1. The map on finite lists

There is a triangular operation $\Pi$ taking each ordered list of extended vertices to a finite sum of lists of physical vertices with test jets on incident diagonals, such that
$$
           \mathcal T_{\rm ext}=\mathcal T_{\rm phys}\circ\Pi,\qquad
                    \Pi\,\iota=1 ,                                    \tag{1}
$$
where $\iota$ includes lists without white slots. The operation is local, given by partitions and internal contractions, and its higher coefficients without any white slot vanish. They are conditional on the same $q$ as the physical product. Perform the final vacuum average only after applying (1). The one-vertex coefficient simply keeps its part of white degree zero in the Wick basis.

Here is the recursion. Temporarily label all slots. Fix a set $A$ of vertices and a graph $G$ of internal contractions on those vertices, **saturating every white slot** there. Other slots need not be paired. We will specify a local functional $L_G$ of relative test positions at one point and a rule for the remaining open physical slots. For a singleton without white fields it is the identity. A singleton containing white fields cannot have an eligible graph. For larger sets take the numerical extended graph $R^{\rm ext}_G$ from (4)–(5) of Products. Define
$$
      L_G = R^{\rm ext}_G-
          \sum_{\substack{\mathcal P\ \text{proper admissible partition}\\
                            \text{of the vertices}}}
             R^{\rm phys}_{G/\mathcal P}\!
                 \left[\prod_{A'\in\mathcal P} L_{G[A']}\right].        \tag{2}
$$
A proper partition has more than one block. Admissible means that the ends of each white edge are in the same block. The residual graph keeps precisely the edges between blocks. In (2) each local functional is applied by the following rule.

* Choose a root in its block. Act on the joint test by its prescribed relative derivatives, distributing these derivatives also onto each crossing kernel at the differentiated endpoint by Leibniz. Set the block positions equal. As before one may average full local functionals over choices of root.
* A derivative on a crossing edge means **make the corresponding jet a field slot** in the physical product with dimension increased by this order. Apply the full physical prescription on the residual graph with these changed entries. In particular this is not an instruction to evaluate a raw kernel at two equal positions.

To obtain $\Pi$ on arbitrary input lists take all admissible partitions including the single whole block, and all internal partial pairings on each block which saturate its white slots. Apply the functionals $L$ to the tests and to the remaining open physical slots by that same derivative rule. At each merged vertex Wick-order all its remaining slots jointly. Carry the sign of the internal contraction and remaining order. Numerical outputs are retained as unit labels with their test integrals. There is no sum over a choice of an additional time ordering.

## 2. Proof of locality and order

We claim $L_G$ is supported on the full diagonal of its vertex set and has relative derivative order at most
$$
                       \omega_G=W_G-4(|V_G|-1).                       \tag{3}
$$
A negative bound means zero. For one vertex the claim is immediate. For a larger set work on a patch split into nonempty separated subsets. If a white edge crosses them, the left numerical graph is zero on this patch by [Products (8)](wick_products.md#4-induction-including-proper-subcollisions) because the white kernel is supported at equality. Every proper partition term is zero there too, by the required block containing that edge. Otherwise the extended graph factorizes into the two smaller graphs times smooth crossing kernels. Expand each smaller graph by the induction identity (2) including its own total-diagonal term. Their product contains precisely the partitions refining the two subsets. Each derivative on a smooth cross factor agrees by Leibniz with the collapsed-graph operation in section 1. The residual physical products themselves factor on this patch. These are all the terms in the sum of (2) with possible support there, so the difference vanishes. This proves the support claim off the entire diagonal, including on all proper coincidences.

The degree estimate follows from (6) of Products. For a proper partition the sum of the degrees (3) of its internal graphs plus the ordinary residual graph degree is exactly $\omega_G$. A derivative reaching an open slot increases the assigned residual degree by its order. A derivative reaching the test costs the same power of the radius. Thus the bound with exponent $\omega_G$ and at most powers of a logarithm holds throughout (2). Testing against a compactly cut off Taylor remainder as in [Current contacts section 4](wick_ward.md#4-finite-jet-solution-at-the-entire-diagonal) proves (3). The jet coefficients can be computed by applying (2) to cut off monomials through degree $\omega_G$. All are continuous along the allowed backgrounds with polynomial bounds. This uses the same properties of the ordinary products. They can also be approximated by their lattice sums on the same monomial tests as in section 5 of Current contacts.

When there are no white slots the all-singleton partition already gives the whole graph. Every other proper term vanishes by induction. Thus the vanishing assertion for higher purely physical coefficients holds. For a tensor of all the original slots take its expectation by pairing all remaining physical fields after $\Pi$. Within each merged vertex the Wick order rules out additional internal contractions. For any complete pairing of the original word the edge choices on a given block must therefore be exactly the induced graph. This reconstructs the sum (2) plus $L_G$, with the same graded order, once per partition. It proves (1). In particular neither a new vacuum normalization nor a division by a conditional spin coefficient is introduced by this procedure.

## 3. First contacts and a three-vertex test

For a single white edge between two vertices with no other edge between them the coefficient in (2) is that delta with its indices and derivatives. With another edge between the same vertices it vanishes. Indeed the two-vertex product is supported at zero, and for this multiple-edge graph (5) of Products subtracts the entire Taylor jet through its possible contact order. A derivative on a white edge is included in the assigned weight and the same argument applies. Thus the quadratic contact obtained on integrating $(T\beta)$ twice is $T G_b T^T\delta$ with the remaining physical slots jointly Wick ordered. With just $-\theta^T T\beta$ as linear exponent source for $\beta$ the ordinary Gaussian generates the factor $\exp(\theta^T T G_b T^T\theta/2)$ directly. Pure pairings have no higher connected white graph for these linear sources.

With three sources there can be an extra contact even with just **one** white contraction. In the selected $U(1)$ vacuum of [Selection](higgs_selection.md), use a normalized white real adjoint component $B$ and one real massless tangent derivative $u=\partial_1 R$. Take
$$
                :B u:(x_1),\qquad :B u:(x_2),\qquad
                                     \tfrac12:u^2:(x_3).
$$
The two assignments at $x_3$ cancel its factor $1/2$. In relative coordinates $y=x_2-x_1$, $z=x_3-x_1$ the graph is the extension of
$$
                    \delta(y)\,K(z)K(z-y),\qquad
        K(z)=\frac{1-4\theta_1^2}{2\pi^2 |z|^4},\quad
                                    \theta=z/|z|\quad(z\ne0).
$$
The off-origin formula suffices here. Every proper two-vertex induced subgraph has one edge, hence has no counterterm. The graph has overall degree four. On $y=0$ the full cutoff is $\chi(\sqrt2\,|z|)$, since there are two equal nonzero pair distances. The operation merging $x_1,x_2$ first uses the ordinary two-vertex graph of $K^2$ with cutoff $\chi(|z|)$. Their difference is a finite contact on $y=z=0$,
$$
        L_G(f)=\int_{\mathbb R^4} K(z)^2
               [\chi(|z|)-\chi(\sqrt2\,|z|)]\,T_4 f(0,z)\,d^4z,        \tag{4}
$$
where $T_4 f$ is the polynomial through total degree four at both coordinates zero. To see this rigorously, apply (5) of Products on the full graph and restrict first to shells separated from the total diagonal. The white edge is a leaf on its two-vertex cluster, so it sets $y=0$ there. The subtracted remainder is integrable down to zero, as in (9) of Products. The two-vertex graph has the same reasoning. Their difference gives (4). No product of undefined coincident values is used.

Take a test equal to $|z|^4$ near zero. The average of $(1-4\theta_1^2)^2$ on the unit sphere is one. The radial integral of the cutoff difference with $dr/r$ is $\log\sqrt2$ by rescaling, independently of the chosen transition profile. Therefore
$$
                             \boxed{\, L_G(f)=\frac{\log 2}{4\pi^2}. \,}      \tag{5}
$$
This is a genuine contact of the declared pair-distance scheme. A different coherent choice of higher contacts can move it. Dropping white fields after the leading pair contraction while keeping both Taylor schemes fixed would miss it.


## 4. Relation of the two ghost descriptions

Let $\mathcal Q$ be the rigid spin operation on extended lists before evaluation, as in [Strict sources (4)](off_shell_sources.md#3-global-ghost-equation-for-the-full-formal-source), and $r_\partial$ the total jet derivative. Write $Q_{\rm red}=\Pi\mathcal Q\iota$. This operation on physical lists alone is just the on-shell slotwise variation. Indeed the extra term on a spin slot introduces a **single** white field or derivative, so no saturation is possible. On two successive operations the exact identity is
$$
           Q_{\rm red}^2=-v\cdot r_\partial
                        -\Pi\mathcal Q(1-\iota\Pi)\mathcal Q\iota .      \tag{6}
$$
Insert $1=\iota\Pi+(1-\iota\Pi)$ between the two rigid operations and use $\Pi\iota=1$. The rightmost correction on an elementary spin slot is $T G_b T^T E$, precisely the open equation term. On larger lists the two operations hitting distinct slots cancel in the graded square. When two hits are **independently marked** before polarization one should retain their separate ordered contributions, including the white contacts of sections 1–3. Equation (6) explains why deleting the auxiliary coordinate from the strict source vector field and declaring its physical part nilpotent would be incorrect. One may keep the strict equation and apply (1) to its readings, or keep the open spinor equation with the induced contacts.

The global rigid Ward identity also gives $\mathcal T_{\rm phys}\Pi\mathcal Q=0$ on the full extended list algebra. This includes lists with white entries, since it is exactly the identity for $\mathcal T_{\rm ext}$. It does not require $\Pi$ to intertwine the uncorrected off-shell and on-shell vector fields. In particular the useful operation for a general source is the local contact map, not a pointwise average of the logarithm of the source density.
