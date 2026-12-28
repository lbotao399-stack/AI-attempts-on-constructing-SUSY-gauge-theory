# Rigid ghosts on the reconstructed physical source and state spaces

The following results are **conditional on the cited SU(2) reconstruction and its November hypotheses**. In particular they do not assume a continuum limit of the raw vector (12) in [the microscopic calculation](bv.md). They answer what BV gives when applied to the enclosing charges of this particular nonperturbative construction.

## 1. Source master action from the actual contact coefficients

Use the selected zero-vacuum-energy four-space functional of the original massless overlap trajectory, periodic links, four antiperiodic spin axes, trivial center background, original saturation and common division. Take the cutoff limit at fixed period before the selected period limit. Retain the joint tests, local polynomial labels and numerical contacts in [Outer, sections 1–4](../overlap_full_action_outer_dec26.md) and [Ward, equations (1)–(5)](../overlap_full_action_ward_dec26.md). Internal collisions are allowed. Every fixed exterior used for detection has the stated margins and the observation restrictions of those notes. A plateau here encloses the active inputs. It cannot recover a local profile with an independent nonzero derivative at a collision.

Write $R_X$ for Ward (1), including its profile derivatives, order and multiplicity rule. For a finite graded word form
$$
 r_X(F_I)=\sum_{\varnothing\ne A\subset I}
       \epsilon(A,I\setminus A)\, R_X(F_A)\odot F_{I\setminus A}.              \tag{1}
$$
Here $\odot$ is the graded symmetric list operation, **before** evaluation by the completed product $T$. The rule acts on the joint test by normal restriction with derivatives as in Ward. A numerical output is stored as an even unit label, with its value integrated and zero on every later incident operation. This distinguishes a scalar contact from an omitted output. Work first on decomposable tests with formal parameters of the parity of their inputs, then polarize and extend to smooth joint tests by the given distributional estimates. Equivalently use the finite jets of those tests on each incident diagonal. All products and equations below are coefficientwise in list length.

**Proposition.** The Taylor coefficients (1) define a classical BV master action on formal physical sources with four global supersymmetry ghosts. The action includes every higher contact in that prescription.

**Proof.** Use the unshuffle coproduct of finite lists, retaining the unit as a letter as just described. (1) is a coderivation. In each split an incident subset has to lie entirely on one output side, and the signs are exactly the Koszul signs of these two alternatives. For a commutator the contributions on disjoint subsets cancel. For intersecting subsets the outer operation sees the merged inner label. This gives the nested sum of Ward (5) with the inner numerical outputs excluded. Thus, writing $r_p=-D$ in the test convention of Ward (2),
$$
 \{r_{q_\alpha},r_{\bar q_{\dot\beta}}\}=a t^\nu_{\alpha\dot\beta}r_{p_\nu},
 \quad \{r_q,r_q\}=\{r_{\bar q},r_{\bar q}\}=0,\quad
 [r_p,r_X]=0, \qquad t^\nu=(\gamma_\nu C^{-1})_{+\,-},\quad a>0 .              \tag{2}
$$
The last subscript denotes the full two-by-two Weyl block. Translation commutation follows from Ward section 3 and the same local detection of section 1, or from common translation of each restriction. The equations hold on detected outputs with their numerical components. Operations involving the added formal unit have zero incident coefficient. In particular the list statement has not identified an arbitrary null microscopic word with zero at every intermediate step.

On the dual formal function algebra use the contragredient derivations
$L_X F=-(-1)^{|X||F|}F\circ r_X$. The minus and graded transpose give $[L_X,L_Y\}=L_{[X,Y\}}$. Let $x^\alpha,y^{\dot\beta}$ be commuting independent Weyl ghosts and $\tau^\nu$ odd. Use
$$
 d=x^\alpha L_{q_\alpha}+y^{\dot\beta}L_{\bar q_{\dot\beta}}
        +\tau^\nu L_{p_\nu}
        -a\,x^\alpha t^\nu_{\alpha\dot\beta}y^{\dot\beta}\partial^L_{\tau^\nu}.
                                                                            \tag{3}
$$
The $xy$ term cancels precisely once in $d^2$ by (2). No quotient by the pure-spinor relations $x^\alpha y^{\dot\beta}=0$ is taken. The sign in (3) uses the physical normalization and $r_p=-D$. In [the finite table](bv.md) instead the bare square contains $-2vP$. Equating the two ghost normalizations before current matching would change this sign or its factor.

Let $Z$ be the formal Taylor functional of $\omega(T(F_I))$ with $Z(0)=1$. For the empty exterior the vanishing of the outer surfaces of [Outer (4)](../overlap_full_action_outer_dec26.md) and translation invariance give $Z\circ r_X=0$. Thus $d\log Z=0$. With $j^i$ ranging over source and rigid ghost coordinates, define
$$
 S_{\rm src}=\log Z+\sum_i(-1)^{p_i}j_i^*\,d j^i,\qquad
                         (S_{\rm src},S_{\rm src})=0.                         \tag{4}
$$
This is the cotangent identity [BV (2)](bv.md#1-conventions-density-and-gauge-sector) applied to the preceding differential. To interpret an infinite index, pair a tangent output with one test covector. At any input order the bracket uses one insertion of a prescribed finite-order contact into another, exactly the composition of Ward (5). No functional trace is taken. This proves the proposition. $\square$

The contact coefficients of (4) can be recovered by differentiating once in the output antifield, once in the ghost and in the corresponding source slots. The unit pairing recovers the scalar part. A power-series change of contact coordinates with invertible linear term transports the vector field by the chain rule and the antifield by the inverse transpose, including the ghost terms. It preserves (4). A transformation that changes a fixed one-letter normalization still requires independent matching. A BV Laplacian on infinitely many local source coordinates would require a regulated supertrace. Equation (4) is a classical master equation of **quantum correlations**. It neither defines that trace nor proves a quantum master equation for the microscopic action.

## 2. State complex and a bounded contraction

Use [Cone (2)–(5)](../overlap_full_action_cone_dec26.md) with its reflection and domain hypotheses on the *same* product space. The Hilbert adjoints are $Q_\alpha^*=-\mathsf S_{\alpha\dot\beta}\bar Q_{\dot\beta}$ in that note, and
$$
 \{Q_\alpha,Q_\beta^*\}=a(\delta_{\alpha\beta}H+
                         \sigma^k_{\alpha\beta}P_k),\quad
 \{Q_\alpha,Q_\beta\}=\{Q_\alpha^*,Q_\beta^*\}=0,\qquad H\ge|\mathbf P| .
$$
The closed rows commute with bounded functions of $H$ and with spatial translations. They preserve $\mathcal D_\infty=\bigcap D(H^j)$ and obey the $H^{1/2}$ bounds there. Use $P_0=H$, $\sigma^0=I$. With the barred ghost changed to the adjoint basis, put on states
$$
 D=x^\alpha Q_\alpha+y^\beta Q_\beta^*+\tau^\mu P_\mu
              -a x^\alpha \sigma^\mu_{\alpha\beta} y^\beta\partial^L_{\tau^\mu}.
                                                                            \tag{5}
$$
Use graded tensor multiplication, so each odd charge anticommutes with the odd ghosts and their derivatives. Each cochain space of fixed total ghost number has a finite-dimensional ghost factor. Equation (5) squares to zero on the invariant smooth domain. This action on **states** is different from the contragredient action on source functions.

Let $\Pi$ denote the zero-energy projection. Use the closures in each degree, equivalently the maximal direct-integral domains over energy. Indeed on bounded energy cuts all rows are bounded by Cone (5), (5) is decomposable, and truncating energy converges in the graph norm of the maximal operator. The maximal domains form a complex, since the finite-energy square is zero and closedness passes to the truncated pairs $(D\psi,0)$. The following identity provides the homotopy:
$$
 \{D,\partial^L_{\tau^0}\}=H,\quad
 T_\delta=\partial^L_{\tau^0}\,H^{-1}\mathbf1_{[\delta,\infty)}(H),\quad
 \{D,T_\delta\}=\mathbf1_{[\delta,\infty)}(H),\qquad
                  \|T_\delta\|\le1/\delta .                                 \tag{6}
$$
Give the ordered exterior monomials norm one and an orthonormal basis in the commuting variables. The last domain assertion in (6) follows first on bounded energy cuts and then by graph closure. In particular
$$
 H^\bullet_{\rm red}(\mathcal H,D)
  =\ker H\ \otimes\
      H^\bullet\!\left(\mathbb C[x_1,x_2,y_1,y_2]\otimes\Lambda(\theta_{ij}),
                    \ \delta\theta_{ij}=x_i y_j\right).                       \tag{7}
$$
Here reduced means modulo the closure of the image in Hilbert norm. Indeed $(1-\Pi)\psi$ for a cycle is the limit of $D T_\delta\psi$. On $\ker H$, the cone and (5) of Cone kill every spatial momentum and charge. The matrices $I,\sigma^1,\sigma^2,\sigma^3$ are a basis and $a\ne0$, giving the invertible change of the four translation ghosts in (7). The ghost boundary spaces on this summand are closed at each degree. Projection is a chain map, proving both directions. No mass gap is needed. If a positive threshold above zero on this very space is available, (6) contracts the entire positive-energy space at once and "reduced" can be dropped. The assertion is not a classification of supersymmetric local observables.

## 3. All ghost degrees on a vacuum

In (7) give $\theta_{ij}$ bidegree one in $x_i$ and one in $y_j$, and ghost number one to each of $x,y,\theta$. The following table gives the Hilbert series per vacuum vector, **by total ghost number** $t$.

| translation exterior degree | series | representatives |
|---:|---|---|
| 0 | $2/(1-t)^2-1$ | pure $x$ and pure $y$ monomials, one common constant |
| 1 | $4t^2/(1-t)^2+t^3$ | row or column syzygies with pure coefficients, and one mixed class |
| 2 | $2t^4/(1-t)^2$ | two row syzygies multiplied, or two column syzygies multiplied |
| 3, 4 | $0$ | none |

The row syzygies are $r_i=y_2\theta_{i1}-y_1\theta_{i2}$ with arbitrary $y$ monomials, and columns $c_j=x_2\theta_{1j}-x_1\theta_{2j}$ with arbitrary $x$ monomials. The extra class may be taken as $x_2 r_1$. In degree two the products are $r_1 r_2$ with $y$ monomials and $c_1 c_2$ with $x$ monomials.

**Proof.** Fix nonnegative weights $(u_1,u_2;v_1,v_2)$. A basis is given by the subsets of the four edges $ij$ of a two-by-two grid whose incidence counts are at most $u_i,v_j$. The unused weights are exactly the exponents of the commuting monomial. The differential removes one edge with its exterior sign. This is the augmented simplicial complex of allowed subsets, with the empty set in exterior degree zero. Delete vertices of weight zero and put an incompatibility edge between two remaining grid entries if they share a weight-one endpoint. Allowed subsets are independent sets of this incompatibility graph.

* No grid entries leaves the empty set. One entry or any isolated vertex of the incompatibility graph gives a cone and no homology.
* A single active row with both columns active gives two isolated points in the **simplicial complex** exactly when its weight is one. This gives $r_i$ and its pure multiples. Exchange rows and columns for $c_j$.
* With all four entries active the incompatibility graph is a subgraph of the four-cycle. Without an isolated vertex it is either two disjoint edges, a three-edge path or the cycle. Two disjoint edges give an independent-set complex which is a square, giving the indicated products. The three-edge path has a contractible independent-set complex (another path). The cycle gives two disconnected segments. It occurs precisely at four weights one and yields $x_2 r_1$.

Counting the displayed representatives proves the table. This also explains why setting $x_i y_j=0$ in the polynomial algebra and deleting the translation ghosts loses cohomology.

## 4. An exact quantum equation on finite spectral modules

There is a finite sense in which there is also a quantum master equation. Resolve the commuting translations jointly. On each bounded energy cut the bounded supercharges commute with all spectral projections, by the cited strong commutation. For a separable cyclic graded subspace invariant under these operators, disintegrate over the joint spectrum. In almost every fiber the relations hold with numerical $p_\mu$. The graded cyclic span of a homogeneous vector under the two charges and their adjoints is finite dimensional. Order the four generators and anticommute them into order. Each can occur at most once, so the dimension is at most sixteen. The span is invariant under adjoints too. This argument uses an almost-everywhere representation, without normalizable momentum eigenvectors in the original Hilbert space.

On any such module $V_p$, take the linear vector field on ket coordinates associated to (5), with its ghost part. For definiteness use the contragredient derivations on the coordinate algebra as in (3), now with $Q,Q^*,P_\mu$ and $\sigma^\mu$. The lift $H_1$ of [BV (2)](bv.md#1-conventions-density-and-gauge-sector) satisfies
$$
                         \tfrac12(H_1,H_1)+\Delta H_1=0 .                     \tag{8}
$$
Indeed the square vanishes by (5). The odd matrices have zero supertrace, and the ghost component has no diagonal derivative. At $p=0$ translations vanish. At positive energy at least one real combination $Q_\alpha+Q_\alpha^*$ squares to a strictly positive scalar on the module since the spin trace is $2a p_0$. It identifies the two parities, so the supertrace of $p_\mu I$ is zero. This proves the divergence assertion. There is no infinite product of these BV volumes in (8). This finite statement and the bounded contraction (6) concern the reconstructed charge representation, with physical correlations entering through the cited input. They do not give the local renormalized trace needed for a continuum microscopic QME.
