# How many local fields are there?

This is a count of gauge-invariant polynomials in physical field components and their Taylor coefficients at one point. It includes derivatives, descendants and all tensor components. We keep the field equations as possible insertions. We eliminate elementary auxiliary variables, exclude ghosts and impose no spacetime or flavor projection. Holomorphic mode keeps just the undifferentiated complex scalar generators. None of these counts requires the existence of an interacting continuum limit.

## 1. The input spaces

Take one compact connected simple color group. All representations used must descend to that group. Fix one adjoint Majorana gluino. Optionally take $f$ copies of $R\oplus R^*$ or of a real $R$ as the representation $E$ on chiral multiplets. A pseudoreal $R$ can be used in a pair. The code takes the Dynkin labels of a nontrivial irreducible $R$ in the convention of [Representations](representations.md). The method also works for finite sums and products of Lie algebras, by including all the corresponding characters and projecting to the simultaneous trivial representation.

Apply the radial gauge at the point to any finite jet, with gauge rotation fixed to identity at its center. Two such jets represent the same orbit precisely up to constant color, ignoring gauge terms of higher order than the jet. Indeed the radial parallel transport fixes the gauge explicitly and the residual equation $x\cdot\partial g=0$ kills every positive degree of the residual transformation. At order $j+1$ the potential is now any homogeneous one-form annihilated by $x\cdot$. Its exterior derivative is a closed two-form $B_j$ of degree $j$, with inverse $A_\mu=x^\rho B_{\rho\mu}/(j+2)$. This uses the **linear** exterior derivative on the independent coordinates. Nonlinear terms in the physical curvature become polynomials in lower jets. All gluino and matter Taylor coefficients in this frame are independent.

Put $d_j=\binom{j+3}3$ and $b_j=4d_{j+1}-d_{j+2}$. The latter formula follows because contraction with $x$ maps onto the scalar space of degree $j+2$ by Euler's identity. Write $u=1-2h^\vee/\ell_E$ for matter, $B=1,-1$ for the two blocks $R,R^*$ of a pair and $B=0$ on an unpaired real block. These are formal gradings at zero superpotential. See [Winding](winding.md) and [Flavor BV](flavor_bv.md) for conditions on actual symmetries. The pure gluino grading is lifted to integers for counting before reduction modulo $2h^\vee$.

| Fields at order $j\ge0$ | Number of copies | Color | Weight | $R$ charge | Baryon |
|---|---:|---|---:|---:|---:|
| $B_j$ | $b_j$ | adjoint | $2+j$ | $0$ | $0$ |
| $X_\pm$ | $2d_j$ each | adjoint | $3/2+j$ | $\pm1$ | $0$ |
| $\phi$ in each matter block $U$ | $f d_j$ | $U$ | $1+j$ | $u$ | $B$ |
| $\psi_+$ in that block | $2 f d_j$ | $U$ | $3/2+j$ | $u-1$ | $B$ |

Include the conjugate scalar and $\psi_-$ rows with dual color and reversed charges. Fermions generate an exterior algebra, all other letters a symmetric algebra. In holomorphic mode only the third row at $j=0$ is used. In particular even when $u=0$ holomorphic mode is a separate choice.

For the pure theory the lattice readings and stencils of [Fields (1)–(5)](../overlap_fields_all_dimensions_dec25.md) work with these color coordinates. Project the skew-Hermitian clover in the faithful representation orthogonally onto the embedded algebra, restrict the color contractions to arbitrary invariant tensors and use the real adjoint for all spin slots. The projection commutes with conjugation and is the identity on the differential of a link. The sign sum for weight $w$ kills degrees below $w-3k/2$ in the path signs on $k$ spin slots. At equality each sign occurs once. For the term of lowest link degree (one per curvature) the differences give the corresponding symmetrized derivatives of the independent linear curvatures, and the band projections on the spin tests have identity top degree. More link factors give terms with more curvature inputs at the same total weight. Thus with the latter terms at the end the finite matrix is triangular with diagonal the independent jet evaluations. Restriction to the closed-form spaces has a right inverse by linear extension. Average over constant color and signed permutations to keep the symmetries. This proves the bounded right inverse at any fixed weight where the required band estimates hold. The matter table itself is purely algebraic and asserts no such estimates on a scalar integration.

## 2. Exact calculation

Write $z$ for **twice** the engineering dimension grading, so the term of weight $w$ has power $2w$. Let $H_n$ be the character coefficient of $z^n$, valued in the color representation ring with monomials in $y^q b^B$. For a row $(k,m,P,U,q,B)$, $k$ is twice its weight, $m$ its multiplicity and $P=1$ for an odd row, zero otherwise. Its factor is
$$
        \det_U(1-(-1)^P z^k y^q b^B g)^{-(-1)^P}.
$$
Start at $H_0=1$. Logarithmic differentiation of the product gives
$$
 n H_n=\sum_{\rm rows}\sum_{p\ge1,\ kp\le n}
      k m (-1)^{(p+1)P} y^{pq} b^{pB}
                   \psi^p(\chi_U)H_{n-kp},\qquad
 \psi^p(\chi_U)(g)=\chi_U(g^p).                                      \tag{1}
$$
All output multiplicities count ordinary dimensions. The intermediate Adams characters may have negative irreducible coefficients.

Here are details allowing the algorithm in [jets.py](jets.py) to be checked independently.

1. In Dynkin labels start at $\lambda$ and close under $\mu\mapsto\mu-j\alpha_i$ for $1\le j\le \mu_i$. The rank-one strings show inclusion in the weight set. Conversely every non-highest weight $\nu$ has some upper neighbor $\nu+\alpha_i$ by generation by lowering operators. If $\nu_i\ge-1$ it is generated from that neighbor. If $\nu_i<-1$, its reflection is higher and generates it directly. Induction on height proves equality.
2. Use the Freudenthal multiplicity formula with $m_\lambda=1$. Put $d_i=(\alpha_i,\alpha_i)/2$ in the basic metric, $\lambda-\mu=\sum n_i\alpha_i$ and clear denominators by $D$. Then
$$
   \Big(\sum_i n_i Dd_i(\lambda_i+\mu_i+2)\Big)m_\mu
       = 2\sum_{\alpha>0,\ j\ge1} D(\mu+j\alpha,\alpha)m_{\mu+j\alpha}.
$$
   This is triangular in height. Strings have no holes, so the inner sum stops at the first absent weight. The code checks division and the Weyl dimension. For the adjoint we enter the roots once and zero with rank multiplicity directly.
3. Multiply $\chi_\xi$ by $\psi^p(\chi_U)$ by sending $\xi+\rho+p\mu$ to the positive chamber for each weight $\mu$ of $U$. Discard walls, attach the sign of the reflecting element, subtract $\rho$ and add with multiplicity. This follows by multiplying the Weyl alternating numerator of $\xi$ by the invariant weight sum, then antisymmetrizing and collecting. Each negative simple reflection reduces the number of negative root pairings. Thus no enumeration of the Weyl group is needed, including for $E_8$.
4. For each level check that every collected coefficient in (1) is divisible by $n$ and nonnegative. Keep the full levels for the recurrence. Extract only the trivial color coefficient for the answer.

This is a finite algorithm at every fixed bound. Its resource use depends strongly on the number of weights and the number of nonzero intermediate representations.

## 3. Examples and cross-checks

```sh
python3 -I -B jets.py E8 --through 6 --unrefined
python3 -I -B jets.py A2 --through 5 --weight 1 0 --pairs 2 --unrefined
python3 -I -B jets.py A2 --through 6 --weight 1 0 --pairs 3 --holomorphic
python3 -I -B jets.py G2 --through 3 --weight 1 0 --real 3 --holomorphic
python3 -I -B check_jets.py
```

| Theory, all components | $2$ | $5/2$ | $3$ | $7/2$ | $4$ | $9/2$ | $5$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Pure $A_r$, $r\ge2$ | 0 | 0 | 6 | 24 | 85 | 200 | 496 |
| Pure, all other simple types | 0 | 0 | 6 | 24 | 85 | 196 | 460 |
| $SU(3)$ with two fundamental pairs | 16 | 64 | 206 | 696 | 2141 | 6744 | 20728 |

The two pure rows follow without computer algebra. The only invariant bilinear form is the metric. With $d_0,d_1,d_2=1,4,10$ and $b_0,b_1=6,20$ the two-slot gluino counts at $3,4,5$ are $6,64,280$, the two-curvature counts at $4,5$ are $21,120$ and the mixed pair counts at $7/2,9/2$ are $24,176$. The antisymmetric three-color tensor gives $\operatorname{Sym}^3\mathbb C^4$ for three gluinos and $6\operatorname{Sym}^2\mathbb C^4$ for one curvature and two gluinos. The additional symmetric invariant in type $A_{r\ge2}$ gives exterior powers instead, adding $4$ and $36$. For the invariant tensors and the smaller **current** subspace see [Simple currents](simple_current.md).

For a holomorphic $SU(N)$ test take the indeterminate $t$ of scalar degree and omit the common $R$ grading. At $f<N$ on the dense full-rank orbit only the $f^2$ freely chosen mesons occur. At $f=N$ the two determinants $B_+,B_-$ occur as well, subject to $B_+B_-=\det M$. Indeed the first fundamental theorem for $SL(N)$ gives these generators and eliminating one determinant on $B_+\ne0$ gives no further relations, since the displayed hypersurface is irreducible. The series in the latter case is
$$
     \frac{1-t^{2N}}{(1-t^2)^{N^2}(1-b^Nt^N)(1-b^{-N}t^N)}.
$$
For $SU(3)$ this gives $9$ mesons, two baryons and at degree six a neutral count of $165$, not $166$. The test compares complete charged series through specified finite degrees, including $SU(2)$ Plücker and $SU(4)$ determinant relations, weight moments against the trace index, an $E_6$ cubic pair and the alternating $G_2$ cubic. These are identities of classical polynomials. The question of quantum deformation of a chiral ring is separate.
