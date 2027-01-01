# A constraint on nonperturbative corrections of finite differential order

In this note order counts how many elementary jet letters can be hit at once. There is **no** bound on the jet indices. We work on the colour invariants of the relative SU(2) jet algebra, not on a fixed truncation. Use [relative.md](../overlap_quantum_supercharge_rigidity_20261229/relative.md) §§1–3 for the operator class and its symbol theorem, and the square-zero family $d=\delta+d_1+d_2+\cdots$ of [the charge note](quantum-q.md). Absorb any nonzero loop parameter into the $d_j$. The tree charge $\delta$ preserves the number of even letters, and $d_j$ changes it by $-j$. For the second result we need only that the induced triangle on tree classes is a derivation with $d_1 B$ a nonzero multiple of $\partial_2 J_1-\partial_1 J_2$ in cohomology, as in [physical.md Lemma 6](../overlap_quantum_supercharge_rigidity_20261229/physical.md).

Let $E$ be the first lowering correction so $\{d,E\}=0$, with $(\Delta N,\Delta r)=(-4,-3)$. Write $E_t$ for its terms with net change $t$ in the number of even letters. If $E$ arises by extracting a coefficient of a deformation parameter, all conditions below refer to that coefficient, with the perturbative parameter specialized as above.

**Theorem.** Suppose every $E_t$ is induced by a colour invariant differential operator of finite order on the letters, allowing the order bound to depend on $t$. Suppose further that
\[
                  E_t=0\ (t>3),\qquad
                  \operatorname{ord}(E_3)\le3 .
\]
Then $E_3=0$ and $E=[d,R]$ on the invariant algebra for an even, locally finite $R$. In particular $E$ induces the zero first lowering map on perturbative cohomology.

Thus a nonzero first arrow in the fan coordinates requires at least one of the following. There may be terms increasing the even count by more than three, an order greater than three at increase three, or an unbounded letter order at some fixed increase. This conclusion concerns the differential on the reduced jet algebra. Eliminating fields or changing composite coordinates in an underlying microscopic BV theory can produce operations of unbounded order here. The theorem imposes no such bound on the underlying field theory.

## 1. Negative total letter change

First suppose $E_t=0$ for $t>2$. For any fixed $t\le2$ the change in total number of letters is $p=t-3<0$. A finite order operator $Z$ of that shift satisfying $[\delta,Z]=0$ on invariants is exact there. Indeed its highest nonzero symbol at order $m$ has $l=m+p<m$ outputs. By [relative.md Lemmas 3–5](../overlap_quantum_supercharge_rigidity_20261229/relative.md) it is a relative cocycle in degree $l$ with values in $S^m(\Pi L)$ and its cohomology vanishes by [rigidity.md Theorem 3(a)](../overlap_quantum_supercharge_rigidity_20261229/rigidity.md). Equivalently this is the negative-shift argument of relative.md §4, with arbitrary assigned derivative change. It does not use positivity of that change. The algebraic cochains can be projected to the indicated degrees, including the $b$ shift, since every fixed exponent gives a finite jet slice at fixed numbers of letters. Lift a primitive to the same order and subtract its commutator with $\delta$. When $l=0$ the closed symbol is itself zero. Descend to order zero. This gives $Z=[\delta,R_t]$ with $R_t$ of even parity for odd $Z$, $\Delta r=-4$ and $\Delta N=-4$.

At the largest remaining $t$ in $\{d,E\}=0$ only the tree commutator occurs. Subtract $[d,R_t]$. At each lower shift only finitely many previous steps contribute and each correction has finite order at that shift. Proceed downwards to obtain $R$. On a word with $b$ even letters no $R_t$ with $t<-b$ can act, so the sum defines an operator. This argument works at any first nonzero drop $s\ge1$ with $\Delta r=1-4s$ and upper even shift $4s-2$.

## 2. At increase three only a very specific trivector is possible

At the upper shift three one has
\[
        \{\delta,E_3\}=0,\qquad \{d_1,E_3\}=-\{\delta,E_2\}.       \tag{1}
\]
Use a homogeneous order-at-most-three representative of $E_3$. Since three ghosts must disappear, it differentiates three ghost variables and multiplies by a cubic in the even jets. In particular it is linear over all polynomials in the even jets. Let $B(z)$ temporarily denote the full vector-valued even series, with the trace form identifying the dual, and use ordinary Taylor series with factorials. Over the fraction field of its jet coordinates the operator is a trivector on the space of positive ghost series. This means a compatible family of alternating tensors at every finite input order. Write $[u]_+=u-u(0)$.

We claim that this trivector has the form
\[
          (\wedge^3 T_B) F,\qquad
            T_B f=[f(z)B(z)]_+ ,                              \tag{2}
\]
where $F$ is an alternating tensor of three **scalar** series, independent of $B$ and homogeneous of total degree ten in the series variables.

To prove this, take any invariant polynomial $G$ of even jets, and invariant odd linear ghost probes $u,v$ with polynomial even coefficients. Apply the first relation in (1) to $Guv$ and subtract $G$ times its application to $uv$. Because $E_3$ vanishes on words with fewer than three ghosts and is linear over the even polynomials, this gives
\[
                       E_3((\delta G)uv)=0 .
\]
At generic $B$ the probes $\langle B_I,c_J\rangle$ span the ghost cotangent coordinates over the fraction field, since three of the $B_I$ give a frame. Consequently any vector $a(z)$ obtained by contracting the trivector against two covectors satisfies
\[
           dG_B([a,B])=0\quad\text{for every such }G .
\]
Taking dot products of pairs of even jets for $G$ shows that the variation $[a,B]$ is a single constant infinitesimal rotation of the entire list of jets. Indeed the variation of a frame specifies a skew matrix by the six Gram equations, and its dot products with each other vector force that same matrix on the vector. In $\mathfrak{sl}_2$ every such matrix is an adjoint action. Thus $[a-u_0,B]=0$ for some constant-in-$z$ colour vector $u_0$. The centralizer of the generic $B(z)$ is its line, including over formal series here since a component of $B(0)$ is a unit over the fraction field. Since $a(0)=0$, we obtain $a=T_B f$.

At each truncation through order $m\ge1$ this proves that the trivector is in the exterior cube of the image of $T_B$. To see the compatibility and polynomial nature of the coefficient tensor, invert any nonzero two-row minor of the two columns $B(0),B_{10}$. The order $(1,0)$ component of the vector recovers $f_{10}$ and $f_0$. Then recursively recover every positive coefficient $f_J$ from the coefficient of order $J$ by subtracting the lower terms and taking the coordinate along $B(0)$ in that same two-column frame. This constructs a left inverse over the localization at the minor, on every truncation. Apply its tensor cube. Uniqueness gives the same rational coefficients for all choices of minor and compatible answers at every order. The three minors have no common irreducible divisor in the polynomial ring of the even jets (the rank-one locus in a generic $3$ by $2$ matrix has codimension two). Hence each coefficient is polynomial already. Scaling all even jets together multiplies both the trivector and the cube of $T_B$ by degree three. Each coefficient of $F$ has degree zero, so is constant. Finally $\Delta N=-4$ with three new even letters requires removal of ten derivative indices. The convolution in (2) removes exactly the sum of the three degrees of the scalar factors. This proves the claim. In particular only finitely many such scalar coefficients remain.

## 3. The triangle obstruction

Restrict the even series to one colour axis $B(z)=\beta(z)e$ and the odd series to $\gamma(z)e$, with $e$ of unit length. Use $\mathcal B=B\cdot B$ and $J_i=B\cdot\partial_i c$ for invariant series. Take any Taylor coefficient $G$ of $\mathcal B$ and any coefficients $u,v$ of the $J_i$. They are tree closed. On tree cohomology apply the second equation in (1) to $Guv$ and subtract $G$ times its application to $uv$. The terms with $E_3$ applied first are zero. The triangle is a derivation on these classes and $E_3$ passes to tree cohomology. Even-polynomial linearity therefore gives
\[
                    [E_3((d_1G)uv)]_\delta=0 .
\]
Restriction kills every tree boundary. By (2) evaluating this expression on the axis uses only the scalar-axis component of the probe derivatives. There the $J_i$ become $\beta\partial_i\gamma$ and the triangle on $\mathcal B$ is a nonzero multiple of $\beta_2\gamma_1-\beta_1\gamma_2$. For $\beta(0)\ne0$, the probes span all positive ghost covectors by triangular inversion. Thus contraction against either pair forces the remaining vector $v(z)$ of $(\wedge^3 T_\beta)F$ to satisfy
\[
                     \beta_2\partial_1 v-\beta_1\partial_2 v=0 .
\]
In particular take $\beta=1+t\ell$ for any nonzero linear form $\ell$. For $t\ne0$ all three entries of the alternating tensor lie in $U_\ell=\ell\mathbb C[\ell]$, since the equation annihilates variation in the transverse direction. This condition holds coefficientwise in $t$.

At $t=0$ it gives $F_+\in\wedge^3 U_\ell$ for every $\ell$, where $F_+$ has all constant factors removed. The choices $x,y$ of the two coordinate functions already force $F_+=0$. Write $F=1\wedge R$ with $R$ a bivector of positive polynomials of total degree ten. The coefficient of $t$ gives $\ell\wedge R\in\wedge^3 U_\ell$. At $\ell=x$ this says that a monomial pair in $R$ must contain $x$ or both entries are pure powers of $x$. The corresponding statement with $y$ must also hold. The only possible pair is $x\wedge y$, of degree two. Hence $R=0$. This proves $E_3=0$, and §1 completes the proof.

## 4. A concrete way out of the obstruction

The map $E=X\lambda$ of [the charge note](quantum-q.md) has unbounded order even at fixed shift $t=1$. With $M$ multiplication by $B(0)\cdot B(0)$, the $j$-fold commutator with $M$ on $P$ gives, up to sign, $M^j X$ for every $j$. All the other terms vanish by the support of $\lambda$. At shift one the result is $M^j X_2\ne0$. Any differential operator of order less than $j$ would have zero such commutator. This observation concerns the representative, which is a projection in a grading. It does not establish a spatial nonlocality of the physical charge.

The [finite check](test_order.py) enumerates the 326 strictly positive triples and 129 triples with one constant in total degree ten. In each successive group the transverse tests are coordinate rows. No monomial survives. Degree two retains the predicted exceptional triple.
