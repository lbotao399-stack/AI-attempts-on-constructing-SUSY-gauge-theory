# Current-breaking spinors for the original based-plaquette action

The native regulator on the periodic cubic four-torus preserves the group $S_4$ of ordinary axis permutations. Its reflections exchange the two Weyl chiralities. At zero mass the physical axial transformation is $\lambda\mapsto i\gamma_5\lambda$ and the divergence of the supercurrent has character $-i\gamma_5$. Its insertion is odd in the gluino and couples to an odd external source. The $SU(2)$ adjoint is real and fundamental charge conjugation is an inner color rotation. The Majorana pairing $C$ obeys $(\gamma^\mu)^T C=-C\gamma^\mu$ in the Euclidean orthonormal frame. The [actual coordinate symmetry](../../../../plaquette_rotations.md) and the [axial selection law, including saturated sectors](../../../../supercurrent_channels.md) fix these inputs.

After elimination of the algebraic auxiliary field the dimensions of $\lambda,F,\nabla$ are $3/2,2,1$. The trace of any covariant derivative of a single adjoint is zero. Two adjoint slots have only the invariant metric, and three have only the alternating color tensor. The complete monomial list through $9/2$ is consequently $F\lambda$, $(\nabla F)\lambda$, $F\nabla\lambda$, and $\lambda^3$, with the indicated invariant color pairing. This classifies local physical monomials in the massless Ward insertion.

### Linear in the gluino

In the permutation frame write $n=(1,1,1,1)$ and $n^\flat$ for its Euclidean dual. For a form $f$, $\gamma(f)$ is its antisymmetrized Clifford matrix in the convention of the physical supercurrent. The Clifford matrices anticommuting with $\gamma_5$ have representation $V\oplus\Lambda^3V$ for $V=\mathbb R^4$. The dimension-$7/2$ basis from the original regulator is

$$
 \operatorname{tr}\bigl[\gamma(\iota_n F)\lambda\bigr],\qquad
 \operatorname{tr}\bigl[\gamma(n^\flat\wedge F)\lambda\bigr].
$$

Both are relevant mixing channels, with an inverse-length coefficient allowed by dimensions. Their exclusion by supersymmetry consistency requires the additional local-functional hypotheses in [the original calculation, §6](../../../../supercurrent_channels.md).

For dimension $9/2$, every derivative placement has coefficient in $\operatorname{Hom}_{S_4}(V\otimes\Lambda^2 V,V\oplus\Lambda^3 V)$. The Euclidean metric identifies the coefficient and its dual here. The five classes, ordered by cycle types $1,(12),(12)(34),(123),(1234)$, have sizes $1,6,3,8,6$. Their characters on $V$, $\Lambda^2V$, and $V\oplus\Lambda^3V$ are respectively $(4,2,0,1,0)$, $(6,0,-2,0,0)$ and $(8,0,0,2,0)$. The character inner product gives $4\cdot6\cdot8/24=8$.

The following seeds list all eight tensors. A seed $(d,ij,I)$ prescribes the sum over $\pi\in S_4$ of the spinor with spin matrix $\gamma^{\pi(I)}$, derivative axis $\pi(d)$ and curvature component $F_{\pi(i)\pi(j)}$. The ordered Clifford blade $\gamma^{\pi(I)}$ is the product of distinct gamma matrices in the displayed order. The group sum uses ordinary counting, so repeated copies retain their multiplicity. For row $r$ write $X_r$ for this orbit with the derivative on $F$ and $Y_r$ for the same orbit with the derivative on $\lambda$, in their fundamental color trace. For instance

$$
 X_1=\sum_{\substack{\pi\in S_4\\\mathrm{counting}}}
   \gamma^{\pi(1)}\operatorname{tr}\bigl[(\nabla_{\pi(1)}F_{\pi(1)\pi(2)})\lambda\bigr].
$$

| $r$ | $d$ | $ij$ | $I$ |
|---:|---:|:---:|:---:|
| 1 | 1 | 12 | 1 |
| 2 | 1 | 12 | 2 |
| 3 | 1 | 12 | 3 |
| 4 | 1 | 12 | 123 |
| 5 | 1 | 23 | 2 |
| 6 | 1 | 23 | 123 |
| 7 | 1 | 23 | 124 |
| 8 | 1 | 23 | 234 |

Each sum is nonzero: its stabilizer fixes the seed with positive sign from the curvature and Clifford antisymmetries together. The eight supports as sets of coefficient entries are disjoint. Independence and the dimension calculation prove completeness. The eight $X_r+Y_r$ are precisely the total divergences, by the covariant product rule inside the invariant color trace.

### Cubic gluino and its Fierz identities

Alternating color and Grassmann parity make the three spin inputs symmetric. Let $S_+$ and $S_-$ be the two complex Weyl spaces. For output $S_+$, the axial character permits the inputs $\operatorname{Sym}^3S_+$ and $S_+\otimes\operatorname{Sym}^2 S_-$, and exchanges their chiralities for output $S_-$. The proper permutations form $A_4$. They fix $n$ and act on its orthogonal complement as the tetrahedral rotations. Their lifts restrict on both Weyl spaces to the same two-dimensional spin representation of the binary tetrahedral group: the stabilizing $\operatorname{Spin}(3)$ in $\operatorname{Spin}(4)$ is the diagonal $SU(2)$, and $\gamma(n)$ also intertwines the two restrictions.

For one choice of lift the two-dimensional character takes values $2,0,1$ at the identity, the three half-turns and the eight rotations by $2\pi/3$ up to orientation, respectively. The opposite lift reverses its sign without changing the character products. If $u$ is this trace, the symmetric square and cube have characters $u^2-1$ and $u^3-2u$. The multiplicities for the two possible input spaces are

$$
 \frac{2(2^3-2\cdot2)+8(1-2)}{12}=0,\qquad
 \frac{2^2(2^2-1)+8(1-1)}{12}=1.
$$

An odd permutation identifies the two output chiralities, leaving at most one map for the full coordinate group. Let $j$ be the original gluino color current with the coefficient and sign for which the physical classical gauge Euler equation reads $\nabla^\mu F_{\mu\nu}-j_\nu=0$. It comes from varying the $\lambda^T C\not D\lambda$ term in the original action. The unique cubic can be taken to be

$$
 \mathcal C=\gamma(n)\operatorname{tr}\bigl[\lambda\,n^\nu j_\nu\bigr].
$$

Its polarized symmetric spin tensor on a diagonal commuting spinor $z$ is a nonzero scalar times $\gamma(n)z\,(z^T C\gamma(n)z)$. The matrix $C\gamma(n)$ is symmetric and nonsingular, so this polynomial is nonzero. The contraction uses only $n$, the invariant color tensor and the vector Clifford multiplication, and is equivariant also under odd permutations. This proves existence and accounts for every Majorana/Fierz identity. The isotropic contraction $\gamma^\nu\operatorname{tr}(\lambda j_\nu)$ vanishes by the full $\operatorname{Spin}(4)$ cubic decomposition in [§2](../../../../supercurrent_channels.md): its source and target have no common irreducible summand.

### Bianchi, equations of motion, and remaining classes

Quotient first by the eight divergences, so $Y_r=-X_r$. Write $d$ for a test derivative covector, $f$ for a curvature test two-form and $d^\sharp$ for its metric-dual vector. In the following six columns the displayed forms specify the coefficient multiplying the differentiated curvature and the gluino, with their original invariant trace. Write $P f=n^\flat\wedge\iota_n f$ on any form. This unnormalized contraction uses $n\cdot n=4$.

1. The two Bianchi coefficients are $\gamma(d\wedge f)$ and $\gamma(P(d\wedge f))$. Equivariance gives exactly two because $\Lambda^3 V$ is the direct sum of the inequivalent sign line and sign-twisted three-dimensional standard representation, each present once in the odd Clifford matrices.
2. The two gauge Euler coefficients are $\gamma(\iota_{d^\sharp} f)$ and $\gamma(P\iota_{d^\sharp} f)-\mathcal C$, where $-\mathcal C$ denotes the separate undifferentiated cubic component. The former has zero cubic by the isotropic Fierz identity. The two maps from $V$ are the identity and $n^\flat\iota_n$, since its line and its standard three-dimensional subspace each occur once.
3. The gluino Euler coefficients, with harmless overall signs from integration by parts, are $\gamma(f)\gamma(d)$ and $\gamma(P f)\gamma(d)$. Indeed the independent even endomorphisms times the physical Dirac equation correspond to the two maps from $\Lambda^2 V$ to $\Lambda^{\rm even}V$. The two-form splits into the three-dimensional standard representation and its inequivalent sign twist, each appearing once. The degree-zero and degree-four Clifford summands add none.

In the ordered basis $(X_1,\ldots,X_8,\mathcal C)$ those six relation columns are

$$
\begin{pmatrix}
0&0&0&1/2&0&0\\
0&0&1/2&1/2&-1/2&-1\\
0&0&0&1&0&-1\\
0&0&0&0&0&-1\\
0&0&0&0&0&1\\
1/2&3/2&0&0&1/2&1\\
0&1&0&0&0&1\\
0&1/2&0&0&0&0\\
0&0&0&-1&0&0
\end{pmatrix}.
$$

For example the first column is $X_6/2$, since the two permutations exchanging its curvature axes give the same full coefficient. The fifth equals the first minus the third by the Clifford identity $\gamma(f)\gamma(d)=\gamma(d\wedge f)-\gamma(\iota_{d^\sharp}f)$. The first, second, third, fourth and sixth columns are independent. Adding $X_1,X_3,X_4,X_5$ to those five columns gives rank nine. Thus the possible dimension-$9/2$ breakings modulo total derivatives, Bianchi, the classical gauge and gluino equations, and all spin-color identities have representatives

$$
                         X_1,\quad X_3,\quad X_4,\quad X_5 .
$$

The [exact replay](verify_native_permutation_channels.py) constructs the signed permutation orbits on all 192 derivative/curvature/odd-Clifford slots, evaluates the six columns, and checks their ranks and the cubic characters. At nonzero spurion mass, transforming $m\mapsto-m$ also allows $m\operatorname{tr}[\gamma(F)\lambda]$ and $m\operatorname{tr}[\gamma(PF)\lambda]$ at dimension $9/2$. They vanish on the native massless trajectory. The four quotient representatives are symmetry-allowed anomaly candidates. Their coefficients in the actual fluctuating-measure insertion require a renormalized local expansion and its Ward consistency analysis.
