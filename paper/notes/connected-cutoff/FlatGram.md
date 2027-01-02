# A finite obstruction to removing the strip by a paired insertion

On the $N=2$ fermion lattice with the target cut, the **physical massless scalar vacuum** times the Wilson weight fails the two-sample Gram test on actual splices. The same holds for the heat reading on the original Wilson law at the prescribed schedule. Moreover there is a continuous gauge-invariant scalar coefficient on the closed positive half, including the shared links, whose reflected physical expectation has strictly negative real part.

This tests the class of coefficients of `WordPair.lean` with the empty even word. It does not test the restricted continuum fields at positive distance from the planes. The argument below is finite-dimensional and analytic.

## Reproduction and proof status

Run `python3 -I -B flat_gram.py` with SymPy (tested with 1.14.0).
The [script](flat_gram.py) constructs all four fine fields, checks all
plaquettes and reconstructs the four $192$-dimensional Wilson matrices.
It verifies the exact spectral projectors and multiplicities, including
the charge and trace identities used below.
[FlatGram.lean](FlatGram.lean) proves the strict vacuum sign from the
three spectral values. The spectral reduction, the heat estimate and
the construction of the gauge-invariant continuous test below are
analytic arguments outside this Lean theorem.

## Splicing and the two-hop links

Use axes $0,1,2,3$ with time $3$, fine side $4$, and `opposite 2` equal to $1$ in each direction. Let $h=i\,\mathrm{pauli}(2)=\mathrm{diag}(i,-i)$ in the zero-based indexing of `Paper.Step01`. Thus $h^\dagger=h^{-1}=-h$, $\det h=1$, and
$$
\operatorname{Ad}(h)=\operatorname{Ad}(h^{-1})=\mathrm{diag}(-1,-1,1).
$$
Take the shared spatial links $G=1$. For $a,b\in\{0,1\}$ use
$$
X_a(y,j)=
\begin{cases}
h^a & j=3,\ y_3=0,\\
1 & \text{otherwise},
\end{cases}
\qquad U_{ab}=\mathrm{splice}(G,X_a,X_b).
$$

In `MirrorGauge.lean` the shared spatial slices are $0,2$, the positive spatial slice is $1$, and the two positive time links start at $0,1$. The negative time link starting at $t$ reads the inverse at $-t-1$ modulo $4$ by `mirrorFineLinks`. Hence all spatial links of $U_{ab}$ are $1$ and the temporal links are

| $t$ | $0$ | $1$ | $2$ | $3$ |
|---|---|---|---|---|
| $U_{ab}(y,3)$ | $h^a$ | $1$ | $1$ | $h^{-b}$ |

Each fine plaquette is $1$, since its temporal links cancel at equal times. For every `IsCutoff` $c$ and every real $\beta$ the common `wilsonWeight` is $(e^\beta c(1))^{6\cdot4^4}>0$.

The `fermionLinks` product starts at $2x+1$. Thus the coarse temporal links at $x_3=0,1$ read respectively the pairs of fine times $(1,2)$ and $(3,0)$, giving $1$ and $h^{-b}h^a$. The coarse spatial links are $1$. All four coarse backgrounds are flat and regular. Both diagonal splices are untwisted. On either off-diagonal splice exactly the first two adjoint colors are twisted.

## Wilson and overlap spectra

Write $T_j$ for `hopping`, $W$ for `wilson`, $H=\gamma_5 W$ for `hermitianWilson`, and $D$ for `overlap`. The sign is negative on a hop **leaving** $x_j=1$. In each color the matrix acting on the $j$-coordinate is
$$
T_j=\begin{pmatrix}0&1\\-1&0\end{pmatrix}
\quad\text{except for a twisted temporal coordinate, where}\quad
T_3=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$
These hops commute and act trivially on spin. The first matrix has $T_j^*=-T_j$ and $T_j^2=-1$, the second has $T_3^*=T_3$ and $T_3^2=1$. From `Paper.Step02`,
$$
W=-1+\sum_{j=0}^3\left[1-\frac{T_j+T_j^*}{2}
                  +\gamma_j\frac{T_j-T_j^*}{2}\right].
$$
The Hermitian Clifford matrices give $\gamma_5 W\gamma_5=W^*$, and the mixed terms in $(\sum\gamma_jT_j)^2$ vanish by anticommutation. In an untwisted color,
$$
W=3+\sum_{j=0}^3\gamma_jT_j,\qquad W+W^*=6,\qquad
H^2=W^*W=9-\sum_{j=0}^3 T_j^2=13.
$$
In a twisted color,
$$
W=3-T_3+\sum_{j=0}^2\gamma_jT_j,\qquad W+W^*=2(3-T_3),\qquad
H^2=(3-T_3)^2-\sum_{j=0}^2 T_j^2=13-6T_3.
$$
Each color has $2^4\cdot4=64$ components. In a twisted color the two $T_3$ eigenspaces have dimension $32$ each. All the $H^2$ eigenspaces are invariant under $W,W^*,\gamma_5$. With $s$ the eigenvalue of $H^2$, let $a_s$ be the value of $(W+W^*)/2$ there.

| $s$ | $a_s$ | multiplicity for $a=b$ | multiplicity for $a\ne b$ |
|---|---:|---:|---:|
| $7$ | $2$ | $0$ | $64$ |
| $13$ | $3$ | $192$ | $64$ |
| $19$ | $4$ | $0$ | $64$ |

In particular the $s=7$ space uses $T_3=+1$. On each space $\mathrm{sign}(H)=H/\sqrt s$ and
$$
D=\frac{1+W/\sqrt s}{2},\qquad
D^*D=\frac{1+(W+W^*)/\sqrt s+W^*W/s}{4}
     =\frac{1+a_s/\sqrt s}{2}=:d_s.
$$

## Orientation and the physical scalar vacuum

Let $C=\mathrm{onSpin}(\mathrm{chargeConj})$. The scalar vacuum $P_{ab}$ is `gluinoIntegral` at mass and source zero on the coarse links of $U_{ab}$. With `pairs 2` used for both Pfaffians,
$$
P_{ab}=\frac{\operatorname{Pf}(CD)}{\operatorname{Pf}(C)},\qquad
\operatorname{berezin}(\operatorname{gaussian}(CD))=
P_{ab}\,\mathrm{massIntegral}(2).
$$
The second identity follows from `gluino_berezin`. The nonzero orientation factor cancels in `Paper.expectation` by `partition_function`. Regularity gives $P_{ab}\ge 0$ by `gluino_nonneg`. Squaring the Pfaffian quotient gives $\det D$. Thus $P_{ab}^4=\det(D^*D)$, and
$$
P_{00}=P_{11}=d_{13}^{48},\qquad
P_{01}=P_{10}=(d_7d_{13}d_{19})^{16}.
$$
For an exact strict comparison use
$$
7\cdot151^2=159607<4\cdot200^2,\qquad
19\cdot917^2=15976891<16\cdot1000^2,\qquad
9\cdot6^2=324<13\cdot5^2.
$$
It follows that
$$
d_7>\frac{351}{400},\qquad d_{19}>\frac{1917}{2000},\qquad
d_{13}<\frac{11}{12},\qquad
d_7d_{19}>\frac{672867}{800000}>\frac{121}{144}>d_{13}^2.
$$
The middle cross products are $96892848>96800000$. Hence
$$
\frac{P_{01}}{P_{00}}=\left(\frac{d_7d_{19}}{d_{13}^2}\right)^{16}>1.
$$
Write $K_{ab}=\mathrm{wilsonWeight}(\beta,c,U_{ab})P_{ab}$. The vector $(1,-1)$ gives
$$
K_{00}+K_{11}-K_{01}-K_{10}=2(K_{00}-K_{01})<0.
$$
In particular no sum or positive integral of Gram kernels on arbitrary half samples can equal the physical scalar kernel pointwise. This also excludes any such construction using auxiliary matrix-valued channels whose final scalar contraction has the Gram property.

## Inverse strip and inverse full heat factors

For $N=2$ both `traceInterior` sets are empty at radius $2+2k$. The entire local trace is in the strip. From `TraceStrip.lean`, `LocalTrace.lean` and `YM.CF.Operator.Series` the log of `stripWeight` is
$$
S_{ab}=\frac u4\operatorname{Tr}f_k(H^2)-96\log 2,\qquad
f_k(s)=\frac{s}{16}\sum_{j=0}^{k-1}c_j(1-s/256)^j,
\qquad c_0=1,\quad c_j=\frac{2j-1}{2j}c_{j-1}.
$$
Here $c_j$ are `SignScalar.c`, independent of the gauge cutoff. For $k\ge2$, put $r=1-s/256$. Multiplication by $16(1-r)$ gives
$$
f_k(s)=16\left[1-\sum_{j=1}^{k-1}(c_{j-1}-c_j)r^j-c_{k-1}r^k\right].
$$
All subtracted coefficients are positive. The last term gives strictly negative second derivative on $7\le s\le19$, hence
$$
S_{00}-S_{01}=16u[2f_k(13)-f_k(7)-f_k(19)]>0
\qquad(u>0,\ k\ge2).
$$
Thus the inverse strip matrix $[e^{-S_{ab}}]$ has negative determinant. For the log $L_{ab}$ of `fullWeight` the corresponding difference is
$$
L_{00}-L_{01}=32\left[2\log\cosh\frac{u\sqrt{13}}2-
\log\cosh\frac{u\sqrt7}2-\log\cosh\frac{u\sqrt{19}}2\right]>0
$$
by `flat_holonomy_weight_lt` for $u>0$. The inverse full heat factor fails the same test.

## Heat reading on the original Wilson law

At $u=8\log^2 2$, $k=\lceil3072\log^2 2\rceil$, `heatReading` for the empty word is the oriented heat vacuum multiplied by $e^{L_{ab}-S_{ab}}$, using the empty interiors. The kernel in `perturbed_kernel` replaces $D$ in the Gaussian by
$$
D_u=\frac{1+\tanh(u\sqrt s/2)W/\sqrt s}{2}
$$
on the $s$ space. To check the branch, the displayed $W$ blocks have $W^T C=CW$ since $(C\gamma_j)^T=C\gamma_j$ and every hop entering the gamma terms is real antisymmetric. The spectral projections of $H^2$ are real symmetric and commute with $C,W$. Hence $D_u^T C=CD_u$ and $D_u$ is normal. Within each $s$ space $W-a_s$ is skew-Hermitian, squares to $-(s-a_s^2)$ and has trace zero by the spin trace. The two conjugate eigenvalues $a_s\pm i\sqrt{s-a_s^2}$ therefore occur equally often. This gives $\det D_u>0$ for all $u\ge0$. The Pfaffian quotient is continuous and starts at $2^{-96}$ at $u=0$. It stays on the positive branch and equals the Berezin quotient by `gaussian_pfaffian`.

For $q_s=e^{-u\sqrt s}$ one has $\tanh(u\sqrt s/2)=(1-q_s)/(1+q_s)$, so
$$
(1+q_s)^2 D_u^*D_u
=\frac{(1+q_s)^2+(1-q_s)^2+2a_s(1-q_s^2)/\sqrt s}{4}
=d_s+(1-d_s)q_s^2.
$$
Per eigenvalue, $4(L_{ab}-S_{ab})$ contributes $u(\sqrt s-f_k(s))+2\log(1+q_s)$. Thus the fourth power of the reading is the product with the same multiplicities as above of
$$
g_s=\exp\!\big(u(\sqrt s-f_k(s))\big)\,[d_s+(1-d_s)q_s^2].
$$
The binomial series and $0<c_j\le1$ give
$$
0\le\sqrt s-f_k(s)=\frac{s}{16}\sum_{j=k}^\infty c_j(1-s/256)^j
\le16(1-s/256)^k.
$$
In particular $g_s\ge d_s$. Since $2/3<\log 2<1$ by integration of $1/x$ on $[1,2]$ and its midpoint tangent, $32/9<u<8$ and $k\ge1366$. Therefore
$$
q_{13}^2<e^{-24}<2^{-24},\qquad
0\le u(\sqrt{13}-f_k(13))<128e^{-13\cdot1366/256}<2^{-60}.
$$
Using $e^x\le 1+2x$ for $0\le x\le 1/2$ gives
$$
g_{13}<(1+2^{-59})(11/12+2^{-24})<11/12+2^{-12},\qquad
(11/12+2^{-12})^2<\frac{672867}{800000}< g_7 g_{19}.
$$
The same negative direction follows. This calculation keeps the residual `allOrdersRatio`. It is compatible with positivity on the law multiplied by $e^S$.

## A gauge-invariant continuous test including the shared links

The original two half samples at $G=1$ can be related by a gauge transformation fixing the shared links. A gauge-invariant test needs a different shared background. On each shared slice choose two spatial links at the same base point in directions $0$ and $1$ with values
$$
\exp(i\delta\,\mathrm{pauli}(0)),\qquad
\exp(i\delta\,\mathrm{pauli}(2))
$$
and take all other shared links to be $1$. Call this boundary $G_*$. Take $\delta>0$ sufficiently small that both matrices are noncentral and all four fine Wilson weights remain positive. These two matrices are the holonomies of the corresponding based winding loops. Their common centralizer in $SU(2)$ is $\{\pm1\}$, so a gauge transformation fixing $G_*$ is a constant central sign on each connected boundary slice. The two signs can be independent.

None of these shared spatial links is used by `fermionLinks`, whose spatial products occur at times $1,3$. The vacuum values are unchanged. The four fine Wilson weights still agree. Spatial plaquettes are independent of $a,b$, and a mixed plaquette reads a shared spatial link or its inverse up to conjugation, because the two temporal links have the same value and the spatial link on the intervening slice is $1$. The trace cutoff and the exponential are unchanged by these operations. Let $K_{ab}^*$ denote the new physical scalar values. They satisfy $K_{00}^*=K_{11}^*<K_{01}^*=K_{10}^*$.

Consider the two compact orbits of $(G_*,X_a)$ under gauge transformations of the closed positive half, with only shared and positive edges retained. They are disjoint. In fact the product along a temporal path from $0$ to $2$ is $h^a$ and a transformation fixing $G_*$ can change it only by a central sign. For any two orbit points $(G,X),(G,Y)$ with the same shared links and labels $a,b$, the physical kernel $K(G,X,Y)$ of `splice` equals $K_{ab}^*$. To see this, let $\alpha,\beta'$ be the transformations producing the first and second half. On each boundary $\alpha^{-1}\beta'$ is a constant central sign. Undo $\alpha$ on the positive half including both boundaries and undo the reflected $\beta'$ in the negative interior. This leaves only possible central signs multiplying the entire temporal slices starting at $2$ and $3$. Each sign cancels in each plaquette and disappears in the adjoint link. The undoing gauge transformation preserves the weight and conjugates $D$ by the coarse sitewise adjoint transformation, preserving $P$ by its nonnegative fourth root formula.

Choose $0<4\epsilon<2(K_{01}^*-K_{00}^*)$. The scalar kernel is continuous near these compatible orbit pairs by the spectral gap of $H$ there. By compactness, whenever $(G,X)$ and $(G,Y)$ are sufficiently near their respective orbits, $|K(G,X,Y)-K_{ab}^*|<\epsilon$. Indeed a sequence violating this for shrinking neighborhoods has a convergent subsequence to a compatible orbit pair. Choose continuous nonnegative functions $b_a(G,X)$ equal to $1$ on their respective orbits and supported in these neighborhoods, using distance to the orbits in the product Frobenius metric. This metric is invariant under the half gauge group. With normalized product Haar measure on positive links set
$$
A_a(G)=\int b_a(G,X)\,dX,\qquad
F(G,X)=A_1(G)b_0(G,X)-A_0(G)b_1(G,X).
$$
The $A_a$ are continuous and invariant under boundary gauge transformations by Haar invariance, so $F$ is a continuous real gauge-invariant coefficient. Both $A_a(G_*)>0$ by full support. For fixed $G$ the two terms in $F$ have equal integral $A_0(G)A_1(G)$. Expanding the four products gives
$$
\operatorname{Re}\iint F(G,Y)F(G,X)K(G,X,Y)\,dX\,dY
\le [2(K_{00}^*-K_{01}^*)+4\epsilon]\,A_0(G)^2 A_1(G)^2 .
$$
Integration over the shared Haar variables is strictly negative by continuity and full support. By `splice_haar` and `splice_mirror` this is the real part of the reflected scalar numerator after cancelling `massIntegral`. The physical denominator after that cancellation is positive, since its integrand is nonnegative and strictly positive near the identity. Thus the physical `Paper.expectation` of the empty even `wordPair` with coefficient $F$ has negative real part.

The test uses both shared planes and depends on this finite lattice. It refutes a claim of exact positivity for the full closed-half coefficient class uniformly over all even lattice sizes. It leaves open a comparison restricted to the actual continuum field tests and a statement along growing lattices.
