# Which global spinor ghosts admit ordinary auxiliaries?

The rank seven in [Clifford (5)](extended_clifford.md) is a pointwise rank. A single list of ordinary auxiliary fields with **linear** ghost coefficients gives a different question. We give a sharp answer over the complex numbers, including a description of all the nine-dimensional spaces in the specified ansatz. This is useful for a Euclidean BV source, where setting the commuting ghost to a real Majorana spinor would exclude part of the problem. See [Auxiliary action](extended_auxiliary.md) for the Gaussian signs, the smaller multiplets and the finite lattice interpretation.

The nine charges with seven auxiliaries and the octonionic solution are due to [Berkovits, hep-th/9308128v3, (2)–(6)](https://arxiv.org/pdf/hep-th/9308128v3). See also [Evans, hep-th/9404190, sections 1–3](https://arxiv.org/pdf/hep-th/9404190) for the linear spinor restrictions and their residual symmetries. We derive the bound and the equality case below without a generic-rank assumption on projections of the ghost space. [Alexandrov, Krotov, Losev and Lysov, arXiv:0707.1906, sections 1–2](https://arxiv.org/pdf/0707.1906) give a different realization with a ghost-dependent bundle away from the pure cone.

## 1. Statement

Use the full sixteen-component space $S$ and ten-dimensional vector pairing of [Clifford (1)–(4)](extended_clifford.md). Thus $T_A(z)=z^T\sigma_A$, $V^A=z^T\sigma^A z$, and $M=zz^T-\widetilde\sigma(V)/2$. Write $\sigma(v)=v^A\sigma_A$. We allow a finite number $r$ of columns $w_i(z)\in S$, linear on a common complex vector subspace $L\subset S$. Require, on the entire space $L$,
$$
            T_A(z) w_i(z)=0,\qquad
            \sum_{i=1}^r w_i(z)w_i(z)^T=-M(z).                     \tag{1}
$$
The first condition preserves the square on the ten gauge and scalar directions. The second recovers the given BV equation coefficient by a fixed nondegenerate Gaussian. A constant complex symmetric inverse covariance can be absorbed into the columns by congruence. We prove the upper bound already under (1), without imposing the auxiliary square separately.

**Theorem.** One has $\dim L\le9$. The spaces attaining nine are exactly
$$
       L=\ker\sigma(v)+\mathbb C z_1,\qquad
       v\ne0,\quad v\cdot v=0,\quad z_1^T\sigma(v)z_1\ne0.           \tag{2}
$$
The line of $v$ is unique. The remaining datum is the line of $z_1$ in the eight-dimensional quotient. Seven columns suffice and are necessary there. For these spaces any solution of (1) is the seven columns below and zero additional columns up to a single constant orthogonal change of the auxiliary indices. The seven obey
$$
                      w_i^T\sigma_A w_j=\delta_{ij} V_A.             \tag{3}
$$
Every assertion is a polynomial identity **including** pure spinors in $L$. The proof uses the full ten $T_A$ and the specified spinor source. It gives no exclusion of more general auxiliary representations or a field-dependent change of the boson law.

## 2. A frame and an explicit solution

Choose complex vector coordinates with metric $\operatorname{diag}(1,-1,\ldots,-1)$. Normalize the time matrix to the identity by spin congruence. The tilded time matrix is then the identity, the tilded space matrices are the negatives of the space matrices and the nine space matrices are symmetric Clifford generators of square one. The ninth one splits $S$ into orthogonal nondegenerate halves of size eight, since the first generator interchanges them. The forms, in orthonormal coordinates, are
$$
        I,\qquad \begin{pmatrix}I&0\\0&-I\end{pmatrix},\qquad
        \begin{pmatrix}0&G(t)\\G(t)^T&0\end{pmatrix},               \tag{4}
$$
the last for the eight transverse directions $t$. In (4) the quadratic forms on the halves and the transverse coordinates use the positive matrix $I$ bilinearly, denoted by $n$ with pairing $(\ ,\ )$. The Clifford relations imply $G(t)^TG(t)=G(t)G(t)^T=n(t)I$. Any prescribed null line can be chosen to give the difference of the first two matrices in (4), by pairing a null vector with a second one of nonzero mutual pairing and taking their sum and difference. Its kernel is the first half. Nonzero rescalings do not matter.

Identify the first half, second half and transverse coordinates with one normed composition algebra as follows. Choose any unit vectors $x_0,y_0$ in the first and second halves. Identify the transverse space with the first half by $t\mapsto G(t)y_0$, an isometry by polarization. If $t_0$ corresponds to $x_0$, identify the second half with the first by $G(t_0)$. In these coordinates write $G(t)y=t y$. This is bilinear multiplication with unit $1=x_0=y_0$ in the identified spaces and $n(t y)=n(t)n(y)$. These are complex octonion coordinates. Only elementary consequences of this construction will be needed.

Use $\bar t=2(t,1)1-t$ (linear over $\mathbb C$), and write $L_t,R_t$ for left and right multiplication. Polarizing composition against the unit gives $L_t^T=L_{\bar t}$ and $R_t^T=R_{\bar t}$. Thus $t\bar t=n(t)1$, $L_t^2=L_{t^2}$ and $R_t^2=R_{t^2}$. The associator $[u,v,w]=(u v)w-u(v w)$ is alternating, by the two squares. The identity $\overline{u v}=\bar v\bar u$ follows by expanding off the unit and using $u v+v u=-2(u,v)1$ on its orthogonal complement. In particular for an orthonormal basis $e_1,\ldots,e_7$ of $1^\perp$ both the left and right operators are skew and satisfy the negative Clifford relations.

In (2) we can subtract the first component of $z_1$ and normalize the second to $y_0$. The solution in (4) is
$$
         z=(x,a1),\qquad w_i(z)=(x e_i,a e_i),\qquad
                         x\in\mathbb C^8,\ a\in\mathbb C .           \tag{5}
$$
The two diagonal tests in the first equation of (1) and in (3) follow from the right Clifford relations. On a transverse $t$, the first test is
$a[(x,t e_i)+(x e_i,t)]=0$.
The second is
$a[(x e_i,t e_j)+(x e_j,t e_i)]=2a\delta_{ij}(x,t)$.
This proves (3) and the first part of (1).

For $V\ne0$ let $d\cdot V=1$. The eight vectors $z,w_1,\ldots,w_7$ are orthonormal for the bilinear form $\sigma(d)$ by (3). They are all in $\ker\sigma(V)$ by the two-$z$ contraction of Clifford (3) and the first part of (1). This kernel equals the image of $\widetilde\sigma(V)$, of dimension eight. The orthogonal projector for $\sigma(d)$ onto it is $\widetilde\sigma(V)\sigma(d)/2$. Indeed this map is self-adjoint for that form and acts as identity there by the Clifford relation. We can choose $d$ non-null. Writing the projector in the eight-vector basis and multiplying by $\sigma(d)^{-1}$ gives the second part of (1). The polynomial identity extends to every point of (5), since $V\ne0$ on a nonempty open set. The same rank shows $r\ge7$. [Native matrices](extended_auxiliary.py) implement (5) without changing the spin coordinates of the action. In (4) use $\sigma_4,i\sigma_3$ as the first two forms, with bases of the second half all of squared norm two, and divide by two on recovering transverse coordinates.

## 3. A constraint from one non-pure ghost

Suppose $\dim L\ge9$. If $V=0$ on $L$, both projections of $L$ in (4) would be totally isotropic, each of dimension at most four. Thus take $z_0$ with $V(z_0)\ne0$ and use its null line for (4). Then $z_0$ is in the first half since $\sigma(V)z_0=0$. Its norm there is nonzero by the expression for $V$. Rescale it and use it as $x_0$, so $z_0=(1,0)$. Write
$$
      A=\{x:(x,0)\in L\},\qquad Y=\operatorname{pr}_2 L,\qquad
                        \dim L=\dim A+\dim Y .
$$
Choose $y_0$ in $Y$ of norm one if possible. Otherwise take any unit $y_0$.

At $z_0$ all columns are in $\ker T(z_0)=1^\perp\oplus0$, as is seen from (4). The matrix $-M(z_0)$ is the ordinary projection onto that seven-space. Its factor in (1) therefore has seven orthonormal rows in $\mathbb C^r$. Extend the rows to an orthonormal basis to obtain by a **constant** change
$$
             w_i(z_0)=(e_i,0)\quad(i\le7),\qquad
             w_i(z_0)=0\quad(i>7).
$$
Write $w_i(x,y)=(u_i,v_i)$. Polarize the first part of (1) against $z_0$ on the transverse tests. One gets $(1,t v_i)+(e_i,t y)=0$ for every $t$, hence
$$
                  v_i=y e_i,\qquad
          (u_i,t y)+(x,t(y e_i))=0\quad\text{for all }t .           \tag{6}
$$
Here and below set $e_i=0$ when $i>7$. For any $x\in A$, polarization with $(x,0)$ gives the second equation with $u_i=u_i(x,0)$ and **every** $y\in Y$.

If $1\in Y$, (6) gives $u_i(x,0)=x e_i$ on $A$. Consequently for $x\in A$,
$$
                    (x,[t,y,e_i])=0
                              \quad(t\ \text{arbitrary},\ y\in Y).  \tag{7}
$$
For $y$ independent of $1$, the annihilator in (7) for that $y$ is precisely $\operatorname{span}(1,y)$. To see this, the pairing of an associator with a fourth argument is alternating in all four. Indeed on imaginary first arguments the matrix $L_{u v}-L_u L_v$ is skew by transposition and alternation in $u,v$. Terms with a unit vanish. Thus (7) implies the vanishing of $[x',y',t]$ for all $t$, with primes denoting imaginary parts. This gives $L_{x'y'}=L_{x'}L_{y'}$. In the left Clifford representation the skew part on the left is a linear combination of $L_{e_i}$, while on the right it is a sum of $L_{e_i}L_{e_j}$ with coefficients of $x'\wedge y'$. These 28 matrices are linearly independent by the trace pairing. Any nonempty distinct-index product of length at most four has zero trace by conjugation by an included generator for even length or an omitted one for odd length. It follows that $x'\wedge y'=0$. The converse follows from alternation.

For $\dim Y=1$ we must therefore have $A$ the whole first half, giving (5). Indeed the second component is scalar and $A$ is full, so $(0,1)\in L$. Its $u_i$ vanish by (6). If $\dim Y=2$, then $\dim A\le2$, which is too small. If $\dim Y\ge3$, intersect the two distinct planes in (7). We must have $A=\mathbb C1$ and $Y$ the whole second half. Before analyzing that graph we exclude a totally isotropic $Y$.

## 4. Null transverse directions

For fixed $0\ne y$ with $n(y)=0$ the necessary condition on $x$ from (6), using just $t y=0$, is precisely
$$
     (x,t(y a))=0\quad(t y=0,\ a\ \text{arbitrary})
        \quad\Longleftrightarrow\quad x\in S_y:=\mathbb C1+\mathbb O y .
                                                                    \tag{8}
$$
Here $\mathbb O$ denotes our complex composition space. The test $a=1$ is automatic. We give the rank argument for (8), as dimension counting with a nonzero norm would miss this case.

For a null $y$ the image $y\mathbb O$ is $\ker L_{\bar y}$, totally isotropic of dimension four. Similarly $\mathbb O y=\ker R_{\bar y}$. Images of two left multipliers with independent mutually orthogonal null arguments intersect in dimension two, and similarly on the right. For a verification form the Clifford matrix
$$
                \gamma(u)=
           \begin{pmatrix}0&L_u\\ L_{\bar u}&0\end{pmatrix}.
$$
For a null vector $u$ choose a null partner $u'$ of pairing one. Then $\gamma(u)\gamma(u')/2$ is the projector onto $\ker\gamma(u)=\operatorname{im}\gamma(u)$. For two orthogonal null directions choose two dual null partners in mutually orthogonal hyperbolic planes. The two projectors commute. The involution from the unit vector proportional to $u+u'$ interchanges the two eigenvalues of its projector, preserves the other and switches halves. Compose it with a unit Clifford matrix perpendicular to the planes to preserve each half. Thus the eigenspaces in each half have equal dimensions, four for one projector and two for two. Use the analogous right matrices for the right claim.

For $t y=0$, $\bar t$ ranges over $K=y\mathbb O=\ker L_{\bar y}$. Equation (8) on the left says $w x\in K^\perp=K$ for every $w\in K$, or equivalently $x$ is perpendicular to the span of $\bar w v$ for $w,v\in K$. This product vanishes with $y$ in either entry and is alternating on $K$. If $w\notin\mathbb C y$ belongs to $K$, then
$$
         K\cap\ker L_{\bar w}=y\mathbb O\cap w\mathbb O
                                   =\operatorname{span}(y,w).
$$
Indeed it contains both displayed vectors and has dimension two. Thus the induced map on $\bigwedge^2(K/\mathbb C y)$ is injective, since in dimension three every bivector is decomposable. Its image has dimension three. The required annihilator has dimension five. It contains the unit because $(1,t(y a))=(\bar t,y a)=0$. It contains each $b y$ because polarization gives
$$
       (b y,t(y a))+(t y,b(y a))=2(b,t)(y,y a)=0.
$$
These give five independent directions since $\mathbb O y$ is totally isotropic and $1$ is not. This proves (8).

If $Y$ is totally isotropic then $\dim Y\le4$. For each nonzero $y\in Y$ we have $A\subset S_y$ by the polarized version of (6). If there are two independent such directions, their $S_y$ are distinct. Otherwise the two four-dimensional spaces $\mathbb O y$ would lie in one five-space, contradicting their intersection dimension two. Hence $\dim A\le4$ when $\dim Y\ge2$. For $\dim Y\le1$ use (8) if $Y\ne0$ and the trivial bound otherwise. In no case does the sum reach nine.

## 5. The last graph and uniqueness

It remains to treat $A=\mathbb C1$ and $Y=\mathbb O$. Choose a linear lift $y\mapsto(x(y),y)\in L$. From (8), $x(y)\bar y$ is proportional to $\bar y$ whenever $n(y)=0$. Thus the quadratic map $P(u)=x(\bar u)u$ satisfies
$$
                  u\wedge P(u)=n(u)D(u)
$$
for some linear $D$ with values in $\bigwedge^2\mathbb O$. This uses only divisibility by the nonsingular complex quadric. For example divide in the last coordinate by $n(u)$ and evaluate the linear remainder at the two distinct roots for generic values of the other coordinates. Wedging once more gives $u\wedge D(u)=0$. Therefore $D(u)=u\wedge b$ for a constant $b$. Indeed write $D(f_i)=f_i\wedge b_i$ on any basis. Applying the identity to $f_i+f_j$ makes all the $b_i$ agree off coordinates $i,j$, giving a single $b$ modulo each $f_i$. Now $P(u)-n(u)b$ is proportional to $u$ polynomially. Each component is divisible by the corresponding coordinate and the quotients are equal. Multiply on the right by $y$ and cancel $n(y)$ in this polynomial identity. We obtain
$$
             x(y)=b y+\ell(y)1,\qquad
             L=\{(\lambda1+b y,y):\lambda\in\mathbb C,\ y\in\mathbb O\}.
$$
For $n(y)\ne0$ the solution for $u_i$ in (6) is unique. It equals $\lambda e_i+b(y e_i)$ by the polarization used in (8). This continues linearly to every $y$ and vanishes for the extra columns.

The shear $(x,y)\mapsto(x+b y,y)$ preserves the span of the ten forms in (4) and induces a vector isometry. Explicitly, on $a=n(x),\,d=n(y),\,h_t=(x,t y)$ it sends
$$
     (a,d,h_t)\longmapsto
         (a+2h_b+n(b)d,\ d,\ h_t+(b,t)d).
$$
It preserves $a d-\sum_i h_{f_i}^2$ for an orthonormal transverse basis. This is the vector quadratic form up to the factor four. Interchanging the two halves also preserves the ten forms, using $G(t)^T=G(\bar t)$. Thus this graph and its seven columns are obtained from (5) by a change of Clifford frame. The transported kernel and residual line have exactly (2). This change of variables is in the algebraic classification of sources. It need not be a spacetime symmetry of the lattice.

Finally two different lines of null vectors cannot have their kernels in the same nine-space. The two kernels would intersect in dimension at least seven. Nonorthogonal null directions give intersection zero by the Clifford relation. For independent orthogonal directions the projector argument of section 4 on the full two chiral spin spaces gives intersection dimension four. Hence the null line in (2) is unique. For a fixed $L$ one may start with a fixed non-pure $z_0$ and choose all the frames independently of the solution columns. Equations (6) and the graph argument then fix every column after the constant orthogonal choice at $z_0$. This proves the theorem.

In particular the spaces in (2) form a 15-dimensional family, an open set in the projectivized rank-eight quotient over the eight-dimensional projective null quadric. The restriction $z_1^T\sigma(v)z_1\ne0$ matters. The nine-dimensional space obtained by adding a null quotient line does **not** satisfy (1) in another frame. See [exact coefficient and rank checks](check_extended_auxiliary.py).
