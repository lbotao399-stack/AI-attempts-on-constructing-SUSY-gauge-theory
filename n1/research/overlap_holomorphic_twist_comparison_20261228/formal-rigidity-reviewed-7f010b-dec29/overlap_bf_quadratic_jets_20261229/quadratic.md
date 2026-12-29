# All tree-closed quadratic jets in pure holomorphic BF

This calculation concerns *local operators*, including total derivatives. It uses the
relative complex of the pure vector multiplet at one point. Only the holomorphic
differential is invoked here. [The physical comparison](physical.md) has separate,
explicit hypotheses.

## Conventions

Use component squares, color metric $\delta$, $f_{abc}=\epsilon_{abc}$,
$f_{acd} f_{ace}=C_A\delta_{de}$ and $C_A=2$. This specifies the bracket tensor
and metric together. Put $D_i=\partial_{+\dot i}$, $i=1,2$ in order
$\dot+,\dot-$, $\epsilon^{12}=1$ and
$D^i=\epsilon^{ij}D_j$. In particular $D^iJ_i=D_2J_1-D_1J_2$.
The contraction in Budzik and Kulp (BK) (3.9), (3.35) and (3.36) has the
**lower index first**, $D_i F\,D^i H$. Raising the first index instead changes
the sign. In this note we use BK loop units. The conversion to the
Li, Liu and Chang (LLC) coupling and to native fields is below and in
[the comparison](physical.md). [Sources and versions](README.md) are pinned.

The ordinary jets $b^a_\alpha=D^\alpha b^a$ commute and
$c^a_\beta=D^\beta c^a$ anticommute. A multi-index superscript here means
ordinary derivatives in the two lower-index directions. Take polynomials of
finite order over $\mathbb C$ and impose constant color invariance. Omit $c_0$
in the relative alphabet. The odd derivation before restriction is
$$
 d_0 c^a=\tfrac12 f_{abc}c^bc^c,\qquad
 d_0 b^a=f_{abc}c^bb^c,\qquad [d_0,D_i]=0 .
$$
These are (3.34) for $C=c+\theta b$ with the odd parameter on the left.
After differentiating by Leibniz, the constant-ghost terms on a relative
polynomial give the infinitesimal color action and cancel for invariants.
We only drop them there. The absolute alphabet is useful for checking
individual color components. Projecting away $c_0$ on a noninvariant
intermediate expression can change the next operation.

## Classification

Let $R=\mathbb C[D_1,D_2]$. The invariant, length-two, tree-closed space is the
free $R$-module
$$
 R O\ \oplus\ R J_1\ \oplus\ R J_2\ \oplus\ R G,\qquad
 O=b^a b^a,\quad J_i=b^a c^a_{e_i},\quad G=c^a_{e_1}c^a_{e_2}.
 \tag{1}
$$
There are no relative tree boundaries into it. In each bidegree $(i,j)$ of total
jet order the dimensions for $bb,bc,cc$ are respectively
$1,\ \mathbf1_{i>0}+\mathbf1_{j>0},\ \mathbf1_{ij>0}$.

**Proof.** The complexified adjoint is the irreducible spin-one representation.
The sole invariant pair tensor is a multiple of the metric and there is no
invariant linear tensor. Since $d_0$ adds one letter this also proves the
boundary assertion. Encode the two sets of derivative indices by commuting
two-vector variables. Multiplication by their sum represents a total
derivative. Use a symmetric polynomial $S$ for $bb$, a polynomial $P$ with
$P(x,0)=0$ for $bc$, and an antisymmetric polynomial $A$ vanishing when either
input is zero for $cc$. Symmetrization and antisymmetrization use the factor
$1/2$. These encodings are injective by the even and exterior monomial bases.

In the next table the right hand column is the coefficient that must vanish
after polarizing three output letters. Overall nonzero constants are suppressed.

| Input | Output in variable order | Polynomial |
|---|---|---|
| $S$ | $c(x)b(y)b(z)$ | $S(x+y,z)-S(y,x+z)$ |
| $P$ | $b(x)c(y)c(z)$ | $P(x,y+z)-P(x+y,z)-P(x+z,y)$ |
| $A$ | $c(x)c(y)c(z)$ | $A(x+y,z)+A(y+z,x)+A(z+x,y)$ |

For example the $bc$ row has one positive term from splitting $c$, where the
two orderings cancel the factor $1/2$. Splitting $b$ gives the other two
terms with equal signs because both the color tensor and the ghosts reverse.
Similarly in the last row exchanging the two split ghosts gives equal terms,
and the minus from passing the first ghost is absorbed by antisymmetry of
$A$. The first row antisymmetrizes the two final boson indices against $f$.
Testing three distinct colors isolates a nonzero component of $f$ even for
repeated derivative indices. The displayed polynomials already vanish when
any ghost variable is zero. Thus checking the nonconstant ghost coefficients
is equivalent to the full identities.

Setting $y=0$ in the first row gives $S(x,z)=S(0,x+z)$. For the second fix
$T=x+y+z$ and put $F_T(y)=P(T-y,y)$. Then
$F_T(y+z)=F_T(y)+F_T(z)$. Differentiating in $z$ at zero shows that $F_T$ is
linear with polynomial coefficients in $T$. The two coefficients are free.
For the third put $F_T(y)=A(T-y,y)$. Skew symmetry gives
$F_T(T-y)=-F_T(y)$, reducing the third row to the same additive equation.
Now $F_T(y)=L(T)\cdot y$ with $L(T)\cdot T=0$. Since $T_1,T_2$ are coprime,
$L=H(T)(-T_2,T_1)$. This gives $A(y,z)=H(y+z)\det(y,z)$, where the symbol of
$G$ is half the determinant. Conversely all listed polynomials solve their
rows. Their coefficients are unique, proving freeness. $\square$

## Independent shifts and the one-loop action

Write
$$
 \mathcal D_{w,z}(F,H)=
 \int_{\substack{s,t\ge0\\s+t\le1}}
 \epsilon^{ij}D_i F((1-s)z+sw)\,D_j H(tz+(1-t)w)\,ds\,dt .
 \tag{2}
$$
The fields are formal series about the insertion. Expanding about $z$ and
$w$ gives the factorial $1/(m+n+2)!$ of BK (3.9), because the integral of
$s^mt^n$ is $m!n!/(m+n+2)!$. The tensor
$K_{ab}^{de}=f_{ard}f_{bre}=\delta_{ab}\delta_{de}-\delta_{ae}\delta_{bd}$
multiplies the following outputs, in input order $(a,z),(b,w)$.

| Pair | Output before color sum |
|---|---|
| $bb$ | $\mathcal D_{w,z}(c^d,b^e)-\mathcal D_{w,z}(b^d,c^e)$ |
| $bc$ | $\mathcal D_{w,z}(c^d,c^e)$ |
| $cc$ | $0$ |

The reversed order follows by graded symmetry. This is BK (3.11)–(3.14).
For ordinary input derivatives $\alpha,\beta$, choose $i\le\alpha,j\le\beta$
to hit the first output. The extra derivative indices are $i+j$ and
$\alpha+\beta-i-j$. The coefficient, before the displayed wedge, is
$$
 \binom{\alpha}{i}\binom{\beta}{j} M(|i|,|j|,|\alpha-i|,|\beta-j|),\qquad
 M(a,b,c,d)=\int_\Delta(1-s)^a s^b t^c(1-t)^d\,ds\,dt .
$$
Writing $u=1-s-t$ and expanding $(t+u)^a(s+u)^d$ gives
$$
 M=\sum_{k=0}^a\sum_{l=0}^d
 \binom ak\binom dl\frac{(b+l)!(c+k)!(a-k+d-l)!}{(a+b+c+d+2)!}.
$$
An independent evaluation starts at $\alpha=0$. Integration first over $s$
gives $\binom{\beta}{j}/[(|\beta|+2)(|j|+1)]$. The next derivative on the
first input is the total derivative less that derivative on the second input,
by joint translation in (2). This is BK (B.1)–(B.6) with matter deleted.

Two consequences hold at every order of the input jets.

1. $d_1$ commutes with both translations. Moreover $d_1^2=0$ on **all pairs**,
   including nonclosed ones. For $bb$, interchange $s,t$ and the endpoints of
   (2) on two ghosts. The wedge sign cancels the ghost sign and
   $K_{ab}^{de}=K_{ba}^{ed}$. Thus $d_1(c^d(z)b^e(w))=d_1(b^d(z)c^e(w))$.
   The two $bb$ channels cancel after the outer derivatives and integral.
   For $bc,cc$ the second action vanishes by the table. On longer words the
   analogous assertion fails, as [the quartic check](fans.md) illustrates.
2. On (1) the differential is exactly
   $$
   d_1 O=C_A(D_2J_1-D_1J_2),\qquad
   d_1 J_i=\tfrac{C_A}2 D_iG,\qquad d_1G=0 .
   \tag{3}
   $$
   The two $bb$ terms add at zero shifts and the mixed derivative of $c$
   drops out. The two input allocations in $b\,D_ic$ weigh $1/3$ and $1/6$.
   Each gives the same $D_iG$ after the ghost and wedge signs.
   In particular the factor $1/2$ in the second arrow is essential.

## Perturbative scope and cohomology

The pure interaction is cubic. By LLC Proposition 4.5 and Lemma 4.6, a
positive-order $n$ fan needs $n+1$ distinct insertion letters. Thus no
$d_{n\ge2}$ acts on pairs, even with separately differentiated inputs.
Similarly the marked product of **two single letters** agrees with their
ordinary product. At one loop the only graph requires a derivative on what
remains of the first insertion, which is empty. At two loops at most two
$b$'s are available. If both are used no field survives, so all momenta that
differentiate surviving outputs vanish. Every term in LLC (6.33) then
vanishes, also after displaced-input differentiation. Higher orders are
excluded by (6.30). This argument does not apply to a product of two pairs.

On (1) write $d=h d_1$ with formal loop variable $h$. This follows after
tree restriction and uses no analytic convergence assumption. The two
nonzero scalar factors in (3) leave the Koszul calculation unchanged. The
first arrow has zero kernel. The middle kernel is freely generated by
$K=D_2J_1-D_1J_2$ since $D_1,D_2$ are coprime. The last image under $d_1$ is
$(D_1,D_2)G$. Thus for $d_1$ only the undifferentiated $G$ remains. With
$U=R[[h]]$ the cohomology for $d$ has the two summands
$$
 (U/hU)K\quad\oplus\quad \big(U/h(D_1,D_2)U\big)G .
$$
Inverting $h$ leaves $\mathbb C((h))G$. Keeping $h$ formal without inverting
it retains torsion. In the full relative polynomial complex $G$ itself still
cannot be a boundary. A tree preimage would be invariant linear. A one-loop
preimage would have to be $bc$ of jet degree $(0,0)$, which is excluded.
Higher fans raise the two derivative counts by $(n,n)$, already exceeding
$(1,1)$. This last argument also works coefficientwise for Laurent series.
It does not compute cohomology on arbitrary words.
