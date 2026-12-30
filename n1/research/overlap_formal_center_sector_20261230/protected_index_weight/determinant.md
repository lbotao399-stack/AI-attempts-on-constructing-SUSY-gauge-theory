# Changing index by changing a set of links

Take A = `n1/research/overlap_adjoint_20261205` and
F = `n1/research/overlap_d11_nonexact_center_flux_20261226` at
`2132234d97c878a75827fbc268fe8642d228f42d`. Use F/anchors.md 4–52,
the corrected support, four AP spin cuts and the original oriented
half-overlap. Write $s_X=\dim_{\mathbb C}\ker D_X/2$ and $H_j(X)$
for the product after skipping $j$ singular values counted once per
skew pair. At zero mass $H_h=c_h=[m^h]\operatorname{Pf}(CD_m)$,
where $h$ is the fixed parity. The letter $m$ below counts changed
links. Both endpoints use the same $B$.

## The comparison

Suppose $U,V$ are admitted and agree outside a set $S$ of $m\ge1$
fundamental links. No path in the positive support between them is
assumed. Suppose $s_U=r=h+2$ and
$\nu_U=\operatorname{Tr}\Gamma(1-D_U)=2\chi r$ with $\chi=\pm1$.
Let $s_V=h$ and $\nu_V=2\tau h$, taking either $\tau$ at $h=0$.
Thus $U$ carries the protected quartet and $V$ is minimal.

For $\omega=\pm1$ put
$$
 M_\omega=(1-\omega\Gamma)/2,\qquad
 K=K_S=e^{-\kappa d_N(\cdot,S)},\qquad
 t_j=s_j^\downarrow(D_V^+ M_\omega K).
$$
Distance is from the nearest endpoint of a link in $S$, in the
periodic graph metric. $D^+$ is the inverse on the orthogonal kernel
complement and zero on the kernel. In this note $s_j^\downarrow$
counts **complex** singular values with multiplicities, in decreasing
order. Define a price and a local squared norm by
$$
 \mathcal P_{S,\omega}(V)=
   \prod_{j\ge1}(1+C_0 e^{-c_0j/m}t_j^2)^{1/2},\qquad
 J=\sum_jt_j^2=\|D_V^+ M_\omega K\|_{\rm HS}^2.                     \tag{D1}
$$
Zero padding is harmless. Define $\mathcal P_S$ by omitting $M_\omega$.
It bounds either directional price by the contraction principle since
$M_\omega$ commutes with $K$.

Let $\Pi_X$ project onto $\ker D_X$. For an endpoint $X$ and sign
$\omega$ let $E_X$ be an orthonormal frame of
$\operatorname{ran}(M_\omega\Pi_X)$ and define
$$
 F_{S,\omega}(X)=
 \min\left(1,C_*^{d}\sqrt{\det(E_X^\dagger K^2 E_X)}\right),
 \qquad d=\dim_{\mathbb C}\operatorname{ran}(M_\omega\Pi_X).
$$
The empty determinant is one. With fixed constants given below,
$$
 \boxed{\begin{aligned}
 H_r(U)&\le c_h(V)\, F_{S,\chi}(V)\,\mathcal P_{S,\chi}(V),\\
 c_h(V)&\le H_r(U)\, F_{S,\tau}(U)\,\mathcal P_{S,\tau}(U).
 \end{aligned}}                                                     \tag{D2}
$$
At $h=0$ one may take $\tau=\chi$. In the forward direction
$F=1$ except for an odd change of sign, $\tau=-\chi$ and $h=1$.
Then $d=2$, so
$$
 F_{S,\chi}(V)\le \tfrac12 C_*^2\|K_S\Pi_V\|_{\rm HS}^2 .
$$
In particular if $\sum_S K_S^2\le C I$ over a collection of masks,
the sum of these factors at the **same** $V$ is bounded. Translates
of a fixed finite mask have this property by summability of the
exponential. In the reverse direction an opposite-sign change
has $d=2r$. The estimates do not require a positive lower bound
on the first nonzero singular value of either endpoint.

The incoming estimate A/local_quartet_contact_mass.md 33–70 handles
invertible thermal inputs under a weighted inverse-column bound.
Here the comparison includes the odd kernel, uses only the relevant
chirality, and gives a separate price for each singular direction.
The constants do not include any probability of realizing a change.

## Locality in singular values

We use A/marked_locality.md 16–90 and
A/overlap_occupied_rotation_dec24.md 101–114. The six commutator
bounds are unchanged for corrected faces and four real AP signs.
Set
$$
 q=1023/1024,\quad \kappa=-\log(q)/8,\quad \theta=\sqrt q,\quad
 c_0=-\log(\theta)/48,\quad C_*=\frac{e^{2\kappa}}{1-\theta},
 \qquad C_0=C_*\theta^{-2}.
$$
Then with $\Delta=D_U-D_V$,
$$
 \|K^{-1}\Delta K^{-1}\|\le C_*,\qquad
 s_j^\downarrow(K^{-1}\Delta K^{-1})\le C_0 e^{-c_0j/m}.             \tag{D3}
$$
The same bounds hold when $U$ is replaced by a complex deformation
of $V$ supported on $S$ in the tube of A/marked_locality.

Indeed at both ends $\|H\|\le16$ for the Hermitian Wilson stencil
or its complex continuation, and $\|1-H^2/256\|\le q$. In the
series for $D$ the difference of the terms indexed by $n\ge0$,
after cancellation of the common identity, has norm at most $q^n$.
Each term is a polynomial of degree $2n+1$ in $H$, times chirality
on the left. Its difference has both ends within $2n+1$ steps of
$S$ by telescoping the powers. After the two weights its norm is
at most $e^{2\kappa}\theta^n$.

Truncating to $0\le n<k$ gives difference rank at most $48mk$.
For $k>0$ all the columns, before the common left multipliers,
lie in the sum of
$H_U^\ell\operatorname{ran}(H_U-H_V)$ for $0\le\ell<2k-1$.
The range of the stencil difference lies on at most $2m$ sites,
with twelve complex coordinates each. This rank argument is
independent of the number of sites in an enlarged patch. Taking
$k=\lfloor(j-1)/(48m)\rfloor$ and bounding the remaining tail
proves (D3), including $k=0$.

For use with (D3), if $s_j^\downarrow(L)\le l_j$ for a decreasing
list and $T$ has decreasing singular values $t_j$, then
$$
 |\det(I+T^\dagger L T)|\le\prod_j(1+l_j t_j^2).                   \tag{D4}
$$
The matrix $L$ need not be self-adjoint. By expansion in exterior
traces, $|\det(I+B)|\le\prod_j(1+s_j^\downarrow(B))$.
Taking the operator norm on each exterior power of $T^\dagger L T$
bounds the product of its largest $k$ singular values by
$\prod_{j\le k} l_jt_j^2$ for every $k$. For a decreasing list
$b_j\ge0$ the sum $\sum_j(\log b_j-y)_+$ is the maximum over
prefixes of $\log(\prod_{j\le k}b_j)-ky$, including the empty
prefix and using $\log0=-\infty$. Compare these sums and integrate
against $e^y/(1+e^y)^2\,dy$ over the real line to get (D4).

## A determinant on the chirality without the protected kernel

Use A/measure_and_chiral.md 25–110 and A/spectral_mass.md 19–96.
Fix $M=M_\omega$ and on its range put
$$
 A_X= M D_X M = M D_X^\dagger D_X M \quad\text{for real admitted }X .
$$
Indeed $\Gamma D\Gamma=D^\dagger$ and
$\Re D=D^\dagger D$ by the overlap circle. The equality of the
two expressions uses compression. $A_X$ is positive semidefinite,
its kernel is $\operatorname{ran}(M\Pi_X)$ and
$$
                \det{}'_{\mathbb C} A_X= H_{s_X}(X)^2 .            \tag{D5}
$$
For each conjugate pair of nonreal eigenvalues $z,\bar z$ of $D$
of common multiplicity $b$, chirality interchanges the eigenspaces.
Each chirality therefore sees $b$ eigenvalues $|z|^2$ of $D^\dagger D$.
Their product is $|z|^{2b}$, exactly the square of this pair's
contribution to the reduced Majorana product. Unit eigenvalues
cost one. This argument applies also at accidental zeros.

More generally, let $Y$ have all its kernel in chirality $\omega$
(including empty kernel), while $X$ has arbitrary kernel. On
$\operatorname{ran} M$ split off the isometry $E_X$ and write $R$
for an orthonormal frame of its orthogonal complement there. Put
$B=R^\dagger A_X R>0$. The block determinant inequality gives
$$
 \det A_Y\le
    \det((D_Y E_X)^\dagger D_Y E_X)\,\det(R^\dagger A_Y R).
$$
The square root of the first determinant is a column volume.
It is at most one since $D_Y$ is a contraction. Also $D_X E_X=0$,
so (D3) bounds it by $C_*^d\sqrt{\det(E_X^\dagger K^2E_X)}$.
For the second determinant, dividing by $\det B$ gives
$\det(I+T^\dagger L T)$ with
$$
 T=K R B^{-1/2},\qquad L=K^{-1}(D_Y-D_X)K^{-1}.
$$
Since $TT^\dagger=K M(D_X^\dagger D_X)^+M K$,
normality identifies the singular list of $T$ with that of
$D_X^+ M K$, up to zeros. Apply (D4) and (D5).
Taking $(Y,X,\omega)=(U,V,\chi)$ and then $(V,U,\tau)$ proves
both inequalities (D2). This also proves the one-way result with
$H_{s_X}$ for **any** comparator $X$, including extra zeros.

## Price at a given rank

For every $k\ge1$,
$$
 \mathcal P_{S,\omega}
 \le (1+C_0 J/k)^{k/2}
     \exp\!\left(\tfrac12 C_0\sum_{j>k}e^{-c_0j/m}t_j^2\right),
 \qquad
 \log\mathcal P_{S,\omega}\le C m[1+\log^2(1+J/m)].                 \tag{D6}
$$
The first bound is the arithmetic-geometric mean inequality.
For the second use $t_j^2\le J/j$. Up to $m$ use
$1+C_0J/j\le(m/j)(1+C_0J/m)$ and $m!\ge(m/e)^m$. Beyond $m$
bound each logarithm by $\log(1+C_0(J/m)e^{-c_0j/m})$.
Split at $j=\lceil (m/c_0)\log(1+C_0J/m)\rceil$ and sum the
geometric tail. In particular a bounded weighted tail after $k$
costs only a polynomial in the first $k$ directions, of degree
$k/2$ in $J$. If only a tail operator bound $t_{k+1}\le L$ is
available the tail exponential is at most $\exp(Cm L^2)$.
These bounds also hold without a chirality restriction.

## Holomorphic estimate at the real minimal endpoint

At $V$ take $M=M_\tau$ opposite its protected chirality, using
either choice if $h=0$. For links $e\in S$ put
$V_e(z)=V_e\exp(zX_e)$ with $X_e\in\mathfrak{su}(2)$ and
$\max_e\|\operatorname{ad} X_e\|\le L/\sqrt{\beta}$, $\beta>0$.
Leave all other links fixed. Use the inverse on backward hops
and the series of A/marked_locality.md 25–90. On the disk
$$
       |z|\le R_0=\frac{\sqrt\beta}{2048(1+L)}
$$
the adjoint exponent norm is at most $1/2048$ simultaneously
on every link. The Wilson bound used in (D3) holds with slack.
For $C_\tau=C|_{\operatorname{ran} M}$ in inherited orthonormal
coordinate order put
$$
 f(z)=\frac{\operatorname{Pf}\!\left(C_\tau M D(V(z)) M
                                   |_{\operatorname{ran} M}\right)}
            {\operatorname{Pf}(C_\tau A_V)} .
$$
The quotient is holomorphic on a neighborhood of this disk,
$f(0)=1$, and
$$
 \boxed{\qquad |f(z)|\le\mathcal P_{S,\tau}(V),\quad
 |f(t)|=c_h(V(t))/c_h(V)\quad(t\text{ real in the disk and admitted}).\qquad}
                                                                      \tag{D7}
$$
On the complex disk the compression uses $D$, with **no adjoint
depending on $z$**. Its charge product is skew by holomorphic
continuation of the real identity. Squaring the Pfaffian quotient
gives the determinant ratio. Apply (D4) exactly as above with
$E_V$ empty and (D3) on the disk. On its real diameter the
Wilson gap persists by the same series bound, so the index stays
fixed. At an admitted real endpoint any extra kernel must include
opposite chirality, in which case both sides of the real equality
are zero. Otherwise (D5) proves that equality. In fact $f(t)$ is
nonnegative on the real diameter since the compressed skew
Pfaffian divided by $\operatorname{Pf} C_\tau$ is nonnegative.
For a positive definite compressed matrix this follows by the
line to the identity preserving skewness and reality, and the
singular case follows by continuity. No physical gauge density
or collar cutoff has been continued to complex fields.

## A comparison without inverse hypotheses

A useful alternative, also for fields of arbitrary nullity, is
$$
 \mathcal W_{S,\omega}(X)=\sqrt{\det_{\mathbb C}(A_X+K^2)}
                \quad\text{on }\operatorname{ran}M_\omega .
$$
This is the modulus of a skew principal Pfaffian with the same
charge orientation and an auxiliary diagonal insertion. It is
a polynomial in matrix entries up to the fixed orientation.
It does not change the original law. For arbitrary admitted
$U,V$ agreeing off $S$,
$$
 e^{-Cm}\mathcal W_{S,\omega}(V)
 \le\mathcal W_{S,\omega}(U)
 \le e^{Cm}\mathcal W_{S,\omega}(V).                               \tag{D8}
$$
Indeed $A_X+K^2\ge K^2$ there, so
$\|K(A_X+K^2)^{-1/2}\|\le1$. Use (D3) and (D4) in either
direction, with the same $K^2$ inserted at the two ends, and
sum $\sum_j C_0 e^{-c_0j/m}\le C m$.
In particular $H_r(U)\le \mathcal W_{S,\chi}(U)$ in (D2).

For an exact expression let $P$ project in this chiral space
off the columns of $K E_X$. Then
$$
 \mathcal W_{S,\omega}(X)
 =H_{s_X}(X)\sqrt{\det(E_X^\dagger K^2 E_X)}
       \sqrt{\det(I+P K A_X^+ K P)} .                              \tag{D9}
$$
In the splitting $[E_X,R]$ the first diagonal block is
$E_X^\dagger K^2 E_X$, invertible since $K>0$. Its Schur
complement is $B+R^\dagger K P K R$. Factor out $\det B$ and use
Sylvester's identity. All empty cases follow with determinant one.

These are endpoint comparisons. An integrated bound still needs
control of which masks are available, the cost in the actual
gauge density, and the measure and multiplicity of repaired
endpoints. Neither (D2) nor (D8) gives such control by itself.

## Opposite-sign weight on the disk

Assume $h=1$ and $\tau=-\chi$. Use $M=M_\chi$ on the **same**
chiral space as the first inequality of (D2), now containing
the two complex zero modes of $V$. Use the disk of (D7), and set
$$
 \begin{aligned}
 g(X)&=\tfrac12 \operatorname{Tr}(K^2\Pi_X),\\
 p(z)&=[y]\operatorname{Pf}\left(
   C_\chi\big(M D(V(z)) M + y K^2\big)|_{\operatorname{ran}M}\right),
 \quad p(0)\ne0,\qquad f_1(z)=p(z)/p(0).
 \end{aligned}
$$
Here $y$ is only an auxiliary coefficient variable.
With $J,\mathcal P=\mathcal P_{S,\chi}(V)$ taken on this chirality,
$$
 \boxed{\begin{aligned}
 |f_1(z)| &\le C(1+J)\mathcal P\le C N^4\mathcal P^3
                      && (|z|\le R_0),\\
 f_1(t) &= \frac{g(V(t))c_h(V(t))}{g(V)c_h(V)}
                      && (t\text{ real in the disk and admitted}).
 \end{aligned}}                                                     \tag{D10}
$$
Indeed throughout the real diameter the index cannot change. At
minimal nullity $E_X^\dagger K^2 E_X=g(X)I_2$ on this kernel
by quaternionic symmetry, and $g(X)>0$ since $K>0$. The leading
power in $\det(A_X+yK^2)$ is
$y^2 g(X)^2 H_h(X)^2$ by the block expansion at zero. For $y>0$
the Pfaffian has the fixed orientation of $\operatorname{Pf} C_\chi$
as in (D7), so the linear coefficient divided by that sign is
$g(X)c_h(X)$. At larger nullity the index forces at least four
complex kernel coordinates in this chirality. Both the linear
coefficient and $c_h$ vanish. These statements give the real
formula and $f_1(0)=1$.

For complex $z$ write $A(z)+yK^2=A_V+K L K$ on this chiral space.
By (D3) and singular-value perturbation,
$s_j^\downarrow(L)\le C_0 e^{-c_0j/m}+|y|$.
Use a singular value decomposition $L=U_1\Lambda U_2^\dagger$.
The absolute determinant is at most the geometric mean of
$$
              \det(A_V+K U_i\Lambda U_i^\dagger K),\qquad i=1,2.
$$
This is the column-volume inequality for the two matrices obtained
by stacking $A_V^{1/2}$ over $\Lambda^{1/2} U_i^\dagger K$.
By the positive block determinant inequality the kernel factor in
either bound costs at most $\|L\|^2 g(V)^2$. The complementary
block costs at most
$$
 c_h(V)^2\prod_j(1+(C_0 e^{-c_0j/m}+|y|)t_j^2)
 \le c_h(V)^2\mathcal P^2 e^{|y|J}
$$
by (D4). Taking the Pfaffian modulus and using the Cauchy
coefficient bound on $|y|=(1+J)^{-1}$ proves the first bound.
The second follows from $J\le 12N^4 t_1^2$ and
$1+C_0e^{-c_0/m} t_1^2\le \mathcal P^2$.
Thus a polynomial bound for the price suffices for a polynomial
bound on the complex disk, however small the real kernel weight
$g(V)$ is. The forward factor $F_{S,\chi}(V)$ in (D2) is at
most $C_*^2 g(V)$. The weight under a real integral then belongs
to the actual endpoint and can be summed over masks as above.
