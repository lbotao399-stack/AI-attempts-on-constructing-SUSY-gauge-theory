# The flavor threshold of the massless constant-mode integral

We evaluate the missing factor in [the signed denominator](sqcd_stability.md). First we give a recursive power count for any compact Lie algebra and **any finite unitary matter space**. The recursion treats unbroken gauge groups and matter escape simultaneously. For fundamental pairs it closes in terms of ranks. This is a fixed-box weak-coupling result. The threshold obtained here concerns the finite-dimensional integral and has no proposed interpretation as an edge of a four-dimensional conformal window.

## 1. A recursive volume rule

Use $\mathcal A(B,z)$ in [Tubes (1)](sqcd_tubes.md#1-the-comparison-on-the-lie-algebra), with $E$ now allowed to be any unitary module and its moment defined by the same Hermitian formula. Write $d=\dim\mathfrak g$, $n=\dim_\mathbb C E$, $D=4d+2n$ and
$$
    H_{\mathfrak g,E}(R)=\int_{\|(B,z)\|\le R} e^{-\mathcal A(B,z)}\,dB\,dz .
$$
We compute a nonnegative integer pair $(e,l)$ giving
$$
   H_{\mathfrak g,E}(R)\asymp R^e(1+\log R)^l,\qquad
      J(g)=g^{2d+n} H_{\mathfrak g,E}(g^{-1/2}),\qquad R\ge2.        \tag{1}
$$
The last identity follows by substituting $\sqrt g$ times every coordinate. Fixed positive coefficients on the three terms in $\mathcal A$ give the same pair, by a fixed dilation and comparison. The power and log pairs add on independent direct products by squeezing the ball between product balls. Equivalent invariant metrics give the same estimates when changing the metric of a Lie algebra, using equivalence also on its dual for the moment.

First remove the free directions
$$
    \mathfrak a=\{X\in Z(\mathfrak g): XE=0\},\qquad E_{\rm f}=E^{\mathfrak g}.
$$
Use their orthogonal complements as the reduced pair. Add $4\dim\mathfrak a+2\dim_\mathbb C E_{\rm f}$ to the reduced power and leave its logarithm unchanged. These are exactly absent variables of the indicated types and the two complement restrictions introduce no further free directions. The zero pair has $(e,l)=(0,0)$.

On a reduced pair consider the following two types of points on the zero set in $1\le\|(B,z)\|\le2$.

* **A nonzero commuting quadruple $B^0$.** Let $\mathfrak k$ be its centralizer, $E_0$ the common kernel of its actions, $s=\dim\mathfrak k$, $n_0=\dim_\mathbb C E_0$. With $(e',l')$ the pair of $(\mathfrak k,E_0)$, enter the score
$$
                 (e'-2(d-s)-2(n-n_0),\ l').                       \tag{2}
$$
  It is enough to enter one score for each such $B^0$, since $z=0$ is always an allowed choice. Every nonzero $B^0$ can be rescaled into the interior of the annulus.
* **Vanishing $B$ and a nonzero moment zero $z^0$.** Let $\mathfrak h=\mathfrak g_{z^0}$, $b=d-\dim\mathfrak h$ and $N=(\mathfrak g_{\mathbb C}z^0)^\perp$ in $E$. With $(e',l')$ the pair of $(\mathfrak h,N)$, enter
$$
                             (e'-4b,\ l').                         \tag{3}
$$

Take the largest score in lexicographic order. A positive first coordinate gives that pair, a zero first coordinate gives $(0,l_{\max}+1)$ with $l_{\max}$ from the maximizing score, and negative or no scores give $(0,0)$. The recursion terminates because the reduced input has no ineffective central direction and no fixed matter. In (2) either $s<d$ or $n_0<n$, and in (3) $b>0$. There are only finitely many possible scores by induction on $D$, whether or not the orbit types have been enumerated. To specify an answer by this rule one must determine which scores occur.

## 2. Proof at a commuting quadruple

The following are local estimates on an annulus **before** multiplying its coordinates by $R$. At the quadruple $B^0$ the infinitesimal orbit in $(\mathfrak k^\perp)^4$ has dimension $d-s$. The linearized commutator map on this space is injective perpendicular to that orbit. Indeed simultaneously diagonalize the four commuting skew adjoint actions. On each joint nonzero weight the differential is wedge with a nonzero four-vector, with kernel exactly the multiples of that vector. In a neighborhood remove the $d-s$ orbit coordinates by a local group slice, acting also on $z$. Use the inverse function theorem with the orthogonal complement at $B^0$. The Jacobian is bounded above and below on a smaller chart.

Write $B=B^0+A+Y$ with $A\in\mathfrak k^4$ and $Y$ in the perpendicular space just described, of dimension $3(d-s)$. Write $z=z_0+\xi$ in $E_0\oplus E_0^\perp$. For small $A,Y$ and bounded $z$,
$$
  \mathcal A_{\mathfrak g,E}(B,z)\asymp
    \|Y\|^2+\|\xi\|^2+\mathcal A_{\mathfrak k,E_0}(A,z_0).           \tag{4}
$$
For the commutator the orbit-perpendicular differential lies in $\mathfrak k^\perp$, perpendicular to $[A,A]$ in $\mathfrak k$, and the errors are $O((\|A\|+\|Y\|)\|Y\|)$. For matter the leading terms $B^0\xi$ and $A z_0$ are orthogonal and the former controls $\xi$. The error $A\xi$ is small relative to $\xi$ and $Yz$ is controlled by the first term of (4). Finally $\mu(z_0)$ is fixed by the generated torus, hence lies in $\mathfrak k$, and differs from $\mu(z)$ by $O(\|\xi\|)$. This proves both bounds, with successive use of the preceding terms where their constants are large.

At scale $R$ the annulus has Jacobian $R^D$ and the exponential cost is $R^4\mathcal A$. Each quadratic normal gives $R^{-2}$. The residual integral is bounded by a constant times $R^{-4s-2n_0}H_{\mathfrak k,E_0}(C R)$, by a fixed dilation. Thus the score for the shell is (2). On a small chart with $z_0$ centered at zero and the scaled quadruple in the interior, all residual coordinates contain a small ball, giving the reverse bound with $c R$. The group orbit has fixed positive chart volume in these units.

## 3. Proof at a moment zero

Write $T=\mathfrak g z^0$ over the reals and use the real metric of $E$. Because $\mu(z^0)=0$ the imaginary parts of $(Xz^0)^\dagger Yz^0$ vanish by the bracket formula. Thus $T$ and $iT$ are perpendicular and $E=T\oplus iT\oplus N$ over the reals, with $\dim_\mathbb C N=n-b$. Let $\mathfrak m=\mathfrak h^\perp$ and remove the $b$ matter orbit directions by the slice
$$
      z=z^0+u+i t,\quad u\in N,\quad t\in T,\qquad
             B=A+Y,\quad A\in\mathfrak h^4,\quad Y\in\mathfrak m^4 .
$$
As in [Higgs limit](higgs_limit.md) one uses a common rotation of $B$ and $z$ and bounded chart Jacobians. The $\mathfrak m$ component $\eta$ of $\mu(z)$ is a coordinate in place of $t$, since its differential pairs with $X$ by a nonzero constant times $\langle X z^0,t\rangle$. This change is equivariant for the stabilizer, with $t=t(u,\eta)$ smooth and $t(0,0)=0$. Its $\mathfrak h$ component is **exactly** $\mu_{\mathfrak h}(u)$: $\mathfrak h$ kills $z^0$, preserves $T$ and $N$, and $T$ is isotropic for the imaginary part, so the moment on $iT$ vanishes there.

In a small chart one has
$$
     \mathcal A_{\mathfrak g,E}(B,z)\asymp
         \|Y\|^2+\|\eta\|^2+\mathcal A_{\mathfrak h,N}(A,u).        \tag{5}
$$
In $Bz$ the $T$ projection controls $Y$ by the injectivity of $Y\mapsto Yz^0$ on $\mathfrak m$, up to $O((\|u\|+\|t\|)\|Y\|)$. The $N$ projection then controls $Au$. For the reverse inequality $A t$ is controlled by $C(\|Au\|+\|\eta\|)$ by differentiating stabilizer equivariance of $t(u,\eta)$ and using bounded $A$. This detail prevents an unweighted $\|u\|^2$ error on a flat slice. The bracket with at least one $Y$ costs $C\|Y\|$ in norm. This proves (5).

There are now $5b$ real quadratic directions and $b$ orbit coordinates. Multiplying the shell Jacobian, $R^{-10b}$ for the quadratic directions and $R^{-(D-6b)}$ for the residual rescaling leaves $R^{-4b}$. The same lower estimate on a smaller box holds. This gives (3).

A finite chart cover of the compact zero set in the annulus and exponential suppression off it give the upper bound from the largest score. A single maximizing interior chart gives its lower bound. In using either argument, the constants in the residual potentials can be changed by fixed dilations and the induction hypothesis. Dyadic summation proves the rule, since a shell of order $(\log R)^{l'}$ gives one more logarithm, while a negative power is summable. This proof gives two-sided power and log estimates, without assuming a common leading coefficient for different strata.


## 4. All ranks and flavor numbers for paired quarks

For $G=SU(c)$ with $c\ge2$ or $G=U(c)$ with $c\ge1$, take $f\ge1$ copies of the defining representation and its dual. Let $\delta=1$ for $SU$ and $0$ for $U$. Then $d=c^2-\delta$, $n=2cf$. Put
$$
                          E_* =2n-6d=4cf-6d .
$$
The answer is
$$
  \boxed{\displaystyle e=\max(0,E_*),\qquad
     l={\bf1}_{E_*=0}+{\bf1}_{G=U(1),\, f=1}.}                     \tag{6}
$$
The two log cases in the formula are disjoint. The equality $E_*=0$ occurs for $SU(3)$ with four pairs, and $U(c)$ for even $c$ with $3c/2$ pairs. Indeed the special unitary equality implies $c\mid3$.

*Proof.* Use simultaneous induction in $c$. With no matter the input is [the pure matrix integral](matrix.md), with power zero for $SU(j)$ and just one logarithm for $j=2$. The $U(j)$ answer for $j\ge1$ adds four to that power. Empty groups have zero algebra and all remaining matter is free.

For (2) diagonalize $B^0$ and let $m<c$ be its common kernel dimension on the defining module. Write $q_1,\ldots,q_k$ for the multiplicities of the distinct **nonzero** joint eigenvalue vectors, so $\sum q_j=c-m$ and $s=m^2+\sum q_j^2-\delta$. For a trace constraint there must be at least two such vectors. The common matter kernel consists of the $m$-block pairs. The residual algebra and matter give $U(m)$ with $f$ pairs if $m>0$, the pure $\mathfrak{su}(q_j)$ factors, and $k-\delta$ free real central generators. In the special unitary case the scalar trace of the $m$ block can be compensated on a nonzero block. This is an algebra decomposition with equivalent invariant metrics, which suffices by section 1. Hence the first score is
$$
 4(k-\delta)-2(d-s)-4f(c-m)+\max(0,4mf-6m^2).                     \tag{7}
$$
When the last term vanishes this is strictly negative except at $U(1), f=1$. Indeed $k\le c-m$, $f\ge1$ and $d-s\ge2m(c-m)$, with an additional strictly positive contribution if $k>1$. In the exceptional case the score is $(0,0)$.

When the last term is positive, $m>0$. For $3m/2\le f\le3c/2$ the expression is linear. Its lower-end value is strictly negative by the same bound and its upper-end value is bounded above by $4k-6(c-m)^2<0$. For $f\ge3c/2$ subtract $E_*$ from (7). The difference is already strictly negative at the endpoint and decreases with $f$. In particular **every** commuting score is strictly below the proposed power except for the stated zero score. The argument only required $k\ge1$ even with $\delta=1$. This extra observation will allow central nonidentity group holonomies.

For (3) write the matter as a $c\times f$ matrix $Q$ and an $f\times c$ matrix $\widetilde Q$. The moment equation is
$$
               QQ^\dagger-\widetilde Q^\dagger\widetilde Q=a\,1_c,
$$
where $a=0$ for $U(c)$. If $a\ne0$ one matrix has full rank, requiring $f\ge c$. If $a=0$, the supports coincide and their common dimension is $1\le r\le\min(c,f)$. All such ranks occur by using the same positive diagonal submatrix for both fields. The stabilizer of the two maps fixes the support pointwise. In particular for full support or for $r=c-1$ in $SU(c)$, its Lie algebra is zero. In this case $N$ has $n-d$ complex singlets and (3) has score $(E_*,0)$.

For $r<c$ with nonzero residual algebra put $j=c-r$. The stabilizer is of the same family and size $j$, and $b=2cr-r^2$. Its module $N$ contains $f-r$ pairs on the $j$ block and $2fr-r^2$ complex singlets. Indeed restrict the ambient module to the stabilizer and subtract the complexified orbit module $(\mathfrak g/\mathfrak h)_{\mathbb C}$. The off-diagonal gauge blocks subtract $r$ pairs and the diagonal complement subtracts $r^2$ singlets. The isotropic orbit argument of section 3 makes this subtraction valid even if some of the restricted irreducibles are equivalent. The first score becomes
$$
    A(r)+ e(G(j),f-r),\qquad A(r)=2r(r+2f-4c).                     \tag{8}
$$
If $f=r$ the answer is negative, since $A(r)=2r(3r-4c)\le-2r(c+3)$ and the pure residual power is at most four. Otherwise the induction formula applies. The strictly convex quadratic $A$ has endpoint values $0$ and $4cf-6c^2$ on $[0,c]$. Thus $A(r)<\max(0,E_*)$ for interior $r$. Also
$$
    A(r)+4(c-r)(f-r)-6((c-r)^2-\delta)=E_* .
$$
Consequently a **positive** residual power gives precisely $E_*$ with residual logarithm zero. When $E_*\ge0$, $f\ge c$ and every such proper nonzero rank has strictly positive residual power. The full-support score is then available. For $E_*<0$ all the matter scores are negative. The rule of section 1 proves (6).

For the two [matched SQCD prescriptions](sqcd_stability.md) with antiperiodic spin signs this evaluates the full signed normalization up to fixed factors,
$$
  Z\asymp Z_{\rm abs}\asymp
    g^{(3V-1)d-n-\max(0,n-3d)}(1+\log(1/g))^l .                   \tag{9}
$$
The one-loop subtractions and the orientation of the finite Pfaffian enter the passage to (9). Neither enters the recursion.

For orientation, the first $f$ giving a positive power of $R$ for $SU(2),SU(3),SU(4),SU(5)$ is $3,5,6,8$, respectively. $SU(2)$ with two pairs is on the integrable side. In the exceptional Abelian case the logarithm comes from large **gauge** coordinates and at $E_*=0$ it comes from large **matter** coordinates. The two associated probability laws will differ.


## 5. Orthogonal and symplectic quarks

The same result holds for the following models with their indicated conventions on $f$.

| Group | $c$ | Complex matter | $d$ | $n$ |
|---|---|---|---|---|
| $SO(c)$, $O(c)$ and finite covers with the pulled-back vector | $c\ge2$ | $f\ge1$ vectors | $c(c-1)/2$ | $cf$ |
| $USp(2c)$ | $c\ge1$ | even $f\ge2$ fundamental chirals | $c(2c+1)$ | $2cf$ |

For $USp(2c)$ a pair is the complexification of a realified fundamental. The even condition ensures the real form required for the spin integral. The homogeneous integral alone also admits odd $f$. For the orthogonal family $f$ counts single vector chirals. With these conventions,
$$
  e=\max(0,2n-6d),\qquad
  l={\bf1}_{n=3d}+{\bf1}_{\text{orthogonal},\ c=2,\ f=1}.          \tag{10}
$$
In the orthogonal family the equality case is odd $c$ with $f=3(c-1)/2$. In the symplectic family there is no integral equality. This agrees with $USp(2)=SU(2)$ after counting two fundamentals per pair. Finite covers here have the same algebra, and their possible distinct saddle multiplicities are a separate question. One needs a faithful gauge collar on the actual group as in Regulator.

Here is a derivation which also handles the joint **group** holonomies used below. Let $D_j$ be the dimension of the Lie algebra of size $j$ in the appropriate row. Realize the matter as a rectangular matrix $Z$ of columns. Its moment vanishes precisely when $ZZ^\dagger$ is real in the orthogonal case or commutes with quaternionic conjugation in the symplectic case. Indeed on Hermitian matrices conjugating by the indicated antiunitary is an orthogonal involution for the real trace metric. Its minus eigenspace is $i\mathfrak g$ in the defining representation. Hence the rank is $r$ or $2r$ respectively, with $r\le c$ and $r\le f$ or $2r\le f$. Every allowed $r$ occurs and the support admits an orthonormal real or quaternionic basis. The pointwise stabilizer of that support has size $j=c-r$ in the same family.

Subtract the orbit module as in section 4. The off-diagonal complexified gauge generators are $r$ or $2r$ copies of the smaller defining module by writing the block between the two supports and determining its reverse block by the invariant bilinear form. This gives

| Family | Remaining charged presentation on size $c-r$ | Extra complex singlets | $A(r)=$ twice the singlets minus $4b$ |
|---|---|---|---|
| Orthogonal | $f-r$ vectors | $rf-r(r-1)/2$ | $r(2f+r+3-4c)$ |
| Symplectic | $f-2r$ vectors | $2rf-r(2r+1)$ | $2r(2f+2r-8c-3)$ |

Here $b=D_c-D_j$. A size-one orthogonal group contributes only free matter. A vanishing stabilizer algebra always gives the score $(E_*,0)$. For $0<r<c$ both quadratics are strictly convex, are zero at $r=0$ and equal $E_*$ at $r=c$, and obey $A(r)+E_*'=E_*$ for the smaller presentation. If the smaller matter vanishes, the only positive pure residual power is four for $\mathfrak{so}(2)$, in which case $r=c-2=f$ and $A(r)=-r(r+5)$. In all other pure cases [Matrix](matrix.md) gives zero power. Thus exactly the same strict inequalities and conclusions for the matter scores follow by induction. At $E_*\ge0$ there are enough flavors for full support. In the symplectic case this proof uses only the ranks allowed by the number of columns.

For (2), the nonzero weights come in opposite pairs and the common kernel has real or quaternionic dimension $m<c$. This description works for a commuting group tuple as well, by using joint characters, taking the trivial character as the kernel, and allowing additional nontrivial sign characters. Decompose orthogonally into

* this common fixed block of size $m$,
* real or quaternionic nontrivial sign blocks of sizes $p_i$ with algebra of dimension $D_{p_i}$,
* pairs of nonreal character blocks of equal complex size $q_i$ with centralizer $\mathfrak u(q_i)$.

For commuting algebra elements omit the sign blocks. The description follows by diagonalizing commuting normal matrices, whose joint eigenspaces are exchanged by the real or quaternionic structure. In a conjugate pair the centralizer action on one block determines the other. Put $h=c-m$, so the last blocks cost $2q_i$ in orthogonal size or $q_i$ in symplectic size. Only the first block carries residual matter. The other blocks have total pure power $4k$ where $k$ counts conjugate pairs of blocks and size-two orthogonal sign blocks. Denote the total centralizer dimension by $s$. We have
$$
 \begin{array}{c|cc}
 &4k&d-s\\\hline
 \text{orthogonal}&\le 2h&\ge mh\\
 \text{symplectic}&\le 4h&\ge4mh .
 \end{array}                                                               \tag{11}
$$
The dimension losses already follow from the off-diagonal blocks to the fixed space. Splitting the orthogonal complement into two nonempty subblocks loses at least their product in addition. The bound to analyze is
$$
               e_m+4k-2(d-s)-2(n-n_0),                             \tag{12}
$$
where $n_0=mf$ or $2mf$, and $e_m$ is the smaller power with the same number of vectors. The empty block contributes zero.

When $e_m=0$, (11) gives strict negativity unless $m=0$, $f=1$, $d=s$ and the $4k$ bound is saturated. In the orthogonal family equality then requires $c=2$, and the remaining logarithm is zero. In the symplectic family it cannot happen, since every $\mathfrak u(q)$ block loses dimension. For $m>0$ and positive $e_m$, work on the linear piece starting at $3(m-1)/2$ or $3(2m+1)/2$, respectively. In the orthogonal case $m=1$ that endpoint is zero, where (11) gives a nonpositive bound. At the upper endpoint $3(c-1)/2$ or $3(2c+1)/2$ we obtain, respectively,
$$
           2h-2mh-3h(h-1),\qquad
           4h-8mh-6h(2h+1).
$$
These are strictly negative except possibly $m=h=1$ in the orthogonal case. There $k=0$ and the actual bound is strict. Interpolate as in (7), and subtract $E_*$ past the upper endpoint. This proves the required strict inequality throughout. In the orthogonal exception $c=2,f=1$ a nonzero commuting algebra element realizes the zero score. This proves (10), including the logarithms. Equation (9) holds with these values.

## 6. What the strict inequalities buy on the lattice

For any family in sections 4 and 5, write $\mathcal O$ for the flat links whose four holonomies act trivially on both the defining matter and the adjoint. For the faithful defining groups this is the site gauge orbit of the identity links. For a finite cover it can have additional components. The kernel on these representations is finite, so that $\mathcal O$ is compact smooth of dimension $(V-1)d$ by [Coupled box section 3](coupled_box.md#3-the-leading-coefficient).

Outside **any** open tube of $\mathcal O$ the integrals in [Stability](sqcd_stability.md) are little-oh of (9), also in absolute estimates with the allowed insertions. To see this, at any other flat tuple use [Tubes (7)](sqcd_tubes.md#2-application-to-a-finite-set-of-lattice-variables). The fixed pair has power $e_{\mathcal F}$ and logarithm $l_{\mathcal F}$. By (1) the extra power of $g$ from that chart is
$$
                \tfrac12\{e-[e_{\mathcal F}-2(d-s)-2(n-n_0)]\}.    \tag{13}
$$
In the unitary families the expression in brackets is (7), allowing $k=1$ for a nonidentity joint character under a group determinant constraint. In the other families it is (12). It is strictly smaller than $e$ unless the model is the one-pair Abelian algebra with an equal score, in which case $l_{\mathcal F}=0<l$. Now take a finite cover and use the tail and off-flat bounds in Tubes. All estimates are at fixed side length. Discrete holonomies on an ineffective kernel are retained in $\mathcal O$.

The [executable recursion](sqcd_power.py) uses root block sizes and the dimensions of the slice representations. [Its tests](check_sqcd_power.py) compare to the closed formulas, including small-rank isomorphisms and commuting groups with nontrivial signs.
