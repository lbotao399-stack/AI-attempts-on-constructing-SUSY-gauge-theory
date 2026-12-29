# Commuting lifts for every proper subtuple can miss an empty component sector

This is a finite-spacing result for the group and action of [Component sum](component_sum.md). It gives examples in which the empty massless coefficient of a commuting tuple is positive **exactly** below a specified rank. In one example all pairs of components admit commuting representatives. In another, even testing **every triple** misses the four-dimensional obstruction. We also give a class of changes of group extension that cannot be detected by the listed local tests.

## 1. Two families of components

Use additive elementary abelian two-groups, viewed as vector spaces over $\mathbb F_2$. In the next two constructions let $V$ be the component group, $U,W$ auxiliary vector spaces and
$$
          A=U\oplus W,\qquad x\cdot(u,w)=(u,w+T_xu)
                    \quad(x\in V),                                  \tag{1}
$$
where $T_xu$ is bilinear. These are actions since the off-diagonal maps square to zero even in a product of two different directions. Use a bilinear factor set $\omega(x,y)\in W$, a twisted two-cocycle by bilinearity and the trivial action on $W$. Write $B(x,y)=\omega(x,y)+\omega(y,x)$. Its values describe the commutator of the designated representatives. Changing those representatives by $(h(x),z(x))\in A$ makes them commute on a subspace $L\subset V$ if
$$
           B(x,y)=T_x h(y)+T_y h(x)\qquad(x,y\in L).                \tag{2}
$$
In tests on a basis of $L$ it suffices to pick the values on the basis and extend $h$ linearly. The representative for a sum need not equal the product of the representatives.

**First family.** Take $V=U=\mathbb F_2^3$, $W=\bigwedge^2 V$, $T_x u=x\wedge u$ and $\omega(x,y)=\sum_{i<j}x_i y_j e_i\wedge e_j$. Thus $B(x,y)=x\wedge y$. For a plane with basis $p,q$, set $h(p)=0$, $h(q)=q$. This gives (2). On $V$, (2) would identify the identity on $\bigwedge^2 V$ with the action $x\wedge y\mapsto h(x)\wedge y+x\wedge h(y)$. The trace of the latter is $2\operatorname{tr} h=0$ in the binary field, while the trace of the identity is $3=1$. Thus no such $h$ exists.

**Second family.** Write $k=\mathbb F_4$, $\bar s=s^2$. Use
$$
   V=k^2,\qquad U=\operatorname{Hom}_k(k^2,k),\qquad W=k,\qquad
   T_x u=u(x),\qquad \omega(x,y)=\overline{x_1 y_2} .                \tag{3}
$$
The dimensions in (1) are now $4,4,2$ over $\mathbb F_2$. The commutator is the conjugate determinant. Every binary hyperplane of $V$ becomes $k\times\mathbb F_2$ in suitable $k$-linear coordinates. Indeed any defining functional is the field trace of a nonzero $k$-linear functional by nondegeneracy of the trace pairing, and the kernel of the trace on $k$ is $\mathbb F_2$. In those coordinates $B(x,y)=b(\bar x_1 y_2+x_2\bar y_1)$ on the hyperplane for a nonzero $b\in k$. Set $h(x)(y)=b\bar x_1 y_2$. This is binary linear in $x$ and $k$ linear in $y$. It satisfies (2). Restricting also treats smaller subspaces.

On the full $V$, take $x=(s,0)$ and $y=(0,t)$. Equation (2) would give
$$
              \bar s\bar t=s\,g(t)+t\,f(s)
$$
for functions $f,g$. For nonzero $s,t$, division by $st$ gives $st=g(t)/t+f(s)/s$. The four-term difference over distinct pairs of nonzero $s$ and $t$ would say $(s+s')(t+t')=0$. This is impossible.

## 2. Realization as compact Lie groups

Take $d=\dim_{\mathbb F_2} V=3$ or 4, $q=\dim_{\mathbb F_2} U=d$. Use the permutation module
$$
     P=\mathbb F_2[V]\otimes_{\mathbb F_2} U,\qquad
     \pi:P\longrightarrow A,\qquad [x]\otimes u\mapsto(u,T_xu).
                                                                    \tag{4}
$$
Here $[x]$ is the basis vector at $x$, with translations on this index. The map is equivariant and onto, since $[0]\otimes u$ gives $u$ and the images $T_xu$ span $W$. With a basis of $U$ fixed, identify $P$ with the center of the simply connected compact product
$$
           \widetilde H=SU(2)^{q\,2^d},\qquad
           \Gamma=\ker\pi,\qquad H=\widetilde H/\Gamma .
$$
There are 24 simple factors for $d=3$ and 64 for $d=4$. The center of $H$ is $A$ by the connected commutator argument in Component sum. Translation permutes the copies and descends to $H$. Use the compact group on $H\times V$ with multiplication
$$
         (h,x)(l,y)=\big(h\,\alpha_x(l)\,\omega(x,y),x+y\big),
                                                                    \tag{5}
$$
with $\omega$ read in the center. The two-cocycle identity gives associativity. In particular (2) now gives actual commuting lifts in the indicated cases. Choose the same $SU(2)$ action on all copies and the folded action downstairs with the stated caps.

**Claim.** For these groups at every even hypercubic side of the massless AP regulator and finite positive couplings in this prescription,
$$
       I_a(1)>0 \quad\Longleftrightarrow\quad
         \operatorname{rank}_{\mathbb F_2}(a_1,a_2,a_3,a_4)<d .      \tag{6}
$$
In the excluded cases the **gauge support itself** is empty. In particular allowing a different representative with a noncentral $H$ factor cannot repair the failure of (2) for a basis in these groups.

## 3. The cochain obstruction

Choose independent components from the four axes in a full-rank tuple and use these $d$ components as a basis of $V$. A correction in Component sum (6) would restrict on those axes to a closed two-cochain $C$ with values in $P$ in (4) and $\pi C_{ij}=(0,B(a_i,a_j))$ in the one-cell complex. Indeed the commutator of the pinned representatives in (5) is exactly $B$, and relifting on edges is absorbed by a $P$-valued coboundary. We show that no such $C$ exists.

In the regular module write $X_i=[a_i]-[0]$. This identifies the group algebra with the commutative algebra on $X_1,\ldots,X_d$ with $X_i^2=0$. The coboundary on the one-cell complex is exterior multiplication by the vector of $X_i$. The map $\pi$ kills all terms of degree at least two in the $X_i$, sends a constant $u$ to $(u,0)$ and sends $X_i u$ to $(0,T_{a_i}u)$. A closed two-cochain is a boundary plus a sum of terms
$$
                 C_{ij}=\left(\prod_{\ell\ne i,j} X_\ell\right) u_{ij}.
                                                                    \tag{7}
$$
To see this, split off $U$ and take the tensor product over $\mathbb F_2$ of the $d$ two-term complexes given by multiplication by $X_i$ on $\mathbb F_2[X_i]/(X_i^2)$. In degree zero a basis of cohomology is $X_i$, in degree one it is $1$. The other pair, $1$ mapping to $X_i$, is contractible. This gives (7).

For $d=4$ the displayed terms have degree two and vanish under $\pi$. Thus $\pi C$ would be a coboundary, precisely (2) on the chosen basis. Section 1 rules this out. For $d=3$, the image of (7) at $ij$ belongs to $a_\ell\wedge V$ for the missing index $\ell$. Its coefficient along $a_i\wedge a_j$ in this basis is zero. The trace of the resulting map from $\bigwedge^2 V$ to itself is zero. The image of the boundary has trace zero by section 1 as well. The required commutator has trace one. This excludes (7) plus a boundary also in this case.

The obstruction therefore holds on the fine lattice by the subdivision comparison in Component sum section 4. If arbitrary commuting representatives of such a basis existed in the group, using them on seams would give identity plaquettes and contradict the obstruction. Thus (6) detects a simultaneous lifting failure even allowing the entire connected group.

## 4. Positivity in the other sectors

Let the span have dimension less than $d$. Use the commuting representatives from (2) on the seams. They act by the same permutations on the simple factors. At the identity in all the connected link variables, the gauge plaquettes are one. For the massless gluino it is necessary to address possible periodic modes. Use constant links $\exp(\epsilon T_j')$ in directions $j=1,2,3$ and the identity in direction 4, on every simple copy, times the stipulated seam representatives. The $T_j'$ are an orthonormally scaled generating triple of $\mathfrak{su}(2)$ with $[T_i',T_j']=\epsilon_{ijk}T_k'$. These links are permutation invariant and all plaquettes remain in the open collar for small $\epsilon$.

Diagonalize the commuting sheet permutations by characters. Each character gives spin signs obtained from the four AP signs by multiplying by its sheet signs. At $\epsilon=0$ only the all-periodic grid has a singular block, at $p=0$ alone. In this block the half-overlap has first derivative
$$
            \tfrac12\sum_{j=1}^3\gamma_j\otimes\operatorname{ad}T'_j .
$$
Indeed the Hermitian Wilson real part has zero first derivative there and the change of the polar radius at the negative unit matrix on a skew increment is zero. The three gamma matrices are two Pauli triples up to unitary equivalence and signs of orientation. On either spin doublet the displayed operator is a nonzero imaginary constant times the spin coupling $\boldsymbol\sigma\cdot\boldsymbol J$ with spin one in color. The total spins $3/2,1/2$ give eigenvalues $1,-2$ for that coupling, both nonzero. The links were constant on the sheets and in space, so this is an invariant Fourier block. The other finitely many blocks remain invertible for sufficiently small nonzero $\epsilon$ at the given side. By [Regulator (4)](regulator.md) the Pfaffian is positive on an open set. This proves the positive side of (6) without requiring a volume-independent lower bound.

For $d=3$ the count of excluded ordered quadruples is $(16-1)(16-2)(16-4)=2520$ out of $8^4$. For $d=4$ it is $(16-1)(16-2)(16-4)(16-8)=20160$ out of $16^4$. These count independent rows of a binary $d$ by 4 matrix. [The checks](check_simultaneous_lifts.py) test (2) on every maximal proper subspace, evaluate the closed-cochain obstruction directly in regular coordinates and check the spin coupling and counts.

## 5. Changes in an extension invisible to these local tests

Here is an opposite phenomenon. Consider the same $H,F$ and pinned action with two multiplication laws, differing by a cocycle in $Z(H)$. For every commuting quadruple $a$ compare the commutator cochains $\omega(a_i,a_j)\omega(a_j,a_i)^{-1}$ of the two choices. If their ratio is a **single twisted coboundary** in $C^2_a(Z(H))$ for each tuple in the one-cell description, then all the corresponding integrals coincide termwise in the tuple on the corrected local fields. Use the same metric, coupling and caps. Indeed lift the central one-cochain giving the coboundary, and multiply its inverse into the connected link variables along the seams. This carries one class sum in Component sum (6)–(7) into the other, preserving all Haar laws and adjoint hops. Local corrected transports on contractible sets are identified by the resulting choice of primitive. This is an actual equivalence for the listed periodic local experiment, without any assertion on line operators or on the full group extensions.

For cyclic image of $a$, take powers of a single representative of the generator of the image as the four representatives. Their commutator is exactly trivial. Hence **all** such extensions are indistinguishable here if every abelian subgroup of $F$ is cyclic. In particular the local pure experiments for $\operatorname{Pin}^+(2n)$ and $\operatorname{Pin}^-(2n)$ agree with matched data. Their component group is of order two, the action on $\operatorname{Spin}(2n)$ is the same up to an inner automorphism, and the sign of the square of the representative does not enter this commutator. The same reasoning works for a circle with inversion, where a lift squaring to $-1$ and a lift of order two give the same local prescription. The examples of sections 1–4 explain why a separate choice of a coboundary on each plane, or even on each three-dimensional subtorus, cannot replace the simultaneous criterion.
