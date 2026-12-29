# When do the representation indices cancel on the entire collar?

The criterion below applies to the **original** [compact prescription](regulator.md), with no extra cutoff. The large-rank qualification is real. For example a determinant-one plaquette can have a principal logarithm of trace $2\pi i$. We give an explicit supported field where this changes the SQCD selection rule. The same proof gives a collar choice with the usual anomaly cancellation for every rank.

## 1. The criterion

Use the faithful direct sum $R_*=L\oplus\mathrm{Ad}\oplus\bigoplus_i W_i$ with complexified real blocks and any further unitary tests satisfying the same operator cap $1/60$. Identify $G$ with its image. Put $\mathfrak s=[\mathfrak g,\mathfrak g]$, $\mathfrak z=Z(\mathfrak g)$, and for a plaquette in the **single-plaquette** support $\mathcal P=\overline{\{P:w(P)>0\}}$ put
$$
 \begin{aligned}
       X_P&=\log P,\qquad
       Z_P=\int_{G^0} h X_P h^{-1}\,dh,\qquad Y_P=X_P-Z_P,\\
       \mathfrak a&=\mathfrak z+
                         \operatorname{span}_{\mathbb R}\{Z_P:P\in\mathcal P\}.
 \end{aligned}                                                               \tag{1}
$$
All logs in (1) use the complete matrix and the principal branch. For real numbers $a_R$ define
$$
       b_a(X,Y)=\sum_R a_R\operatorname{tr}(X_RY_R),\qquad
                      J_a(U)=\sum_R a_R\nu_R(U).                              \tag{2}
$$
Here $X_R$ is the indicated block of the matrix and $\nu_R$ has the sign of [Common index (2)](common_index.md#1-statement-and-a-choice-of-collar). The coefficients include multiplicities only once. In particular on the Majorana-plus-partner rows they are the charges of [Regulator (9)–(10)](regulator.md#a-finite-axial-identity-including-the-yukawa-interaction), with no extra factor $1/2$.

**Theorem.** The $Y_P$ belong to $\mathfrak s$. All $Z_P$ commute with one another and with $\mathfrak g$. The algebra $\mathfrak h=\mathfrak s\oplus\mathfrak a$ is the Lie algebra of a compact enlargement $H$ of the given image, acting blockwise. There are equivalences
$$
 \begin{aligned}
 &b_a=0\ \text{on }\mathfrak h\times\mathfrak h\\
 {}\iff{}&J_a(U)=0\quad\text{on every field with faces in }\mathcal P
                                      \text{ on every even torus}\\
 {}\iff{}&J_a(U)=0\quad\text{on the open positive sets of all sufficiently
                                      large even hypercubes}.
 \end{aligned}                                                               \tag{3}
$$
If a test fails, there are commuting-link witnesses of failure on every sufficiently large even hypercube and open sets of the original link Haar measure on which the same value occurs. No large-volume limit of the measures is being taken in (3). This characterizes cancellation of the **continuous** infinitesimal anomaly with arbitrary saturated insertions. The existence of a smaller discrete symmetry depends on the integer periods.

## 2. Why possible extra directions commute

Each $X=X_P$ has $\|X\|_{\rm op}<.017$. The linear transformation $\operatorname{ad}X$ on the full matrix algebra is the principal log of conjugation by $P$ since the eigenangle differences have magnitude $<.034$. That conjugation preserves the real subspace $\mathfrak g$, hence $\operatorname{ad}X$ preserves it by the convergent logarithm series. The restriction is a derivation of $\mathfrak g$. It is zero on $\mathfrak z$. Indeed conjugation there preserves the period lattice of the central torus and has finite order since $G/G^0$ is finite. A finite-order integral matrix, if nontrivial, has a primitive root of unity of some order $d>1$ as eigenvalue along with all its conjugates. At least one has real part $\le1/2$ since the mean of the primitive roots is $\mu(d)/\varphi(d)\le1/2$ (sum the roots over divisors by Möbius inversion). This contradicts the small angles.

The restriction to $\mathfrak s$ is inner. For completeness, given a derivation $D$ of this compact semisimple algebra, choose $Y$ by the nondegenerate Killing form so $\operatorname{tr}(D\operatorname{ad}A)=\operatorname{tr}(\operatorname{ad}Y\operatorname{ad}A)$ for all $A$. For $D'=D-\operatorname{ad}Y$ the Killing pairing of $D'A$ with $B$ is $\operatorname{tr}([D',\operatorname{ad}A]\operatorname{ad}B)=\operatorname{tr}(D'\operatorname{ad}[A,B])=0$. Thus $D'=0$. Now $X-Y$ commutes with $\mathfrak g$ and the $G^0$ average of $Y$ vanishes. These give precisely $Y_P,Z_P$ in (1), and $\|Z_P\|_{\rm op}\le\|X_P\|_{\rm op}$. In particular
$$
        p_P=e^{Z_P}=P e^{-Y_P}\in D_c=C_G(G^0).
$$
The identity component of $D_c$ is the central torus with algebra $\mathfrak z$. It commutes with all of $D_c$.

Take $A=p_P$, $B=p_Q$. Both are within $.017$ of identity. Form $B_0=B$, $B_{j+1}=A B_j A^{-1}B_j^{-1}$. Since
$$
             \|1-B_{j+1}\|\le2\|1-A\|\|1-B_j\|,
$$
the sequence enters $D_c^0$, hence eventually commutes with $A$. We use the following downward implication. If $[A,B_j]_{\rm grp}$ commutes with $A$, then $B_j A B_j^{-1}$ commutes with $A$. Every spectral projector of $B_j A B_j^{-1}$ is then a commuting projection with the corresponding one of $A$, and within $2\|1-B_j\|<1$ of it. Commuting orthogonal projections at distance $<1$ are equal. Therefore $B_j$ commutes with $A$. Induction proves $AB=BA$, so their principal logs commute as well. This argument deals also with small plaquettes outside the identity component.

Choose finitely many $Z_P$ spanning the quotient in (1). The abelian group generated by $D_c^0$ and the one-parameter groups of these matrices is compact. Indeed each $e^{Z_P}$ has a positive power in $D_c^0$, so in forming the product of exponentials one may restrict each parameter to a fixed closed bounded interval modulo $D_c^0$. This torus, denoted $T_a$, has Lie algebra exactly $\mathfrak a$ by the surjective exponential parametrization with these bounded periods. It is normalized by $G$ by conjugation invariance of $\mathcal P$ and equivariance of the logs and average. Thus $H=G T_a$ is compact with Lie algebra $\mathfrak h$. All matrices preserve the indicated block spaces. The notation $T_a$ refers to the abelian directions and does not depend on the numbers in (2).

Every $X_P$ belongs to $\mathfrak h$, so (1) of [Common index](common_index.md) now holds with $D_0=H$ and with the original $G$ links. That construction gives (2) of that note for **all** the original representations on the **same** connection in $H$. If $b_a=0$ on $\mathfrak h$, the combination of the cell integrands vanishes pointwise. This proves sufficiency in (3). Neither the integration group nor the gauge ghosts in [BV](bv.md) are enlarged.

## 3. Necessity by a two-plane experiment

Let $\mathfrak t$ be a maximal toral algebra of $G^0$. The span of $\mathfrak t$ and $\mathfrak a$ is a Cartan algebra of $\mathfrak h$. Each element of $\mathfrak h$ is conjugate into it by $G^0$, since the semisimple part is compact and $\mathfrak a$ commutes with $G^0$. By invariance and polarization it suffices to test $b_a$ on this span.

Use commuting plaquettes in the $12$ plane independent of coordinates $3,4$, with their total product identity in a common abelian subgroup of $G$. Such data come from periodic links in that subgroup. To see this, on a spanning tree of the dual two-torus solve the product equation at each leaf by the link dual to its tree edge, then delete the leaf. The root equation holds by the total product. Do the same in the $34$ plane with all elements commuting with the first choice. All mixed plaquettes are then one. Define $M_{12},M_{34}$ to be the sums in the two respective plane periods of the principal logs in (1). For these choices all matrices in the link subgroup and the logs below commute. Apply the construction of [Common index section 2](common_index.md#2-cubical-extension-in-the-group) in their common diagonal frame. The data split into scalar line connections. In each line the curvature integral over an elementary face is its principal angle times $i$ by the rectangle argument of that note. The only periods are on the indicated two planes. For closed two-forms the integral of their wedge product on the four-torus depends only on the periods, as seen by subtracting the constant representatives and using Stokes. Thus the exact original integer combination is
$$
                         J_a=\frac{1}{4\pi^2} b_a(M_{12},M_{34}).             \tag{4}
$$

Here is a spanning set of attainable period sums, any two of which can be realized together. Use only strictly positive plaquettes.

* For $V\in\ker(\exp:\mathfrak t\to G^0)$ use the same $\exp(V/A)$ on every face of a plane of area $A$. For large $A$, $M=V$. These span $\mathfrak t$.
* For $P$ with $w(P)>0$ conjugate $Y_P$ into $\mathfrak t$ by $G^0$. This preserves $Z_P$. Choose a positive integer $k$ with $e^{kZ_P}=\exp Z_0$ for $Z_0\in\mathfrak z$. Place $k$ copies of this conjugated $P$ in the plane and $\exp[-(kY_P+Z_0)/(A-k)]$ on all other plaquettes, using the conjugated $Y_P$. Their product is one and for all sufficiently large $A$ the new faces lie strictly inside the identity neighborhood. Each such period is $M=kZ_P-Z_0$.

The relevant common abelian subgroup is generated by the maximal torus and the commuting $p_P$ of section 2. All logarithms in the construction commute with these elements. The positive $P$ span the same additional directions as the closed support by continuity and finite dimension. Take a finite spanning subset of the displayed periods. If (4) vanishes for all their pairings the form vanishes as required. If it does not, the constructed fields have all gauge weights positive, with the sign traces locally constant by the gap. This proves (3).

A nonzero Jacobian on one such open set is visible to the full source functional. Localize there by a nonnegative gauge-invariant link test, using the orbit of the open set and Haar averaging. Insert the top exterior monomial in all fermion columns in their oriented order. The saturated coefficient is the strictly positive bosonic integral for $t>0$ and the odd top monomial transforms by the determinant. Hence it detects the phase in (10) of Regulator for small nonzero angles. Matrix polynomials in a faithful unitary representation and its conjugate approximate the continuous link test by Stone–Weierstrass, and gauge projection preserves uniform approximation. This argument does not divide by a sector Pfaffian.

## 4. The correction from abelian periods

Suppose $b_a|_{\mathfrak g}=0$. There are no mixed terms of $\mathfrak s$ with $\mathfrak a$ by invariance and $\mathfrak s=[\mathfrak s,\mathfrak s]$. The only possible anomaly comes from the abelian projection of the connection. For connected $G$ its periods are the sums of $Z_P$ on the coordinate planes. More generally use a finite rectangular cover on which the action on $\mathfrak a$ has trivial holonomies. Indeed the action factors through $\pi_0 H$, all plaquettes lie in $H^0$, and hence these finite holonomies form a commuting tuple. A common multiple of their orders in each direction suffices. In a parallel frame on the resulting flat bundle of abelian algebras let $M_{ij}$ be the sum of the $Z_P$ on any one coordinate $ij$ torus of the cover, transporting the entries to that frame. Then
$$
 J_a=\frac{ b_a(M_{12},M_{34})-b_a(M_{13},M_{24})
                              + b_a(M_{14},M_{23})}{4\pi^2\,d_{\rm cov}} ,     \tag{5}
$$
where $d_{\rm cov}$ is the covering degree, one in the connected case. To verify this, the curvature projected onto $\mathfrak a$ is closed in a parallel frame by Bianchi. Its elementary face integrals equal the abelian parts of the logs by [Common index section 4](common_index.md#4-gap-preserving-moves-and-the-signed-density-limit). Thus the periods are as stated and independent of the chosen parallel copies. Apply the constant-representative calculation of (4) on the cover and divide the characteristic integral by its degree. In particular no choice of an instanton lift or rounding a numerical overlap trace is needed in (5).

## 5. Defining SQCD in $SU(N)$ and $U(N)$

Let $N$ be the **color rank parameter** here, $L$ the defining representation, and $f=N_f>0$ the number of defining pairs. The only color blocks besides $L$ are adjoint and realifications of defining copies. All links already act through $U(N)$ on these blocks, including conjugation on the traceless adjoint. The logarithm of the adjoint action is the infinitesimal conjugation by $\log L(P)$, since the differences of the small principal angles are $<\pi$. The realification commutes with the principal log too. Thus the common index theorem holds with $D_0=U(N)$ even if a trace in the $SU(N)$ logarithm is nonzero. Write
$$
  m_{ij}=\frac{1}{2\pi i}\sum_{P\text{ on }ij}\operatorname{tr}\log L(P),
  \quad \mathfrak p(m)=m_{12}m_{34}-m_{13}m_{24}+m_{14}m_{23}.
$$
These $m_{ij}$ are integers by telescoping determinants. They are independent of parallel copy by the abelian curvature assertion. On $U(N)$ the additional trivial adjoint line contributes zero index. In our convention
$$
 \begin{aligned}
        \nu_W&=2f\nu_L,&
        \nu_{\rm ad}&=2N\nu_L+2\mathfrak p(m),\\
        \nu_{\rm ad}+(r-1)\nu_W
              &=2\,[N+f(r-1)]\nu_L+2\mathfrak p(m).
 \end{aligned}                                                               \tag{6}
$$
Indeed $\operatorname{tr}_{\rm ad} XY=2N\operatorname{tr}_L XY-2\operatorname{tr}_L X\,\operatorname{tr}_L Y$ by writing the action on matrices as left minus right multiplication. The conjugate fundamental has the same invariant quadratic form. The trace curvature squared integrates to $2(2\pi i)^2\mathfrak p(m)$, giving exactly the sign in (6).

On $SU(N)$ the familiar $r=1-N/f$ cancels exactly if every plaquette log is traceless. The following is a **sharp test for all fields** for the explicit collar of Regulator. Write $f_i$ for the number of defining copies grouped into each real matter block in that collar and $f_{\max}=\max_i f_i$. Use the actual $f_i$, since grouping affects the chosen weight. The usual continuous charge is anomaly-free on all cutoffs if and only if
$$
                     2\sqrt N\sin(\pi/N)\ \ge\
                                    \frac1{120\sqrt{2f_{\max}}}.              \tag{7}
$$
It is always possible to use the optional simultaneous collar of Common index instead. On $U(N)$ the abelian generator is present already in the Lie algebra, and the same $r$ need not cancel its pairing.

**Proof of the sharp test.** Denote by $f_{\rm cap}$ the function $f(h)$ before convolution in Regulator (1). If $f_{\rm cap}(k)>0$, the faithful chord satisfies $\|1-k\|_{\rm HS}<\eta=1/(120\sqrt{2f_{\max}})$ from the faithful and matter factors. This uses $\|1-W_i(k)\|_{\rm HS}^2=2 f_i\|1-k\|_{\rm HS}^2$. All principal eigenangles $\alpha_j$ lie in $(-.01,.01)$. If their sum is a nonzero multiple of $2\pi$, then $2\pi/N\le .01$ and Jensen applied to the strictly convex $2(1-\cos\alpha)$ on that interval yields
$$
        \|1-k\|_{\rm HS}^2\ \ge\ 4N\sin^2(\pi/N).
$$
Under (7) this is impossible. For a positive convolved weight take $k,l$ in the positive cap with $P=kl^{-1}$. The path $e^{s\log k}e^{-s\log l}$ stays in the principal neighborhood by the triangle inequality and the small logs. Its trace log is $s(\operatorname{tr}\log k-\operatorname{tr}\log l)$ by determinant and continuity from zero. Hence it is zero, also on the closed support by continuity. This proves sufficiency including the endpoint in (7).

If (7) fails, $P=e^{2\pi i/N}I$ itself is in the open cap, since its adjoint is identity and all other tests are precisely the displayed chords. In particular $w(P)>0$ using $k=P,l=I$. In each of the $12$ and $34$ planes of large area $A$ use one such face and $A-1$ copies of
$$
     \exp[-U/(A-1)],\qquad U=\frac{2\pi i}{N}
                                      \operatorname{diag}(1,\ldots,1,1-N).
$$
This traceless $U$ exponentiates to $P$. At sufficiently large area all compensating faces are strictly positive and have principal log $-U/(A-1)$. The construction in section 3 gives actual periodic determinant-one links. In each of the two planes the period sum is $2\pi i\operatorname{diag}(0,\ldots,0,1)$. Formula (4) gives $\nu_L=-1$, $\nu_{\rm ad}=-2(N-1)$ and $\nu_{\rm ad}-(N/f)\nu_W=2$. This proves necessity, even after integrating with arbitrary saturated tests. For $f_{\max}=1$, the first integer failing (7) is $1\,136\,979$. The [exact check](check_index.py) uses rational sine bounds there and at its predecessor. For $N\ge3$ the left side decreases since $2x\cot x>1$ at $x=\pi/3$ and increases as $x=\pi/N$ decreases. At $N=2$ it trivially exceeds $\eta$.

For instance, $SU(3)$ with two pairs has $r=-1/2$, $\nu_{\rm ad}=6\nu_L$, $\nu_W=4\nu_L$ on the full original collar. Its empty and saturated Ward laws are free of this anomaly for every allowed configuration. A mass in the superpotential would require a separate symmetry check or a spurion. Cancellation of the measure phase alone does not remove its explicit variation.

## 6. Other compact groups

The rule works without choosing a gauge-algebra normalization. For the defining representations of $SO(N)$ and $USp(2n)$ the principal log of a near-identity group element belongs to the respective Lie algebra by reality or by commuting with the invariant antiunitary structure. Its action on the tensor square has log given by the sum of the two Lie actions since the eigenangles still have magnitude $<\pi$. The adjoint is respectively the exterior or symmetric square. For a traceless defining action, their trace forms are $(N-2)\operatorname{tr}_L XY$ and $(2n+2)\operatorname{tr}_L XY$ respectively. To see this use the two projections $(I\mp\mathrm{swap})/2$ on the tensor square and $\operatorname{tr}(\mathrm{swap}(A\otimes B))=\operatorname{tr}(AB)$. Thus on these collars $s$ orthogonal defining chiral multiplets for $SO(N)$ have the common charge $1-(N-2)/s$ for $N\ge3$. For $USp(2n)$, $f$ defining pairs have charge $1-(n+1)/f$. The $SU(2)\simeq USp(2)$ formulas agree.

For a general simple algebra use the optional collar, or verify (3) on the original one. With $f$ realifications of a unitary representation $V$ the Lie-algebra equation becomes $C_A+2 f(r-1)T(V)=0$. For a real chiral block use its own trace index instead of the doubled value. With several simple factors solve one linear equation per factor with all spectator multiplicities, and for torus factors use the full symmetric matrix of charges. Impose gauge invariance and charge two of each nonzero superpotential monomial as separate equations. For a central quotient only descending representations enter. In particular the Lie-algebra cancellation is independent of whether the corresponding simply connected instanton number is integral in an individual bundle. [The center calculation](center.md) treats discrete chiral rotations when this distinction matters.
