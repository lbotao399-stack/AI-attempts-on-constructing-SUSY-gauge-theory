# A nonzero separated bilinear pairing kills the first spin-two class

## Statement and scope

Use the centered separated local field quotient $U=\bigcup_w U_{\le w}$ of Symmetry §1, excluding the identity. The weight $n$ is the undotted Cartan weight, $c$ is charge modulo four, and $j_R$ is dotted spin. Write $q=Q_-$ for the undotted variation. It shifts $(n,c)$ by $(-1/2,-1)$ and raises the field top by at most $1/2$. Thus
$$
 H(w;n,c)=\frac{\ker(q|U_{\le w}(n,c,0))}
                    {qU_{\le w-1/2}(n+1/2,c+1,0)}
$$
uses the test for closure in top $w+1/2$. Write $H_{\rm gr}$ for the same construction on the associated graded, and $H(\infty)$ for algebraic cohomology on the union. All spaces are complex. The words *least top* refer to this filtration.

**Theorem.** Assume the construction results, including the November hypotheses, for a common selection as in §1. In particular assume nonvanishing of the separated bilinear pairing on this same selection. The space $H(7;2,2)$ is a line. Choose a representative $A$ of a generator that is a highest component of spin $(2,0)$ and killed by both undotted variations. Then
$$
 \begin{aligned}
 [A]_{H(\infty)}&=0,\\
 \min\{h:A\in qU_{\le h}\}&=25/2,\\
 \min\{h:A\in Q_+Q_- U_{\le h,0}^{(2,0)}\}&=12 .
 \end{aligned}                                                     \tag{1}
$$
There is a canonical nonzero connecting map of lines
$$
 H_{\rm gr}(25/2;5/2,3)\longrightarrow H(7;2,2).                  \tag{2}
$$
In fixed generators its scalar $a$ is nonzero. Both ordinary groups $H(\infty;2,2)$ and $H(\infty;5/2,3)$ vanish. The bounds and statements about the jointly closed representatives concern the physical module itself. No quotient by a separately constructed short module is needed.

The preceding claims depend on #1075 only for the last input $\xi\ne0$. The intermediate implication, valid under the other common hypotheses with zero energy, is
$$
                  \xi_*[A]_{H(\infty)}=0,\qquad
             \xi_*=\omega(\bar\varphi(x)\bar\varphi(y)),\quad x\ne y.       \tag{3}
$$
Here and below a field at a point is used only at positive separation. In particular (3) does not presume an associative multiplication of coincident fields. The [finite proof](FINITE.md) supplies all finite cohomology assertions used below.

## 1. Matching the functional and normalization

All upstream citations refer to the same tree
**fd51be19139e4eccc88401304d7f292a406dc87c**. [Source key and checks](README.md) give full paths and hashes. Line numbers count from one.

* Use the massless half-overlap adjoint Majorana trajectory for SU(2), spin antiperiodic on all four axes, periodic links, trivial center background, all saturations and the original vacuum denominator. See Original trajectory §1 and Limits 54–95. Impose the choices in Band §5 and Pair 14–39, including the support reserves before the fixed ratio, the letter weight, the sufficiently large reference $x$ and the allowed $n_0$. Choose the additional fixed delays of Functional 15–57 and Expansion 120–129 as part of the common schedule. Common 62–96 allows finite extra requirements at each index. All orders used for a given argument are fixed.
* With the original depth sequence of Vacuum energy §5 fixed, use Theorem 1 there, lines 658–672, and Symmetry 446–463. First select periods with convergence of the energy for almost every $\delta\in I'$. Exclude the indicated null sets (which may depend on the depth sequence) and choose the bounded-deficit subsequence of periods for the chosen $\delta$, at $x_*=x+\delta$. Subsequent refinements preserve zero energy. At each retained period take the cutoff limit first, then take the selected period limit. The two integrations have identical microscopic spacing and bare coupling by Common (1). Older fields 66–71, 346–361, 391–414 gives a map $r$ preserving **all separated centered products of the low fields on these sequences**. Its possible dependence on the subsequence is harmless.
* Pair's auxiliary P has a single fixed side for this $x$. Omit the finite initial segment of A periods smaller than that side. P uses the bare parameters of the corresponding A regulator. Functional 15–23, 59–88, 306–312 uses A columns and A centering and takes further selections of already convergent A data. The nonvanishing theorem, lines 13–31 and 235–247, gives a positive **A four-space** constant for $\varphi=\mathsf M_+$. We accept this theorem with its hypotheses. No torus Ward identity with an insertion of $A$ is needed. In particular the use through $11/2$ in the proof of #1075 is sufficient. We use neither its sector gap conclusion nor a pure sector in place of $\omega$.

**Conditional input.** The transfer of a nonzero number requires the full magnetic comparison in #1075, including joint compatibility of auxiliary frames on overlapping short windows, the normalized periodic Ward identities and the common short-distance scalar. Single-window Haar invariance alone does not give joint compatibility. We take these comparison hypotheses explicitly. The argument for (3) is internal to the selected antiperiodic theory.

* Algebra 255–279 fixes $\varphi=\mathsf M_+$, $\bar\varphi=\mathsf M_-$. Use the transported fields of Witness (15)–(16), including the running matrix. Trace 168–193 proves that **linear parity** preserves the original expectation and exchanges these two fields with reflected profiles. The symmetry of the running matrices is also explicit in Witness 98–115. Both means vanish by the charge symmetry. Apply parity to two separated real unit-mass tests in the older theory and use Older fields (10) on each side. Expansion Proposition 3 identifies the integrated point functions with those tests. Consequently
$$
                     \xi_*=\xi>0                                      \tag{4}
$$
in precisely this normalization. This uses the exchange before transfer and needs no assertion about a parity action on all newer fields. Antilinear reflection for the norm estimates below has a different role. If $S_*=\lambda\bar\varphi$ is used instead, the constant is $\lambda^2\xi$ for nonzero $\lambda$, with no general positivity assertion.

These quantifiers give a common family of selections. Having two unrelated zero-energy limits, or knowing only that an earlier choice satisfied the hypotheses of Symmetry, would not justify identifying their constants. The conclusion for a previously fixed state requires the hypotheses of #1075 for that state or independent nonvanishing there.

## 2. A bound for smooth clusters with small gaps

Set the reference spacing to one. At an interior level $j$ write $R=a_j$. We will move just one center at **fixed** width $t=R^{64}$. This avoids differentiating any expansion coefficient. The estimates below also apply at less extreme ratios.

Fix $k$, field tops $w_i$, and bounded smooth elementary shapes with support in the unit ball. Use normalized translated shapes of width $\sigma R$, with centers $O(R)$ from $z$ and mutual support distances at least $c\sigma R$. Take $0<\sigma\le1$, in particular $\sigma=R^{63}$. Let $F$ be the cluster and $W$ a fixed separated exterior as in Expansion §1. For some integer $B$ depending on the input list and fixed shape bounds, for every fixed output order $l$ of the cluster parity,
$$
 \left|\operatorname{cov}_\omega(F,W)-
       \omega(D_R(z)W)\right|
 \le C_{l,W}\,\sigma^{-kB}R^{\,l+1-\sum w_i-1/4},
 \qquad D_R\in U_{\le l}.                                          \tag{5}
$$
The coefficient can depend on the relative positions and profiles, but is independent of $z,W$. The constant, onset and required reference levels can depend on $l,W$. The exponent $B$ is fixed **before** those choices. Only smooth inputs are asserted here.

**Proof of (5).** The range printed in Expansion 131–139 does not include these gaps. We verify the input bounds used after its Lemma 1. Use its $\Xi_j$, let $M=M_{j,s}$ for $s\ge j$, and first remove the ordinary factors for the physical fields as in Expansion 423–431. A single remaining thin label obeys
$$
       |A_s(i)|\le \Xi_j^C \sigma^{-C}M^C .
$$
Indeed the normalization of the profile costs $\sigma^{-4}$ in level-$j$ units and each scaled derivative costs at most one more inverse power. Use the proof of Short 233–238 for its root sum as well. The necessary single-input seminorm is fixed by its top and derivative slots. Columns 123–140 and Products 131–156 explicitly allow evaluation of each input with its own derivative count before using a larger list. The estimates for connections between distinct groups use evaluated arrays. In particular one must not use the joint distribution seminorm with a detector of increasing top to define $B$.

For mixed subsets of this cluster use Short (10), lines 240–259, with the output cover gain. A connected entry reading two supports has cover at least $c'\sigma M^{19/20}/b_j$. Beyond
$$
               H=(C_0 \sigma^{-1} b_j(1+\log\Xi_j))^{C_0}
$$
two spare cover units pay all the powers of $\Xi_j,\sigma^{-1},M$ in the recursion and leave $\exp(-M^{9/10})$. This follows by increasing $C_0$, since $19/20>9/10$, with induction in subset size and down from the ultraviolet end. The coefficient polynomials at level $s$ satisfy Short (1)–(2). The step crossing $H$ has ratio at most $P_s^C$, so $M$ at the first crossing is at most $(\Xi_j/\sigma)^C$. If no crossing occurs, stop at the cutoff. Below the crossing down to $j$, a linear chain costs at most the square of its scale ratio by $C_{J_{s+1}}L_{s+1}\le L_{s+1}^2$. A tree on the fixed list has at most $k-1$ branching vertices, with polynomial one-step costs and at most $1+O(\log H+\log\Xi_j)$ level choices per vertex. This gives $(\Xi_j/\sigma)^C$ for all mixed arrays above and at $j$. For scalars, one spare cover unit sums the roots at polynomial cost in $M,b_s$. The exponential tail pays this cost and the sum of the levels there. Below the crossing the same polynomial bound suffices.

For a singleton, the scalar retained in the merge cancels the lower-level subtractions. The linear scalar bound of Columns (2) costs at most $C_{J_{s+1}}L_{s+1}^{-3}$ times the total array norm at $s+1$. The root sum introduces no child count in that norm. Its value at $j$ is polynomial in $\Xi_j/\sigma$, and the array norm below $j$ decays as in Short, Lemma 1(c). Summing gives the same polynomial bound for the compensating number, as in Expansion 159–162.

For the finite extra cover units at $j$ apply the one-step argument of Expansion 229–234. It uses evaluated inputs at $j+1$ and costs only a scale polynomial. All powers of $\sigma^{-1}$ so far were obtained with **only the inner list**. No fixed positive separation in level-$j$ units has been assumed in the constants of Short's free limit.

Now multiply each thin input by $\sigma^B$ with $B$ larger than those finitely many powers. Multilinearity, including for all subsets and the centering, gives (8) and Lemma 1(a),(c) of Expansion with their usual $\Xi_j^C$ bounds. We need no bound by $\Xi_j$ on the location of the exponential tail. To check this point, (12) uses only the bounds at $j$ and the inner scalars. Tuning in (13)–(14) is a linear flow below $j$. In (16)–(17) above $j$ the weights $M^{-C_1|I|}$ give the required one-group decay from (8) and (a). Different groups retain fixed positive distances and the cover $c_0(m-1)M_{0,s}^{19/20}$. Thus the multi-group recursion of Generation (20), the merging identity and the calculation (18)–(20) of Expansion still apply. Its linear operation $\Lambda$ on nilpotents commutes with coefficient extraction as in lines 335–343 and 382–389. No multiplicativity of this operation is used. The free-coefficient calculation (15) is unnecessary.

Use Products 639–655 for vanishing of the diagonal lifts. The shrinking gap is positive for each fixed configuration. We use neither the constant nor the onset of Products (10) with this gap. In the proof of Short (10) the one-step bounds come from Columns (2) and Products (7), before any separation is inserted. Only the cover lower bound uses the inner gap. The distance to a different group stays fixed. In applying the volume estimate to a centered product, first use it on all nonempty subsets with the original scalar prescription. On singleton subsets take the empty output order and the vacuum as test. The resulting bound and the compensating scalar bound control each scaled mean by $\Xi_j^C$. Center by multilinearity, then undo the common scaling once.

For the scaled inputs apply that proof of (20) at $l+1$, then (23) with the fixed final shape and drop the last order as in Expansion 548–553. The subpower factors, $2\epsilon,3\epsilon$ losses and arbitrarily small coefficient losses fit inside $1/4$ at each fixed order. Undoing the input factors costs $\sigma^{-kB}$ once. Translation gives the same coefficient at all base points. A subsequential choice of coefficients for each cluster suffices because the bounds are uniform and the functional is already fixed. This proves (5).

## 3. One finite detector and two configurations

Assume $A\notin qU$. For any sufficiently large finite $\Lambda$, a linear functional on $U_{\le\Lambda}$ takes value one on $A$ and kills $qU\cap U_{\le\Lambda}$. Extend by zero on the other sectors. Realize it by a finite sum of separated tests
$$
      \ell(V)=\sum_\nu\int f_\nu(z)\,\omega(V(z)W_\nu)\,d^4z.          \tag{6}
$$
Each $W_\nu$ may be a single smooth even centered field in a narrow cone about $e_4$ as viewed from all $z$ in the corresponding support, at fixed positive distance. Indeed, FE Lemma 1, especially lines 82–102, separates the free quotient by two-point tests. The separated free Wick kernels are real analytic off the diagonal, so an open cone suffices. Select an invertible minor. Use a common fixed small interior scale for the test pairs and the pulled-back field coordinates. Short Theorem 1, FE Theorem 1 and Symmetry 532–551 transfer the minor since the kernels converge, with the means tending to zero. The test shapes on derivative slots transform in the normalized units of Short (3). A linear change of field coordinates leaves the spanning property unchanged. Expansion Proposition 3(a) gives (6).

Write ${\cal L}(F)$ for (6) on a cluster translated by $z$, and ${\cal L}'(G)$ for the same tests with $qW_\nu$ in place of $W_\nu$. By the graded identity Symmetry (3),
$$
    {\cal L}(qG)={\cal L}'(G)\quad (G\ {\rm odd}),\qquad
    {\cal L}'(Y)=0\quad (Y\text{ local at the base},\ w_Y\le\Lambda-1/2).
                                                                    \tag{7}
$$
The second assertion follows from the first for odd $Y$, and from parity for even $Y$. Numbers also vanish. Both use the *same* sum of tests, not separate vanishing on each row. In applications the coefficients of the local expansion are independent of the row and of $z$.

Here sectors mean $(n,c,j_R)$. The image of $q$ respects this decomposition with the stated shift. We impose no extra projection to a fixed undotted spin on a primitive. In (6) the rows are complex-linear in the inserted field, and their coefficients can be absorbed into the tests. In (7) the annihilation is a statement about their sum at the original base. For a varying point offset, sum the estimates at that offset before integrating it. The local terms then cancel pointwise in the offset, so no measurability of a choice of expansion coefficients is required.

Let $S_*=\bar\varphi$. Use radial unit-integral smooth bumps of radius $t=R^{64}$ for $A,S_*,S_*$, respectively at $0,Re_1,x$ relative to $z$. Move $x$ from $5t v$ to $Re_1+5t v$ for a unit vector $v$. Arcs on the radius-$5t$ spheres to and from the facing points and their connecting segment give a path of length $O(R)$ with all center distances at least $5t$.

In physical coordinates $\partial_\mu V=-Ve_\mu$. For $f_{t,x}(y)=t^{-4}f((y-x)/t)$,
$$
 \partial_{x_\mu} V(f_{t,x})=-V(\partial_{y_\mu}f_{t,x})
             =(\partial_\mu V)(f_{t,x}).
$$
Write $\mathfrak c$ for the mixed bracket and $r_J$ for the nonzero coefficient $r$ in Algebra. In the spin frame of Algebra (3), (14), (33), put
$$
B_{-\dot\beta}=\mathfrak c^{-1}\bar\Lambda_{\dot\beta},
\qquad B_{+\dot\beta}=\frac{3J_{+\dot\beta+}}{2r_J\mathfrak c\,\epsilon_{-+}}.
$$
Then $Q_-B_{\alpha\dot\beta}=\partial_{\alpha\dot\beta}\bar\varphi$. Invert the complex matrix $t^\nu_{\alpha\dot\beta}$ to obtain the four Cartesian primitives. This is linear inversion, with no conjugation of the spin coefficients. In an ordered separated product with two even closed spectators, the primitive product $G$ is odd, so $0=\omega((qG)W)-\omega(GqW)$. For even $D$ the corresponding sign between the two terms is plus.

The Cartesian primitives have top $7/2$. Both other factors are even and closed. Thus a derivative of the tested cluster is (7) on a product of total top $27/2$. There is no additional factor $1/t$ after replacing the derivative by its local primitive. More generally width differentiation would give $\sum_\mu(\partial_\mu V)((u_\mu f)_{t,x})$, by integration by parts, with a plus sign.

Use $B$ of (5) for these three inputs. Set
$$
   l=189B+41/2,\qquad b=1501/2,\qquad
   \Lambda\ge\max(l,b)+1 .
$$
These choices precede (6). With $\sigma=R^{63}$ the remainder in (5) is $O(R^{31/4})$. All local terms vanish by (7). At each fixed $R$ the smooth separated correlations are differentiable along the path, and integration gives a difference $O(R^{35/4})$ between the endpoints. No differentiability of the chosen coefficients in (5) enters. The estimate is uniform in $v$. One can use any fixed finite weighted average of directions of total weight one.

## 4. Which fields occur at the endpoints?

At the first endpoint the inner pair is $S_* A$ with sum of tops $u=10$, at the second $S_*S_*$ with $u=6$. Use the base of the inner pair at 0 or $Re_1$, respectively. Distances in that pair in units of $t$ are fixed. Apply Expansion Theorems 1 and 3 at order $u$ with loss $1/4$. We first describe the averaged local coefficient $D_t$ in fixed quotient coordinates.

For $S_*A$, do the construction for the entire spin-$(2,0)$ multiplet generated by $A$. Its members are jointly closed, by covariance of the two charges. Start with one direction and its coefficient map from the multiplet into $U_{\le10}$. Rotate the map on output and inverse-rotate on input. By Symmetry (4) this is a valid coefficient map for the rotated direction. For the scalar pair the input is the trivial representation. Average to an intertwiner, projecting also to neutral charge since the input charge is zero modulo four in each case. This uses charge invariance and uniqueness in Expansion (2). One may realize the projection by a finite convex combination of representation matrices on the direct sum of the two spaces of maps, including the linear functional giving the vacuum number. Such a combination exists because the convex hull of a compact matrix group is closed in finite dimension. Choose it once, independently of $t$, so the same average is used on the two endpoints. Equivalently use Haar averaging. At the first endpoint the vacuum term averages to zero because there is no invariant functional on the spin-two multiplet. The coefficient on $A$ has spin $(2,0)$, weight 2 and charge 0. At the second endpoint the number is exactly $\xi_*$ and the local coefficient is a neutral scalar.

For a rotation $g$, the coefficient on the fixed input $A$ is $D(g)C_t(D(g)^{-1}A)$. Test each rotated product by the same $q$. Only then use the projected coefficient. For the reflected application of Ring 1(b), the antilinear reflection intertwines the spin actions by Symmetry 610–619. Reflection preserves neutral charge and exchanges the two current families. The reflected flux identity therefore transports exactness in the scalar sector, after a spin-frame change and a nonzero scalar. Orient the time coordinate so that the inner base lies at $+h$. Reflect the opposite word to evaluate Cauchy–Schwarz.

For each product in this average, its variation at the original fixed $q$ vanishes. Testing the expansion with $qW$ for fixed separated words, using (7)'s Ward rule and a finite separating family for $U_{\le u+1/2}$, gives
$$
        |qD_t|\le C t^{3/4},\qquad |D_t|\le C t^{3-u-1/4}.
$$
The first estimate uses $\omega(qW)=0$ and the second uses Expansion (2). Although $q$ does not commute with undotted rotations, we applied the Ward rule to the **rotated configurations with fixed input $A$**. On a complement of the kernel in the indicated sector there is a bounded inverse on the image. Replace $D_t$ by a cycle at cost $O(t^{3/4})$. By the [finite vanishing at top ten](FINITE.md#the-extra-image-at-top-ten) for the first case and reflected Ring Theorem 1(b) for the second, the cycle is $qY_t$ with
$$
                w(Y_t)\le u-1/2,\qquad |Y_t|\le C t^{-11}.           \tag{8}
$$
Use a fixed linear right inverse on the image. These estimates concern fixed field coordinates. The possibly large primitives are never passed to a limit.

## 5. Using that expansion beside the approaching singleton

For each detector row choose a plane at distance $h\asymp R$ from the inner base separating it from both the singleton and the fixed exterior. A unit normal pointing to the latter side is $(e_4+e_1)/\sqrt2$ at the first endpoint and $(e_4-e_1)/\sqrt2$ at the second. Take $h=R/(2\sqrt2)$. The cone condition in §3 gives a positive uniform distance of the exterior from the plane for all sufficiently small $R$. Rotate and translate the configuration using Symmetry. In these coordinates the required inner expansion can differ from the covariant one by $O(t^{3/4})$ in the quotient by the uniqueness clause of Expansion (2), as in Ring 424–429. Only finitely many rotations are needed.

The reflected norm of the singleton together with the exterior on the other side is $O(R^{-9})$. To see this, square the norm and expand the singleton and its reflected partner at scale $R$, leaving two mutually separated fixed exterior fields. The point shapes of that pair have bounded coordinates and positive uniform separation in these units, even when averaged over the singleton smearing. If the singleton has top $w\le7$, the vacuum pair costs at most $C R^{-2w-1/2}$ by the point bound (30) of Expansion and Cauchy–Schwarz at a bisecting plane. The remaining terms obey the same coarse bound by Expansion (2), for instance at order $2w$. The exterior-only bounds are uniform in these translations, rotations and reflections. Positivity and the graded reflection identity give the stated norm bound.

Since $t^{3/4}\le h$ for small $R$, the inner expansion error paired against that side is at most
$$
 C R^{-9} t^{-u-1/4}(t/h)^{u+1}
       \le C' R^{48-u-1-9}.
$$
The change of coefficient and the correction to a cycle cost at most $C R^{-9}t^{3/4}h^{-u-1/4}$ by (30). Both exponents in $R$ are positive, including for $u=10$. These estimates justify inserting (8) in the full tested expression, where the naive fixed-exterior estimate of Theorem 1 would not apply.

In the remaining local term move $q$ past the closed singleton to the exterior by (7). Apply Expansion Theorem 1 again, now at scale $R$ about the **original base $z$**, to $Y_t$ and the singleton. Work on a fixed basis for $Y_t$. The singleton can be integrated as point masses by Proposition 3, since its scaled offsets remain bounded away from the other point. The same is valid for the norm estimates above, by the uniform bounds on the compact separated configurations for each fixed $R$. All numbers and local terms through $b$ vanish under ${\cal L}'$. The summed error is at most
$$
 C R^{\,b+1-33/2-1/4-64\cdot11}=C R^{123/4}.
$$
Here $33/2$ is a common upper bound on the sum of tops. Growth of a coefficient has been paid before taking the limit. The only surviving number occurs at the second endpoint and multiplies the tested singleton $A$, whose smearing tends to $\ell(A)=1$. Thus the two endpoint limits are $0$ and $\xi_*$. Section 3 equates them. This proves (3) by contradiction, and (4) forces the death of the class.

The argument takes place after the two regulator limits. The order of choices is the fixed input list, $B$, the finite orders and $\Lambda$, the detector, then $R\downarrow0$ along interior levels with $t=R^{64}$. There is no interchange of two singular distance limits and no claim that tests can be fixed for all $\Lambda$.

## 6. The scalar and the first double primitive

The [finite argument](FINITE.md) gives the following exhaustive lists for the dotted singlets. At $(2,2)$ the only nonzero graded group is a line at 7. At $(5/2,3)$ the only one is a line at $25/2$. In each case the free possible tops are spaced by six. The lower target groups vanish, and there is no cohomology of possible incoming sources below $25/2$ in the latter sector. Consequently the target graded line lifts uniquely as a class in $H(7;2,2)$. The projective argument in the appendix allows the stated choice of $A$.

Lift a graded generator to $T$ of top $25/2$. Its variation has top below 13. Whenever the current top of $qT$ exceeds seven it is a graded cycle in a vanishing group. Subtract from $T$ a lift of a primitive of that graded cycle and descend. For the result $T'$,
$$
             qT'=a A+qL,\qquad w(L)\le 13/2.                         \tag{9}
$$
Two lifts of the same graded class differ by a lower input and a lifted graded boundary, the latter removable by subtracting an actual boundary. A lower input mapping into top seven can itself be reduced to $13/2$, by successively removing its leading graded cycles above that bound. Hence (9) defines (2) independently of all these choices. This is the connecting map for a drop of six in $w+n$, from 15 to 9. A choice of page number in a reindexed spectral sequence is unnecessary.

If $qX$ has top at most seven and the top $h$ of $X$ exceeds $13/2$, then $\operatorname{gr}_h X$ is a cycle. When its class vanishes, subtracting $qZ$ with $Z$ through $h-1/2$ strictly lowers $h$ and preserves $qX$ exactly.

By (3)–(4) there is a finite primitive of $A$. Project it to $(5/2,3,0)$. If its top exceeds $25/2$, its leading cycle is a boundary and can be subtracted without changing $A$. Below $25/2$ the same descent to $13/2$ contradicts the choice of $A$. At $25/2$ the leading class must therefore be nonzero and maps to $[A]$. This proves $a\ne0$, the first minimum in (1), and both ordinary vanishings by leading-term descent. In particular the incoming line has no closed lift.

At target bound 13, the double-image criterion in the appendix now gives a double primitive through 12. At $w=13$ the incoming bound is $25/2$ and the common primitive bound is $w-1=12$. If $A=Q_+Q_-Y$ with $w(Y)<12$, then $A=Q_-(-Q_+Y)$ with $w(-Q_+Y)<25/2$, contradicting the first minimum. Project to spin $(2,0)$, charge zero, since the alternating product of the two charges is an undotted scalar. This proves (1).

The word *unique* applies to a map between two multiplicity lines. Under $T_{\rm gr}\mapsto\lambda T_{\rm gr}$ and $[A]\mapsto\mu[A]$ its scalar becomes $(\lambda/\mu)a$. Equation (9) determines neither a preferred phase nor a value in terms of $\xi$. It does not give uniqueness of a primitive. The nonzero mixed-bracket constant in Symmetry (5) is a different number. A bounded class at top seven persists with its original adjacent bounds, even though its image on the full union vanishes.
