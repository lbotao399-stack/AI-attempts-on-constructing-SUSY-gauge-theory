# A Euclidean prescription for mixed vertices at coincidences

## 1. Which product is being extended

Use the hypotheses of [Unequal internal distances](nested_scales.md). A vertex is one local field in its graded space $V$, which includes the mixed tensor fields of [Mixed fields](mixed_fields.md). Write $S$ for a separated Euclidean function as there, with the untwisted vacuum or a sector multiplier. At different vertices the labels may use the **same** factors. We construct products $T(F)$ with a test $f(x_1,\ldots,x_n)$, arbitrary in $C_c^\infty$, or Schwartz for expectations. In particular a time-ordered coincidence of two mixed vertices is allowed.

**Result.** There is a common prescription with the following properties.

* It gives tempered, translation invariant, spin covariant, graded symmetric distributions agreeing with $S$ at different points. It has the reflected adjoint property with the corresponding reflection of the sector functional. It works beside arbitrary other products on disjoint compact supports. In particular it applies to the untwisted state and to the normalized sum (5) of [Connected groups](connected_groups.md). In those states reflection positivity holds on the entire new list, and its reflection space is the **same** Hilbert space as for separated vertices.
* There are explicit approximations by integrated separated products, with a rate against separated exteriors. At each fixed resolution the configurations use actual distinct points at a positive minimum separation, with an upper bound on the number of points and finitely many local labels. Coincidence subtractions on a list use point fields with derivatives of the joint test on its coincidence diagonal. The prescription on a proper cluster is independent of the other insertions. All estimates are for each fixed list, without an assertion of uniform convergence as the number of vertices grows.
* The products have the global ghost law with local contact coefficients in [Mixed Ward identities](mixed_bv.md). The prescription here is a **choice of extension**. Even in one simple factor it can differ by contacts from an already specified renormalized product. In particular we do not multiply time-ordered distributions in overlapping position variables. We use the actual separated limit, plus specified subtractions, to fix a new prescription.

The construction uses one normalization of the vacuum for each exterior functional. The local coefficient maps are all determined in the untwisted reference system and use no division by the other vacuum numbers. The finite-order estimates below are intentionally generous. No claim of optimal scaling degree is made.

## 2. A quantitative approximation criterion

We first work in an **ordered list**, with root its first position $x=x_1$, kept fixed when working in relative variables $v_i=x_i-x$, $i\ge2$. We will average orderings in section 7. For each $x$, tests in this notation are functions $f_x(v)$, and $\|f_x\|_j$ denotes the maximum of all sup norms through derivative order $j$ in $v$. Put $K$ equal to the union of the coordinate projections of the support at that $x$, including $x$. We may enlarge it in bounds. For exterior point fields $W$ a positive distance away let
$$
           h=\min(1,\operatorname{dist}(K,\operatorname{supp} W)),
          \qquad \mathcal E_K(W)=N(W;K)                              \tag{1}
$$
in the notation of Unequal internal distances (1), with $h=1$ for the empty word. On unbounded test sets we first work in balls of radius $R\ge1$. Our constants can grow as fixed powers of $1+R$.

Here are the induction requirements for an ordered list $I$.

1. The rooted value $T_I(f_x;W)$ is a distribution of finite order in $v$ for each separated exterior. There are integers $B_I,k_I,D_I,C_I$ independent of $W$, and measures defining approximations $A_{I,t,p}(f_x)$ for each positive integer $p$ and small dyadic $t$. The approximation is a linear combination or integral of point words, independent of $S$. Its terms have the form
$$
           \int (\partial_v^\alpha f_x)(v)\,
                      P\big((x+v_i)_{i\in J}\big)\,d\mu(v),
          \quad |\alpha|\le k_I,\quad J\subset I,\quad v_1=0,       \tag{2}
$$
where $P$ is an ordered product with new local labels, or the unit. Repetitions of a position in $P$ are excluded. At most $|I|$ fields occur and their weights are bounded for fixed $I,p$. Their distinct positions are at distance at least $c_{I,p} t^{D_I}$ apart. The bound holds on each measure used with its specified output points.
2. Denote the cost in Unequal internal distances (1) at resolution $t$ by $N_t(P)$. The sum of the integrals of this cost against $|d\mu|$ in (2), on the given bounded set, is at most $C_{I,p} t^{-B_I}$. In particular
$$
                N_t\big(A_{I,t,p}(f_x)\big)
                              \le C_{I,p}t^{-B_I}\|f_x\|_{k_I}.     \tag{3}
$$
**The exponent $B_I$ and the test order do not increase with $p$.** The constants can. All output coordinates are in the original support projections. Scalar terms can be localized using evaluations of $f_x$ at $v=0$ and integrated in $x$ in the same way as other outputs.
3. For $t\le c_{I,p}h^{D_I}$ this same approximation works for each allowed $S$ and $W$ with
$$
  \left|T_I(f_x;W)-S(A_{I,t,p}(f_x)W)\right|
     \le C\, t^p h^{-C_I(p+1)}\|f_x\|_{k_I}\mathcal E_K(W).          \tag{4}
$$
The constant can depend on $p$ and the exterior labels and their number, but not on any point positions in the specified sets. In particular the exponents on $t,h$ are independent of **both** the weights and the number of exterior fields. All assertions are linear in the input test, and hold for slices of joint tests in additional variables. The constants for the estimates can be chosen with polynomial dependence on $R$ at fixed orders.

We will prove this criterion simultaneously with consistency on all disjoint regions. For the one-vertex case use the point field itself, taking $B_I\ge w+1$. If the label is the unit, one can omit the field keeping the coordinate in test operations. To preserve the ordinary convention for products with a unit, delete each input unit before the construction and integrate out its test coordinate. For precision the ordered construction below is **only** on lists of nonunit labels. A unit output is a number and is inserted by scalar multiplication. In using (2) for a list with additional unit inputs, a root can be chosen among nonunit inputs. If the fixed first coordinate is an omitted unit, take the resulting value by integrating the new root as well. The bound (4) with its original $K$ still holds.

## 3. Joining products away from the complete diagonal

Suppose the statement holds for shorter lists. Work in a region in which a partition $\mathcal P$ into at least two nonempty proper groups has cross distances at least $d>0$, $d\le1$. The groups inherit their original order. At first use
$$
          U^{\mathcal P}_{t,q}=\prod_{J\in\mathcal P} A_{J,t,q}     \tag{5}
$$
on the joint test, with the grouping sign and integration of all roots except the original first one. This is tensor application to the independent arguments of the test. A derivative on a group never differentiates its own root or an output field of a different group. In original coordinates the relative derivatives in a group keeping its first position fixed are ordinary partial derivatives in the other positions. Thus (5) has the form (2). Its test order and cost exponent for $t\le d$ can be taken to be $k_*=\sum_{J\in\mathcal P} k_J$ and $B_*=\sum_{J\in\mathcal P} B_J$, respectively. Costs multiply since the cross distances are at least $t$. Integrating roots in a bounded box costs at most a fixed power of its size. Estimates also hold on multiplying the test by a smooth cutoff of derivative cost $O(d^{-l})$ at order $l$, with an extra $d^{-k_*}$.

For every $p\ge1$ there is a limit $U^\circ$, independent of $\mathcal P$, with
$$
  |U^\circ(f_x;W)-S(U^{\mathcal P}_{t,q}(f_x)W)|
     \le C t^p \min(d,h)^{-C_*(p+1)}
                        \|f_x\|_{k_*}\mathcal E_K(W),                \tag{6}
$$
for $q=p+B_*+2$ and $t\le c_q\min(d,h)^{D_*}$. The exponents $C_*,D_*$ can be fixed over the finite set of partitions and the indicated cutoff costs. To see this, telescope the difference of (5) at $t$ and $t/2$. For the changed group freeze all the other terms of (2). Apply (4) twice with their point outputs added to the exterior. The separation from the changed group is at least $\min(d,h)$. The cost of this enlarged exterior is at most $\mathcal E_K(W)$ times the product of the other $N_{t'}$ costs with $t'\in\{t,t/2\}$. This last assertion uses the **actual individual distances** to $K$ for $W$, since all the frozen points are in $K$, and their separation from the varied group is at least $d$. Capping all the far exterior distances at $d$ would introduce an uncontrolled exponent depending on their weights. The estimate also holds for a joint test whose support is in the separated region, since each slice at a fixed choice of other positions still has the stated separation. All test differentiations on the frozen groups precede this application. Summing (3) for those groups costs at most $C t^{-B_*}$. This proves summability and (6), with spare powers. The same proof compares different sufficiently large $q$ at a fixed $t$ and shows the independence of the limit from $q$.

For two partitions valid on the same region, take their common refinement, whose cross distances are still at least $d$ after reducing $d$ to the smaller of the two bounds. For each group which splits, the induction assertion on disjoint sets identifies its rooted value with the refined product limit. By (4) and (6) at the smaller lengths the two approximations to the group differ by an arbitrarily high power of $t$ at fixed positive separations, tested beside the other frozen outputs. The costs of all those outputs have fixed powers independent of the chosen precision. Choosing that precision higher than their sum and telescoping proves equality with the refined limit. This proves consistency, using the assertion for length one as the starting case. The same argument works on arbitrarily many disjoint groups with the original root integrated too. One can restrict to a region of uniform margins by a finite smooth partition of a compact test support.

It follows that $U^\circ$ is defined off the **complete** diagonal. We use the following more precise organization. Choose a smooth radial cutoff $\chi$ in the relative variables, one on the unit ball and zero beyond radius two. Split the region toward zero by the annuli
$$
       \chi_s(v)=\chi(v/s)-\chi(2v/s),
                           \qquad s=2^{-j}s_0,\quad j\ge0,           \tag{7}
$$
and the outside cutoff $1-\chi(v/s_0)$, for a small fixed dyadic $s_0$. Write $U_s(f_x;W)=U^\circ(\chi_s f_x;W)$. On each annulus the cross distance can be taken to be $c_n s$ on a finite collection of partition regions. Indeed connect points at distance less than $c'_n s$. Connectedness would imply diameter at most $(n-1)c'_n s$, impossible on this annulus for small $c'_n$. A smooth partition with these margins and derivatives $O(s^{-j})$ at order $j$ follows by dilation from a finite cover of the unit annulus. On the outside region use a fixed lower bound proportional to $s_0$. For example, use the sum over bipartitions of products of smooth cross-distance cutoffs, dividing by their sum bounded below by one. This works with uniform derivatives also at large positions.

Take $k$ and $B'$ to be the maxima of $k_*$ and $B_*$ through all these partitions. We record a useful consequence of (6). For a fixed integer $D$ sufficiently large, $t_s=s^D$ and $h\ge s^{1/7}$, each $U_s$ has approximations $U_{s,p}$ of form (2) supported on the shell, with
$$
 \begin{split}
 N_s(U_{s,p}(f_x))&\le C_p s^{-B}\|f_x\|_k,\\
 |U_s(f_x;W)-S(U_{s,p}(f_x)W)|
     &\le C_p s^p\|f_x\|_k\mathcal E_K(W),                         \tag{8}
 \end{split}
$$
where $B$ is independent of $p,W$. The lower bound on $h$ can have any fixed positive constant in front. Use (6) at $t_s$ with requested precision $p+2$, increase $D$ beyond $3(C_*+D_*+1)$ and take $B=D B'+k+2$. The norm cost includes the partition derivatives and $N_s\le N_{t_s}$. If necessary decrease $t_s$ by a fixed dyadic factor depending on $p$ to satisfy the smallness assumptions, without changing $B$. The first bound holds also for the total variation costs of (2).


## 4. Local coefficients on a shell

Use the reference measurement map $\pi_b^x$ of Unequal internal distances. Keep its support away from the root by a fixed distance for all $b$. One can do this since at every finite top all the separating probes can be chosen in one fixed annular region by analyticity. Take $s_0$ small compared with this distance. Apply the measurement functionals to $U_s$ on its exterior argument in the **untwisted** system. The result is a local combination $P_{s,b}(f_x)$ at $x$, linear in the test. For $b\ge4$ and $h\ge c s^{1/7}$ it satisfies, enlarging $B$ by a fixed integer,
$$
 \begin{split}
   |(P_{s,b}(f_x))_u|&\le C_b s^{u-B}\|f_x\|_k,\\
   |U_s(f_x;W)-S(P_{s,b}(f_x)W)|
      &\le C_b s^{b-B} h^{-C'(b+1)} \|f_x\|_k\mathcal E_K(W).
                                                                  \tag{9}
 \end{split}
$$
Here and in the sequel the constants denoted by $C_b$ in estimates with $W$ may also depend on its finite list. Neither $B$ nor $C'$ depends on $b$ or the exterior list. To prove this use (8) with $p=\lceil b\rceil+3$ and apply the expansion (2) of Unequal internal distances to its point outputs with radius $2s$. The number of output points is at most $n$. Their **weights** can depend on $p$, which is why the exponent in that expansion was taken independent of the input weights. The error made in their measured components is at most $C_b s^p\|f_x\|_k$ by (8) at the fixed probes, and the additional cost to test those components is at most $C_b h^{-b-1}\mathcal E_K(W)$. The proof of the expansion permits a fixed smaller constant in its exterior gap condition, or one can decrease the range of $s$ since (12) there has slack. The bounded number of larger annuli for each $b$ only changes constants. This proves (9).

For $b'\ge b$ we also have
$$
          |(P_{s,b'}-P_{s,b})(f_x)|
                         \le C_{b',b} s^{b-B}\|f_x\|_k .            \tag{10}
$$
Indeed apply the measurements through $b'$ to the remainder in (9) at the fixed probe distance. The map is the identity on the whole lower list, even though the measurements for the two lists can be different. The high components in (10) also have the sharper $s^{u-B}$ bound. All these coefficients depend on relative variables only. For each component the bounds apply to the supremum norm of the indicated test derivatives on the shell. This follows by using those norms in the proof of (8) after multiplying by the shell partition. Such a coefficient is an integral of test derivatives against measures on the shell of total variation at most the same bound up to a fixed constant. Indeed extend the bounded functional on the image of the jet map into a finite direct sum of continuous functions on the closed shell by Hahn–Banach and apply the Riesz representation theorem. This representation is useful only in estimates and in realizing (2). The values are already fixed by the measured functional.

## 5. Extension on the complete diagonal

Choose integers $b_0\ge B+4$ with $b_0\ge4$ and $J\ge B+k+4$. Write
$$
              j_J f_x(v)=\sum_{|\alpha|\le J}
                       \frac{v^\alpha}{\alpha!}\partial^\alpha f_x(0).
$$
Use the ordered rooted prescription
$$
 \begin{split}
  T_I(f_x;W)={}&U^\circ((1-\chi(\cdot/s_0))f_x;W)\\
       &+\sum_{s\le s_0}
                \big[U_s(f_x;W)-S(P_{s,b_0}(j_J f_x)W)\big].         \tag{11}
 \end{split}
$$
The polynomial input is used only on a compact shell. Thus all the added terms per shell are **local point fields at the root multiplying derivatives of the test at coincidence**. When $f_x$ is zero near $v=0$ the sum gives precisely $U^\circ$. This proves the consistency on disjoint regions used in section 3.

The series is absolutely convergent as a series of the displayed differences. Indeed for $c s^{1/7}\le h$ apply (9) at $b_0$, then use
$$
     \|f_x-j_J f_x\|_{k,\operatorname{shell}(s)}
                      \le C s^{J+1-k}\|f_x\|_{J+1}.                \tag{12}
$$
The second contribution is at most $C s^{J+1-k-B} h^{-b_0-1}\|f_x\|_{J+1}\mathcal E_K(W)$ by the coefficient bound in (9) and (3) of Unequal internal distances. For fixed $h>0$ all remaining annuli are finite in number. These estimates give a rooted distribution with test order $k_I=J+1$. In particular no summation of vacuum numbers outside a compensating difference has been used. The order $b_0$, the Taylor order and the initial annulus can be chosen once on each list of basis labels, using the same choices across symmetry partners. Extend by multilinearity. A fixed filtered basis ensures consistency when additional labels are considered. To ensure covariance use invariant complements at each top, and common numerical choices on each tuple of such finite-dimensional pieces.

## 6. Why the next induction step is possible

Replacing (11) by just the summands with $s\ge t$ gives a low accuracy approximation. Repeating the gluing with this accuracy alone would cost powers from other approximants that the error might not pay. Here is a high accuracy version with the **same prescription** (11).

For $s\ge t$ and the outside term, replace just $U^\circ$ in (11) by (5) on the partitions of section 3, with common inner resolution $t^D$ and (6) at precision $p+3$. Adjust the fixed dyadic prefactor if needed. Assume $t\le c h^{D_I}$ with $D_I\ge8$ sufficiently large. All the cross separations of these terms are at least $c_n t$ and $h\ge c' t$. Thus (6) and the choice of $D$ in (8) give an error at most $C_p t^p\|f_x\|_{k_I}\mathcal E_K(W)$ after summation. The absolute $N_t$ cost is at most $C_p t^{-D B'-k-2}$ for the unsubtracted terms with the test norm removed. This follows directly from (3) for the shorter lists, since $N_t\le N_{t^D}$ on those lists. There are only $O(1+|\log t|)$ annuli. The local subtractions have a total cost at most $C t^{-B-b_0-2}$ by (9) and the fact that on a single local output $N_t$ costs at most $t^{-u-1}$.

For $s<t$ put $b=b_0+p+2$ and use instead the local sum
$$
             \sum_{s<t}\big[P_{s,b}(f_x)-P_{s,b_0}(j_J f_x)\big].
                                                                  \tag{13}
$$
The error is at most $C_p t^p h^{-C_I(p+1)}\|f_x\|_{k_I}\mathcal E_K(W)$ by summing (9), with fixed $C_I$ large enough. For components $u\le b_0$ write the summand as
$$
           (P_{s,b}-P_{s,b_0})(f_x)
                    + P_{s,b_0}(f_x-j_J f_x).
$$
By (10), (12) these are bounded by $C_p s^3\|f_x\|_{k_I}$ or better. Use this **combined** estimate to represent the low components by measures of jets. One can use the closed ball of radius $2s$ in (12), or integrate the Taylor remainder along radial segments. All these terms output only at the unchanged root. For $u>b_0$ use the higher component bound in (9). The whole component on this tail has variation at most $C_p t^{u-B}$, so its cost after multiplication by $t^{-u-1}$ is at most
$$
                                C_p t^{-B-1}.                      \tag{14}
$$
The powers of $u$ cancel, whatever precision was required. For finitely many low components the cost is at most $C_p t^{-b_0-1}$. This proves the desired bound with a single $B_I$ independent of $p$ for all terms. The number of components depends on $p$ and is part of the constant.

All the nonlocal outputs in (2) come from the outside and $s\ge t$ parts. Their separation is at least a constant times $\min(t,\min_{J\subsetneq I} t^{D D_J})$, up to the fixed prefactors. Increase $D_I$ to cover this and the condition for (4). For measures on the infinite local tail the absolute convergence just proved gives finite jet measures. Output support is preserved since each evaluation in (2) uses a sublist of that evaluation's coordinates. This finishes the induction. In particular for fixed $W$ the bound on $T_I$ itself can be taken polynomial in $1/h$, by using $p=1$ and $t$ comparable to $c_{I,1}h^{D_I}$ in (3)–(4) and applying the elementary bound (3) of Unequal internal distances. No exponent in this argument uses the weights of $W$.

Translation invariance of the relative prescription allows the same measures at every root. On increasing compact sets, only integration of the other roots in (5) and the analogous finite lower constructions incur volume factors. The estimates at the measurement probes are at bounded relative distances. The kernel estimates of Unequal internal distances are global. This proves the stated polynomial dependence on $R$. Applied at $W=1$ and integrated in the root, the result extends to Schwartz tests by a partition into dyadically increasing boxes and rapid decay of the fixed test derivatives there.


## 7. Symmetry, physical states and a lattice prescription

Integrate the root against the given joint test and average over the $n!$ orderings, returning the graded sign for the permutation. Call this prescription $T$. Its factorization on disjoint groups is still the same product of the corresponding $T$'s. Indeed a uniform ordering induces **independent uniform orderings** on the specified disjoint sublists, and (6) is independent of their interleaving after restoring the sign. The approximations (2)–(4) are now finite averages with the root of the corresponding ordering integrated, and the test norm can use all ordinary derivatives. The use of relative variables never requires a test at a fixed physical origin.

All operations can be taken spin equivariant. Choose radial cutoffs and the covariant measurements of Unequal internal distances, and use the same choices for all components of a multiplet. Independence in (6) removes the choices of partition used in estimates. For reversal use the graded reversal on the ordered inputs with conjugation and individual reflections, or keep the order and use its reversal sign. These rules agree on separated functions. By induction (5) at the limit has the same rule, since all groups have the same output parity as their total input. At (11) the measured coefficient map intertwines that rule by construction in the untwisted state. In applying it, the unit can occur only on even words. Thus reflection of the final functional is the prescribed reflected functional, in particular for both positive states of section 1. The approximations may use these same symmetric choices, or be averaged over the coordinate symmetries after applying (3)–(4). A rotation acts by fixed matrices at each finite top, and the distance costs are unchanged.

For disjoint group tests, take a common sufficiently large $p$ in their approximations and let $t$ decrease. The proof of (6) applies again to any fixed number of such groups. It also shows that two approximations of a given group at comparable resolutions differ beside the others by at most
$$
                   C t^{p-\sum_{\rm others} B_J}                   \tag{15}
$$
at fixed margins, for fixed tests. A lower bound on $p$ depends only on the finite collection of groups. One can increase it freely, since $B_J$ do not change. Limits of products are therefore independent of the precisions once sufficiently large. The same argument permits taking one group limit against the others and then taking their limits. To justify this, first replace an already limited group by a much more accurate approximation at the common scale in (4), choosing the precision to absorb the absolute costs of all unremoved groups. Equivalently use (6) for the partition of this group and those other groups. We give a useful consequence for reflection without needing any estimates on arbitrary vectors.

Translate the supports of a test into the open positive-time half-space. For a fixed $t,p$ all outputs of (2) are words at separated positive-time points. Their classes exist smoothly there by the reflected point functions and the point estimates, so the integrals of (2) are genuine Hilbert vectors. Their norm is bounded at fixed resolution by (3) and the bound on the reflected products, using the positive distance to the plane. Write $A_t$ for the integrated approximation with precision $p$. By (4), applied to either side of the reflected square, one gets
$$
              \|[A_t]-[A_{t/2}]\|^2\le C t^{p-B_I}.                 \tag{16}
$$
Use $p>B_I$ and sum the square roots dyadically. In fact the exponent can be made arbitrarily large on a fixed list by increasing $p$. The limits are independent of sufficiently large $p$ by the same comparison at equal resolution. By disjoint factorization their Gram matrix is exactly the matrix of $T$ on the reflected products. Therefore it is positive. The isometry has dense range since products of individual separated fields are unchanged. In particular no new states have to be added for the coincident insertions. Identities against separated word vectors determine the class even on a nonproduct vacuum. The proof also works with any finite number of disjoint positive-time groups, by (15) on each side. The converse order of limits on such separated groups follows directly from vector comparison whenever the common cut separates them.

Here is one prescription on the compact regulator. It is meant to specify the **order** of the limits. It gives no lower power bound on the permitted splitting widths.

1. Choose the coefficient measures using the fixed separated continuum tests and the recursion (5), (7), (9), (11), (13). This is a renormalization condition in the reference state. At fixed $p,t$ and compact test supports the variation is finite. Each output consists of at most $n$ vertices of bounded tops and a uniform positive separation between its different points.
2. For these separated outputs replace each point by a small smooth translated bump in an independent coordinate for each participating factor. Integrate against the measures (2), with the stated derivatives of the original test. The result is a finite sum of **smooth joint tests** of the factor labels. Indeed any fixed number of bump derivatives is bounded at fixed widths and can be integrated against finite variation. Keep the widths smaller than a fixed fraction of the positive separation. For distinct groups use the same construction, staying inside slightly larger disjoint regions.
3. Evaluate those tests by the quotient lattice prescription of Connected groups (3). The first two limits there, followed by removal of the bump widths, give the approximations just used. The last step follows uniformly from (3) of Unequal internal distances on the separated regions at this fixed resolution. Now remove $t$ using (4), (15) or (16). This is a nested limit of the original compact observables with the indicated smearing and counterterms. A countable collection of such tests and words admits the usual single diagonal of resolutions, bump widths, periods and depths by approximating the first $j$ to $1/j$ or better.

Thus the Euclidean prescription uses no new measure and is compatible with the physical point fields. It concerns these coefficient tests. A uniform locality-in-lattice-units assertion for the smearing kernels at nonzero cutoff, or estimates on separately marked bare terms before the subtractions, would require other bounds.
