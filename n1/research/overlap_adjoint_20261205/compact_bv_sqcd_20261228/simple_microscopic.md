# Total variation of microscopic gauge fields in the vacuum and saturated sectors

We prove a local law at the logarithmically running coupling. It applies to a slowly growing array of links, to every compact connected simple group, and also to the positive gauge laws obtained from saturating a prescribed number of zero modes. The observables can be arbitrary bounded Borel functions on the array. A linear approximation to a plaquette inside such an observable would not be justified by convergence in probability. We will instead change variables before the Gaussian comparison.

## 1. Result

Use [Pressure](simple_pressure.md), its two kinds of positive laws, normalizations, link group, coweight choices, notation and hypotheses. Here $L$ is an open comparison box side, and $b\ge2$ an integer patch side in **numbers of sites**, distinct from the cochain specifying a background. For each translate $\Lambda_x$ of the $b^4$-site cube take all its internal links. In the lifted description first correct these links by a central primitive of the background in the cube as in Pressure section 2. Any two such primitives differ by a central site gauge change. This prescription uses the same ordinary group law in the patch in either description, with the appropriate link group.

Use an ordered coordinate tree on the patch rooted at its lower corner. For each nontree edge form the loop from the root to its beginning, along the edge, then back from its end on the tree. Consider the vector
$$
                     Y_x=\sqrt{\beta}\,(\log U_{\rm loop})_{\rm nontree}.
                                                                    \tag{1}
$$
Use a fixed small conjugation-invariant exponential chart at identity and a common extra value $\partial$ if any logarithm fails. Let $\mu_x$ be its law. This is the law in the actual root frame. It is invariant under simultaneous color conjugation by gauge invariance.

The comparison law $\gamma_b$ can be specified without a gauge propagator. On square-summable real lattice two-cochains on $\mathbb Z^4$ let
$$
   P_\infty=\operatorname{proj}_{\overline{\operatorname{im}d_1}}
$$
for the unit-mesh oriented curl $d_1$. Use a centered Gaussian curvature with this covariance, independently in each of the $d$ Lie components in the pricing metric. This means its finite joint Gaussian marginals. Restrict to the internal faces of the patch. It is closed and in the range of the open curl. Invert the open curl on the patch tree slice to obtain $\gamma_b$. Equivalently use the linear plaquette sums for the loops in (1). The Fourier covariance at $p\ne0$ is
$$
       P_\infty(p)=
          \frac{(q\wedge)(q\wedge)^*}{|q|^2}\bigg|_{\Lambda^2},
          \qquad q_\mu=e^{ip_\mu}-1 .                              \tag{2}
$$
This fixes all contact covariances and keeps the closed-form constraints. The law is on a vector space of dimension $d(3b^4-4b^3+1)$, the number of free edge coordinates. No limiting Gaussian mass is assigned to $\partial$.

**Theorem.** Put
$$
     L=\left\lfloor\left(\frac{\beta\log\beta}{b^7}\right)^{1/9}
                                                      \right\rfloor,\qquad
     e_b=\frac{\log\beta}{L}.
$$
If $b^{43}(\log\beta)^8/\beta\to0$, then at large $N$
$$
        \frac1V\sum_x\|\mu_x-\gamma_b\|_{\rm TV}
             \le C\left(\sqrt{b^4 e_b}+\frac{b^2}{L}\right)
                      \longrightarrow0 .                           \tag{3}
$$
The constant is independent of $b,N$ in this regime. In a translation-invariant law the same bound holds at **every** given translate. This includes the vacuum, the pure gauge laws in fixed topology and the saturated law with all profiles constant. In the lifted case compensate a change of the representative of the background by a central change of links. With arbitrary fixed nonconstant nonnegative saturating profiles (3) holds in spatial mean, including the supremum over tests **inside** that mean.

Equivalently, for the whole internal link array one can sample the tree coordinates from $\gamma_b$, exponentiate after dividing by $\sqrt\beta$, set tree links to identity and apply independent Haar gauge rotations at all nonroot sites. This law differs in total variation from the actual corrected links by the same upper bound up to constants. Indeed the original rotations along the tree have that law independently of its tree-gauged links, by the group action fixing the root and gauge invariance. The exceptional probability in (1) is itself bounded by the comparison error. This form of the theorem restores all the gauge variables, including those on which a gauge-dependent measurement can depend.

For example one plaquette log, rescaled by $\sqrt{\beta}$, has limiting covariance $1_d/2$. In (2) the diagonal in orientation $\mu\nu$ is $(|q_\mu|^2+|q_\nu|^2)/|q|^2$ with torus mean $1/2$. A patch tree can be chosen so that this plaquette is one fundamental loop, using the two lowest axes at the root. For a specified orientation use the corresponding coordinate order in the proof. Consequently the rescaled Wilson deficit $\beta s(P_p)$ converges in law to $\chi^2_d/4$ in the invariant cases. The sum over six orientations has the expected leading energy $3d/2$ per site. Convergence of the mean follows from Pressure (3) with the symmetry between orientations when available, or from the corresponding summed limit and nonnegative uniform integrability. This is a statement at microscopic distances $b/N\to0$. It makes no assertion that a theory at positive physical separation is Gaussian.

## 2. The local Gaussian projections

We collect bounds uniform in the patch side. Write $P_\Omega$ for the orthogonal range projection of the open real curl $B_\Omega$ on a comparison box $\Omega$. For an internal patch $A$ denote by $R_A$ the restriction to its faces, $H_A=\operatorname{im} B_A$, and
$$
             C_{\Omega,A}=R_A P_\Omega R_A^* .
$$
Use $C_{\infty,A}$ for the analogous restriction of (2). They act on $H_A$. In fact the restriction of any curl to a cube lies there, the closedness identity holds for the closure as well, and the open cubical complex is contractible. We claim
$$
          c\,1_{H_A}\le C_{\infty,A}\le C_{\Omega,A}\le1_{H_A}.     \tag{4}
$$
The middle inequality follows from the variational formula for a projection applied to a face test supported in $A$. In the supremum over all curls of the squared pairing divided by the squared curl norm, restricting the curl to $\Omega$ preserves the numerator and decreases the denominator. The upper bound is immediate.

For the lower bound we give a bounded extension of any $F\in H_A$. First solve $B_A X=F$ with $\|X\|_2\le C b\|F\|_2$ by the **linear** version of the averaging argument of Pressure (6) on this cube. It applies to any initial potential of $F$ since the linear root change leaves $F$ fixed. Reflect that solution across all the faces of the cube to a cube of triple side up to the repeated boundary layers. Explicitly on a coordinate interval $[0,b-1]$ use the lattice folding map from $[-(b-1),2(b-1)]$ with slopes $-1,+1,-1$. Pull back the oriented edges, with a sign for a reversed edge. This commutes with taking the plaquette curl since every unit plaquette maps onto a unit plaquette with its orientation sign. Each edge and face is repeated at most a fixed number of times. Multiply the extended edge field by a scalar cutoff equal to one on the original cube and zero at the outer boundary with edge differences bounded by $C/b$. For example use a Lipschitz cutoff in the distance to the original cube, evaluated at edge midpoints and zero in the outer layer, extending by zero. For the finitely many smallest sizes extend by zero directly and enlarge the constant. The product estimate on each face gives
$$
        \|d_1 X_{\rm ext}\|_2\le C\big(\|F\|_2+b^{-1}\|X\|_2\big)
                                       \le C'\|F\|_2 .
$$
The curl agrees with $F$ inside. Using this curl in the variational formula with test $F$ proves (4).

Uniform control of the difference in (4) will also be useful. Let $r$ be the distance of the patch to the boundary of $\Omega$ in lattice steps. Then
$$
         \operatorname{tr}_{H_A}(C_{\Omega,A}-C_{\infty,A})
                     \le C b^4/(1+r)^2 .                            \tag{5}
$$
For a unit coordinate face test $\eta$ in $A$, write $\delta=d^*$ in the lattice cochain complex, and use Fourier variables for
$K=(d\delta+\delta d)^{-1}d\eta$. This is a three-cochain with Fourier norm $O(|p|^{-1})$ at zero and thus in $\ell^2$. The exterior identity $\delta d+d\delta=|q|^2$ in Fourier space gives $\delta K=(1-P_\infty)\eta$. Center coordinates at the tested face. The first momentum derivatives of this last multiplier are $O(|p|^{-1})$ at zero and bounded outside a neighborhood. They are weak derivatives as well, since the boundary integral on a sphere of vanishing radius vanishes. Hence $\sum_z |z|^2|\delta K(z)|^2\le C$ by Parseval. Cut off $K$ to a ball inside $\Omega$ with radius proportional to $r$ and first differences $O(1/r)$, equal to one in the half ball. Then
$$
       \|\delta K-\delta(\chi K)\|_2
                 \le C/r+\|[\delta,\chi]K\|_2\le C'/r .
$$
The first term uses the second moment just proved. For large $r$ the cut-off divergence is orthogonal to all open curls in $\Omega$ by summation by parts on the interior. Thus the squared distance from $\eta$ to the orthogonal complement of the open curls is bounded by $\|\eta-\delta(\chi K)\|^2$. Subtract $\|P_\infty\eta\|^2$. The cross term vanishes since $P_\infty\eta$ is orthogonal to both divergences. This proves the diagonal difference bound $C/r^2$. Use the bound one for small $r$ and sum over the patch faces for (5). Colors just give a fixed multiplicity.

In particular the two centered Gaussians on $H_A$ with these covariances differ in total variation by at most
$$
                     C\min(1,b^4/(1+r)^2).                         \tag{6}
$$
Indeed conjugate the larger covariance by the inverse square root of the smaller, writing the result as $1+T$ with $T\ge0$. The relative entropy is $\tfrac12\operatorname{tr}(T-\log(1+T))\le\tfrac14(\operatorname{tr}T)^2$. Use (4)–(5) and Pinsker. Applying the same linear inverse of the patch curl to both laws preserves this bound.

## 3. A Gaussian entropy inequality

Let $\gamma$ be standard Gaussian on a finite real Euclidean space, $\mu$ another probability, and $P_j$ a family of orthogonal projections with $\sum_j P_j\le K\,1$. For the relative entropy $D$ one has
$$
           \sum_j D((P_j)_*\mu\,\|\, (P_j)_*\gamma)
                                       \le K D(\mu\,\|\,\gamma).    \tag{7}
$$
Here is a proof. For a positive bounded smooth density $f$ bounded away from zero, the projected density is its Gaussian conditional expectation. Its gradient on the projected coordinates is the conditional mean of $P_j\nabla f$. Weighted Cauchy–Schwarz therefore bounds its relative Fisher information by $\int |P_j\nabla f|^2/f\,d\gamma$. Sum over $j$. Apply this inequality at every time of the Ornstein–Uhlenbeck semigroup, which commutes with these conditional expectations by the independent Gaussian noise formula. Integration by parts gives the derivative of entropy equal to minus the Fisher information for generator $\Delta-x\cdot\nabla$, and the entropy tends to zero at infinite time by bounded convergence. Integrating proves (7). For a general density of finite entropy truncate above and below, normalize and smooth by a short semigroup time. Truncation gives $L^1$ and entropy convergence, smoothing gives $L^1$ convergence without increasing entropy, and lower semicontinuity after projection gives (7). An infinite right side needs no argument.

In the standard Gaussian on the direct sum of the ranges of the open curls, consider the output $R_A$ for each of several disjoint patches. Its nonzero singular values are bounded below by $\sqrt c$ by (4). The projection onto the row space of this linear output is therefore bounded by $c^{-1} R_A^* R_A$ as a quadratic form on the direct sum, with restriction and adjoint understood on that space. The sum is bounded by $c^{-1}1$ since the patches are disjoint. The output and the row-space projection determine one another by invertible linear maps on their ranges. Thus (7) applies with a constant **independent** of the number and sizes of patches, even though the Gaussian outputs are correlated. The same statement holds on adding independent Lie components.

## 4. Exact coordinates for a disjoint family of patches

Use the open boxes $\Omega$ of Pressure with the **new** $L$ in (3). The common denominator comparison is with $G_*(\beta)$ formed from these same new boxes. To check this, take $H=A L^4\log\beta/\beta$ as before. The upper bound in section 3 of Pressure has energy error $O(L\sqrt{LH})$ and root and Haar costs per site $O(L^{-4}\log L+LH)$. The spectral bounds of section 5 there use a separate boxing independent of $L$. In the lower bound of sections 4 and 6 the boundary cost per site is $O(e_b)$, the seed error uses $O(L/N^2)$, the internal truncation uses $C_1\sqrt{L\log\beta/\beta}$, and the analytic ray costs are no larger than before. The tail and tilted boundary estimates still apply since $L\to\infty$ and $L\le(\beta\log\beta)^{1/9}$. In particular, putting $p_{\rm free}=1$ for the pure gauge case, the denominator is bounded below by
$$
              p_{\rm free} G_*(\beta)\exp(-C V e_b).
$$
On the shell $\mathcal S=\{E\le A_1 V\log\beta/\beta\}$ we can bound the nongauge factor above by $p_{\rm free}\exp(C V e_b)$. This includes a possible topology indicator. Outside the shell the probability under the full law is at most $e^{-V}$, increasing $A_1$ once. Condition on the shell from now on. All these bounds hold because $\varepsilon_\beta\le e_b$ and
$$
     \delta_0=C_0\sqrt{LH},\qquad
     b^{7/2}L\delta_0\le C e_b,\qquad
     b^4 e_b\to0,\qquad b/L\to0 .                                  \tag{8}
$$
The second inequality follows by raising the defining expression for $L$ to the ninth power. We choose $C_0$ for the chart estimate in Pressure.

Consider all patches wholly in a single open box. Split them into $b^4$ classes by the starting site modulo $b$ on each axis, measured from that box's lower corner. Work with one class at a time. In it the patches are disjoint. For each good box, defined by $E_\Omega\le H$, do the primitive change if needed and use the minimizing tree root of Pressure. Write $X$ for its tree logarithms, with zero on tree edges. We have
$$
         \|X\|_\infty\le\delta_0,\qquad
         \|X\|_2\le C L\sqrt{E_\Omega}.
$$
For a patch nontree edge $e$ write $\gamma_e$ for the patch tree loop and $\ell_e$ for its oriented sum acting on edge arrays. Define, **in the box gauge**,
$$
       F_e(X)=\log\prod_{a\in\gamma_e}\exp(\pm X_a),\qquad
       D_e(X)=F_e(X)-\ell_e X.                                      \tag{9}
$$
The product follows the walk, with a minus for a reversed edge. Extend $D$ by zero on every other edge of the box. Here $e$ can be a box tree edge. The chart in (9) is valid on the entire convex ball $\|X\|_\infty\le2\delta_0$ for large $\beta$, since each walk has length $O(b)$ and $b\delta_0\to0$. On this ball
$$
       |D_e|\le C\left(\sum_{a\in\gamma_e}|X_a|\right)^2,\quad
       \|D'(X)\|_{\infty\to\infty}\le C b^2\delta_0,\quad
       \|D(X)\|_2\le C b^{7/2}\delta_0\|X\|_2 .                     \tag{10}
$$
Indeed any mixed second partial for two specified positions in a product is bounded independently of its length by unitarity, the bounded exponential derivatives and the bounded log derivatives in a smaller chart. Taylor's formula at zero gives the first two bounds. To obtain the third, bound one path sum by $C b\delta_0$, square the other with a Cauchy factor $C b$, and count at most $C b^4$ traversals of each edge in this disjoint family. A single walk traverses any edge at most twice.

Let $R$ be subtraction of the gradient of the linear path potential along the **box** tree, making the resulting field zero on that tree. It preserves all loop sums and curls and $\|R\|_{\infty\to\infty}\le C L$. Use the square change on the box tree slice
$$
                       X'=X+R D(X).
$$
Its derivative differs from identity by at most $C L b^2\delta_0\le C e_b$ in the supremum norm. Integration on straight segments proves injectivity on the ball and the eigenvalue bound gives a log absolute Jacobian bounded by $C L^4 e_b$ in either direction. The crucial two properties on the good set are
$$
        \ell_e X'=F_e(X),\qquad
        E_\Omega\ge(1-Ce_b)\|B_\Omega X'\|_2^2/2 .                  \tag{11}
$$
For the first, the only patch nontree edge in each walk is its own chord. For the second,
$\|B_\Omega(X'-X)\|_2=\|B_\Omega D\|_2\le C\|D\|_2\le C e_b\sqrt{E_\Omega}$
by bounded incidence and (8)–(10). Apply Pressure (7). This argument controls the joint Jacobian even when the box and patch trees are incompatible. No enlargement of a Borel test set is needed.

## 5. A bound on relative entropy per site

Record one good or bad flag per box and
$$
                  Z_\Omega=\sqrt\beta B_\Omega X'
$$
on the good boxes. At every bad box attach an independent dummy standard Gaussian on $\operatorname{im} B_\Omega$ in all Lie components. This defines a probability on flags and vectors for the shell-conditioned law, including the auxiliary randomization. Compare with the product reference $\nu$ of independent standard Gaussians on these spaces, independent of Bernoulli flags of bad probability $q_L=\exp(-c L^4\log\beta)$ on each box for a fixed small $c>0$.

Here are the density bounds for that comparison. Before normalization discard the crossing and collar factors bounded by one and bound the nongauge factor on $\mathcal S$ as above. A bad box has remaining integrated weight at most $e^{-\beta H}\le G_\Omega(\beta) q_L^2$ by increasing $A$ in advance. For a good box, first work separately at each possible selected root. Haar elimination is valid with the root selection indicator inside the integral. After the change (11) we can discard the image indicator in the upper bound. By the Haar chart bound, (11) and the definition of $G_\Omega$ the resulting density relative to standard Gaussian on the curl space is bounded by
$$
       G_\Omega(\beta)
                 \exp\{ C L^4 e_b+C e_b\|Z_\Omega\|^2\}.
$$
Indeed the linear pushforward of the normalized Gaussian in Pressure (4) is standard on that space for *every* tree. The displayed bound includes the cost of summing over roots since $\log L\le C L^4 e_b$. The extra reciprocal good probability $(1-q_L)^{-1}$ can also be absorbed. Multiplying over boxes and using the denominator from section 4 proves that the joint density $f$ satisfies
$$
               f\le \exp\{ C V e_b+C e_b\textstyle\sum_\Omega
                                                  \|Z_\Omega\|^2\}
                         \quad \nu\text{-almost everywhere}.       \tag{12}
$$
All estimates were for arbitrary nonnegative tests of the flags and vectors, so no independence is needed in the actual gauge measure.

The total Gaussian dimension is at most $C V$. Squaring (12) and integrating against $\nu$, the Gaussian moment generating function gives
$$
       D(f\nu\,\|\,\nu)\le \log\int f^2\,d\nu\le C V e_b .           \tag{13}
$$
For the middle estimate use Jensen under $f\nu$, and for the last one use $-\log(1-4Ce_b)=O(e_b)$. Forgetting the flags can only decrease this entropy. Also write $J$ for the number of bad boxes. The entropy inequality applied to $\tfrac12|\log q_L|J$ and the Bernoulli generating function give
$$
    \tfrac12|\log q_L|\,\mathbb E_{f\nu}J
           \le C V e_b+C(V/L^4)\sqrt{q_L} .
$$
Thus the mean fraction of sites in bad boxes is $O(e_b/\log\beta)=O(1/L)$. The flags depend only on the original box energies, so this fraction is common to all classes.

## 6. Projection to the measured variables

For one class apply section 3 to the $Z$ marginal of (13). The sum of the relative entropies of its face restrictions to the patches, against their open-box Gaussian laws, is at most $C V e_b$. On each restriction invert the patch curl on its own tree slice, and average the result by a single independent Haar color conjugation at the patch root. These operations do not increase the relative entropies and the Gaussian comparison is invariant under that conjugation.

On a good box this gives exactly the shell-conditioned measurement (1) in distribution on the good event. Indeed (11) gives its coordinates in the box frame. A change from the actual root frame is just simultaneous conjugation, even if the change of frame depends on the original links. Averaging on the orbit removes this dependence because the actual root-frame law with the good and shell indicators is already invariant under conjugation. The central primitives differ on the patch by a site change, which also leaves the based loops unchanged. Only individual patch marginals are needed here. The randomization on the bad event can alter a marginal by at most that event's probability.

Sum the entropy bounds over the $b^4$ classes. Pinsker and Cauchy–Schwarz over at most $V$ translates give a mean total variation cost $C\sqrt{b^4 e_b}$. The mean contribution from bad boxes is $O(1/L)$ since each box accounts for at most its volume in starting sites. Patches meeting a boundary of the partition cost $O(b/L)$. To replace the Gaussian by $\gamma_b$ use (6). There are at most $C L^3$ possible starts per box at each depth $r$, and
$$
              \sum_{r\ge0}\min(1,b^4/(1+r)^2)\le C b^2 .
$$
This costs $O(b^2/L)$ in the mean. Removing the shell conditioning costs at most $e^{-V}$. These bounds prove (3) and hence the restored-link claim in section 1.

The argument works for any fixed choice of the described global form and kinetic blocks, with constants allowed to depend on that choice. It gives no uniform control as rank or the number of fields goes to infinity. A signed matter integral with fluctuating Yukawa terms would require a different comparison of the density in (12).
