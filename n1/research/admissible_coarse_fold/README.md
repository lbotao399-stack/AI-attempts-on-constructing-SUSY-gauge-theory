# Local coarse-link coefficients on plaquette-admissible tori

The Wilson [follow-up scope review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/87d00813a98f6242ccf32d16198f39d3de8b7e2f/n1/research/stage40_followup_20261124/extraction/final_score_scope_review.md) records 36/100 at the input revision of [PR #36](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/36). This note addresses one question about localization. Given a background-dependent coefficient and a box of coarse links, how can we define a coefficient of those links alone while preserving plaquette admissibility and gauge covariance?

## An explicit section of restriction

Use a rectangular periodic lattice $\Lambda=\prod_{j=1}^4\mathbb Z/L_j\mathbb Z$ and ordinary $SU(2)$ link fields. Oriented edges carry their coordinate labels. A reversed edge carries the inverse link. For an elementary plaquette $p$, let $V_p$ be its boundary transport. Fix the domain

$$
\mathcal A_\delta(\Lambda)=
\{V:\|1-V_p\|\leq\delta\ \text{for every elementary plaquette }p\}
$$

with the matrix operator norm. The construction also preserves a strict bound. Both conjugation and inversion preserve the distance to the identity in this norm.

Let $S=\prod_j I_j$ be a box subcomplex. Each $I_j$ is either the full labelled circle or the path from a chosen vertex $a_j$ through $k_j$ consecutive positive edges, with $0\le k_j\le\lfloor L_j/2\rfloor$. A singleton path has no coordinate edges. Choose the identity map on full-circle factors. On a path factor, write $t$ for the representative of $x-a_j$ in $\{0,\ldots,L_j-1\}$. Map the vertex to the following coordinate relative to $a_j$:

$$
r_j(t)=
\begin{cases}
t & 0\le t\le k_j,\\
\max(0,2k_j-t) & k_j<t<L_j.
\end{cases}
$$

Use $r_j(L_j)=0$ when mapping the last edge across the periodic seam. The successive increments in these integer coordinates are $+1,-1$ or zero. Map the edge to the oriented patch edge with that increment, or collapse it for zero. This also specifies labels when there are two parallel edges on a circle of length two. On a full-circle factor retain each edge with its original label, including its seam. For example, on a seven-cycle a path of length three gives the vertex list $0,1,2,3,2,1,0$ and a collapsed closing edge.

The product map $r$ fixes $S$. Given any field $u$ on $S$, define $E_Su$ on the full torus by pulling back the links along $r$. The value on a collapsed edge is the identity. In an elementary square each of the two coordinate increments is independent of the perpendicular coordinate. If either increment vanishes, the image boundary retraces. If both are nonzero, its four edges give one plaquette of $S$, up to a change of starting vertex and orientation. Thus every target plaquette is the identity or conjugate to an input plaquette or its inverse. This proves that $E_S$ maps every internally plaquette-admissible patch into $\mathcal A_\delta(\Lambda)$, and restriction of $E_Su$ to $S$ gives $u$. Large boxes can be exhausted with full-circle factors whenever the chosen path would exceed half the circumference.

For a patch gauge transformation $g$, the link transformation law gives

$$
E_S(g u)=(g\circ r)\,E_Su .
$$

This applies also to collapsed edges because their two endpoints map to the same vertex. Fix an observable tensor $F_\Lambda(V)$ whose free color slots all belong to vertices in $S$. Assume $F_\Lambda$ is covariant in those slots and invariant under gauge transformations at the other vertices. The patch function $u\mapsto F_\Lambda(E_Su)$ then has exactly the original covariance on those slots. Applying the same substitution to all the coefficients of a finite Grassmann polynomial preserves its ordering, degrees, and pointwise algebraic identities. Each coefficient requires a patch containing its free transformation slots. The fold is a deterministic substitution and does not represent an integration over the discarded links.

## Error and first derivatives

Write $P_SF(V)=F_\Lambda(E_S(V|_S))$. This is a projection onto functions of the links in $S$, with sup norm at most one. For the fiber oscillation

$$
\omega_S(F)=\sup_{\substack{V,W\in\mathcal A_\delta(\Lambda)\\ V|_S=W|_S}}
                 \|F_\Lambda(V)-F_\Lambda(W)\|
$$

the uniform error is at most $\omega_S(F)$. For a nested exhaustion $S_0\subset\cdots\subset S_n=\Lambda$, use $P_{S_0}F$ and the successive differences $P_{S_j}F-P_{S_{j-1}}F$. Each difference depends only on $S_j$ and has norm at most $\omega_{S_j}(F)+\omega_{S_{j-1}}(F)$. They telescope to the exact original coefficient. A useful decay bound requires an estimate of the oscillations of the actual coefficient.

There is a first-derivative bound even when many exterior links map to the same patch edge. For a nonempty set $X$ of root vertices in $S$, let $d(X,e)$ be the distance to the nearer endpoint of $e$ in the periodic graph metric. Write $\|D_eF\|$ for the largest directional derivative for a unit tangent at a single positive edge, with a bi-invariant tangent norm. Assume the derivatives exist in an open neighborhood of the fields used, or work strictly inside the plaquette bounds. For $s\geq0$,

$$
\sum_{e\in E^+(S)} e^{s d(X,e)}\|D_e(F_\Lambda\circ E_S)(u)\|
\ \le\
\sum_{f\in E^+(\Lambda)} e^{s d(X,f)}\|(D_f F_\Lambda)(E_Su)\|.
$$

The chain rule sums only over preimages of $e$ with either orientation. Inversion is an isometry for the bi-invariant norm. Each noncollapsed positive edge occurs in exactly one such sum. Since $r$ fixes $X$ and maps each edge to at most one edge, $d(X,r(f))\le d(X,f)$. This proves the inequality without a volume multiplicity factor. It controls the folded first derivative in this specific norm. A bound for the derivative **error** of a shell, or a root norm in a different convention, would require further estimates.

## A coefficient for which the error has a spatial bound

Suppose a matrix $D(V)$ on a finite site and spin-color space satisfies the following uniform hypotheses on $\mathcal A_\delta(\Lambda)$:

* $\|D(V)\|\le M$ and $\|D(V)^{-1}\|\le 1/m$ with $m>0$.
* Its matrix range is at most $L\ge1$. The row and column sums of the off-site block norms are at most $h>0$.
* Every nonzero block in row $x$ depends only on gauge links with both endpoints in the vertex ball $B_c(x)$, including the actual oriented links on periodic seams.

Take a patch $S$ containing all vertices and labelled edges of $B_R(X)$, including the edges with both endpoints in that ball. Let $W=E_S(V|_S)$. For the projections $\Pi_X$ onto site variables, set

$$
B=2/m,\qquad \theta=L^{-1}\log(1+m/(2h)),\qquad
b_R=\max(0,R-c-L).
$$

Then

$$
\|\Pi_X[D(V)^{-1}-D(W)^{-1}]\Pi_X\|
\le 2M B^2 e^{-2\theta b_R}.
$$

For a set $Y$, conjugate $D$ by the diagonal multiplier $\exp[\theta d(\cdot,Y)]$. The conjugation error is at most $h(e^{\theta L}-1)=m/2$ by the block row and column sums. Invert via the Neumann series to obtain $\|\Pi_ZD^{-1}\Pi_Y\|\le B e^{-\theta d(Y,Z)}$ for all nonempty sets $Y,Z$. The same bound holds for both backgrounds. A row at distance at most $R-c$ from $X$ agrees in the two matrices. For a column at distance at most $R-c-L$, any contributing row is at distance at most $R-c$. Consequently $D(W)-D(V)$ has both supports at distance at least $b_R$ from $X$. Insert those two support projections in the exact identity

$$
D(V)^{-1}-D(W)^{-1}
=D(V)^{-1}[D(W)-D(V)]D(W)^{-1}
$$

and use $\|D(W)-D(V)\|\le2M$. The proof works for any two admissible backgrounds agreeing on the patch, so it also bounds $\omega_S$ of this compressed resolvent. For a Majorana kernel $(C D)^{-1}$ with a fixed on-site unitary $C$, right multiplication by $C^{-1}$ preserves the same estimate. Local source rows $F$ supported in $X$ and determined inside $S$ contribute a factor at most $\|F\|^2$ to the bound on $F^T(CD)^{-1}F$. An additive local contact determined inside $S$ agrees at both endpoints.

## Scope at the Wilson input

These results give intrinsic dependence on patch links at a fixed lattice size. The construction preserves the stated plaquette bound. A fold may change global holonomies and topological sector. Sector conditions, other admissibility tests and membership in a specified interacting family therefore need their own proof. Boundary conditions on fermion fields must be implemented in $D$ at both endpoints. An operator gap obtained only in a mass window must hold uniformly on the claimed scale family. A local function obtained from $F_\Lambda$ may also retain explicit dependence on the ambient volume $\Lambda$.

The endpoint estimate applies to a fixed-background inverse with the listed local dependence. For coefficient functions obtained **after compact gauge integration**, the required fiber oscillations, coefficient tails, source-contact estimates, and scale-compatible joint norm still have to be proved for those functions. Extracting the retained Wilson operators also requires identification of their tensor structures on the actual blocked theory. The proposed fold and bounds earn zero construction points at the cited assessment.
