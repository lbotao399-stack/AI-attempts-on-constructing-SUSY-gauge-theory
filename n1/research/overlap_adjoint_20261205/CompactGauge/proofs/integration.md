# A joint coefficient estimate without conditioning on a rough exterior

## Exact factors

Use [the physical fiber](fiber.md). Write $N$ for the number of
coarse cells and $q=3(b^4-1)N$ for the number of free links, each
of dimension $d$. At the stationary field a star means evaluation at
$v_*$. In each orbit use its own coupling $g_0$, dimension $d_0$,
plaquette dimension $l$, Wilson parameter $\beta$ and collar $w$.
After the free linear substitution the scalar reference, before the
stationary smooth collar ratios, is exactly

$$
\begin{aligned}
 &T_{{\rm sc},*}(2\pi)^{qd/2}(\det T_J)
       \prod_{\substack{e\\\mathrm{free\ links}}}\mathcal J(v_{*e})\\
 &\quad\cdot\prod_{\substack{\mathrm{orbits}\\\mathrm{of\ kinetic\ blocks}}}
 \left[g_0^{q d_0}
   \prod_{\substack{p\\\mathrm{fine\ faces,\ copies}}}
       e^\beta w(1)
       \exp\{-\|1-L(P_{p,*})\|_{\rm HS}^2/g_0^2\}\right].
\end{aligned}
$$

Use the determinant of $T_J$ on the full real coordinate space once.
The exponential of $\chi_b^T A_{b,*}\chi_b/2$ is also held out.
Keep transformed external rows and their orbit dependence inside,
including every tag-reference contact. There is no omission of
a scalar from Haar, the Gaussian, or the lifted fermion.

On the whole output domain carry $w(P_{p,*})/w(1)$ as a separate
factor with modulus at most one, allowed to vanish. Its replacement
is $(w(P_p)-w(P_{p,*}))/w(1)$. In the good output region instead
extract the positive reference $w(P_{p,*})/w(1)$ in the scalar and use
the replacement divided by that reference. All other short factors
have reference one. They are the chart cutoffs, Haar density ratios,
the residual quadratic exponentials in [the choice of constants](fiber.md)
and the Wilson Taylor remainders described next.

For a single face subtract the value, linear and quadratic terms of
its squared chord at $v_*$. The sum of linear terms vanishes by the
stationary equation. The quadratic terms give the independent Gaussian
and $E_J$. Extend each Taylor remainder $R_p$ by a smooth radial cutoff
of the variables $u$ in that face, equal to one on the full link cutoff
support, vanishing outside a small ball of radius $\delta_0$. With
$Y_p$ the vector of all Gaussian inputs in its enlarged dependency
neighborhood, use

$$
 |R_p/g_0^2|\le C_J\min(g_0 |Y_p|^3,\delta_0 |Y_p|^2).
$$

Indeed before extension the third-order Taylor formula gives
$C|u|^3$. Each participating $u$ is $g_0$ times a local linear map
of $Y_p$. This holds orbit by orbit since the short face formula
does not couple distinct orbits. Take $8p_0 C_J\delta_0<1/8$ where
$p_0$ denotes the number of incidence colors called $p$ in
[fiber](fiber.md). This is the action extension choice there.
Consequently $\|\exp(-R_p/g_0^2)-1\|_{L^{8p_0}}\le C_J g_0$,
including both signs of the remainder. The measure for these norms
is the independent reference Gaussian and orbit Haar law.
Haar ratios and collar deviations cost $C_J g$ by bounded first
derivatives in the fixed chart. For extensions use smooth bounded
functions equal to the originals throughout the cutoff support.
The chart factors differ from one only at $|Y_p|\ge c_J/g$,
so their deviations have cost at most $C_J\exp(-c'_J/g^2)$.
Each extension agrees wherever all chart cutoffs are nonzero.
Each original supported configuration has all chart cutoffs one.

Output differentiation through any fixed order $k$ has finite norms
of the same kind. The vanishing orders of the remainder hold identically
in the background, and the Taylor terms contain the factors $g_0$
also after differentiation. Derivatives of its extension and of
the other smooth factors cost finite Gaussian moments with the reserved
precision. Derivatives of the exponential give only finitely many
products of these before the same exponential. Attach response paths
as in [Local support accounting](fiber.md). Derivatives of cutoff
functions are taken directly, with no division by a vanishing weight.

## Simultaneous integration bound

Expand each chosen short deviation at most once. Nonconstant
terms $F_X$ of the lifted logarithm, retained quadratic and arbitrary
tagged quadratic enter as $\exp F_X-1$ on their connected supports.
The graded terms are even including the tags, so their ordering is
unambiguous. These long deviations have a summably small **supremum**
over all integration variables by the saturation, the small radius
choice and $\|\exp F_X-1\|\le e\|F_X\|$ for $\|F_X\|\le1$.
The same proof allows an extra family of even perturbations if
their deviations have weighted rooted supremum at most $a_*/32$.
It includes the actual microscopic input without such perturbations.

For any chosen family the integral of the absolute product of the
short deviations is bounded by the product of their $L^{8p_0}$ costs.
More precisely the $L^8$ norm of the product has this bound. Apply
Hölder over the $p_0$ colors and independence within each color.
Response attachments do not change this independence. All long
deviations can be taken in supremum. Hence, including all exterior
coefficients, an arbitrary family costs at most the product of
its single prices, with $L^8$ room for extra insertions. This avoids
a division by any conditional probability of an exceptional boundary.

With exponent $s+2a_*$ the sum of these prices through a fixed root
can be made at most $a_*/4$. The residual and nonconstant series
each cost at most $a_*/64$ by [the previous choices](fiber.md).
The remaining short prices have fixed finite incidence and tend to
zero with $g$. Tag prices tend to zero with their radii. The derivatives
at each positive order have finite corresponding sums at a reduced
exponent by the tree and jet estimates. Reduce their radius $\rho$
so their aggregate fits the remaining margin. For any prescribed
finite order this requires no further change of the physical collar.

Join selected supports by intersection, integrating the factors of a
joined set together. Distinct connected components have disjoint
integration variables. The resulting sum over disjoint components
is exactly the full integral, including all orbit variables. In the
whole output domain retain the stationary collar factors of unselected
faces and omit just those replaced. Each omission is recorded on the
responsible support. No compatibility test divides by its value.
On good outputs all these stationary factors were extracted.

For completeness, a connected family through a site admits a spanning
tree rooted there. In the sum over such trees, children of a label
with support $X$ can be attached at any of its $|X|$ sites. Iteration
from zero with unordered children and repetitions allowed bounds the
child sum by $\exp(a_*|X|)$ if the previous rooted bound is $a_*$.
The exponential counts all distinct children exactly with their
orderings divided out. Thus the disjoint-component prices through
each site at $s+a_*$ are at most $a_*/4$. On good outputs one can
also take the logarithm. Expand the disjointness indicators on
labelled copies as $1-\mathbf1_{\rm intersect}$, including identical
copies with factor $1/j!$ at order $j$. Taking the log selects the
connected graphs. Order the possible edges. For a fixed Kruskal tree,
each admissible extra edge must follow all edges on its tree path.
The corresponding alternating sum is bounded by one. The same tree
bound a second time thus bounds the rooted logarithm by $a_*$ at
exponent $s$. Strict margins allow truncation removal and the stated
Taylor operations. The body is the real logarithm, by continuity with
the positive integral and the convergent real expansion.

After restoring the reference terms the logarithm on good output has
rooted norm at most

$$
 C_k\left(1+\sum_{\substack{\mathrm{orbits}\\\mathrm{of\ kinetic\ blocks}}}
             (g_0^{-2}+|\log g_0|)\right).
$$

The reference derivatives are controlled by the stationary trees.
Fixed jet orders of the unscaled mean action and of the retained
quadratic have bounded rooted norms. On general output this is the
disjoint expansion with its full scalar and the recorded omissions,
without a logarithm across zeros. A jet on an unselected stationary
collar is a marked scalar label with the response-tree bound and the
other undifferentiated stationary factors still have modulus at most
one. There are at most $k$ such labels at order $k$.

## Complete rough estimate

Choose $A$ greater than both row sums of $T_J$ and one, and choose
a fixed small $\delta>0$. In the independent coordinates let GOOD
mean $|\phi_i|\le R=\delta/(g A)$ at each free site.
Use a commuting variable $z_i$ per site and the exact factor
$1+z_i\mathbf1_{|\phi_i|>R}$. Gaussian integration gives

$$
 \|\mathbf1_{|\phi_i|>R}\|_{L^4}
       \le 2^{d/8}e^{-R^2/16}.
$$

Indeed $\mathbb E e^{|\phi_i|^2/4}=2^{d/2}$.
For any subset of marked sites independence multiplies these bounds.
Use the reserved Hölder exponents for the other factors. At common
tag radius $e^{R^2/32}$ the event price is summably small, so the
preceding connected bounds persist in the ordinary power series norm
with a strict margin. On good output the difference of the complete
logarithm and the GOOD logarithm costs at most $a_*e^{-R^2/32}$
per root. Set the tags to zero and to minus one and retain terms
with at least one mark. The actual complementary polynomial is the
GOOD polynomial times the exponential of this difference minus one
in parentheses. On all other output the same event prices apply
to the components **before** the log, with the recorded omissions.
These bounds include every coefficient, including terms whose
constant partner vanishes.

On GOOD the free displacements are at most $\delta$. Any specified
violation of this displacement requires a rare site in the corresponding
whitening neighborhood. Extract disjoint neighborhoods greedily.
For $n$ violations at least $n/(1+D)$ can be chosen when the maximum
intersection degree is $D$. The possible witnesses per neighborhood
are bounded by its finite size. The same reasoning for a plaquette
uses the union of the neighboring link dependencies and the triangle
inequality. Thus both the label sums and the entropy of their physical
occurrences are controlled.

For output outside the smaller curvature domain, keep every stationary
factor. A coarse face with $|\log B_P|\ge\theta$ costs
$\exp(-c_b'\theta^2/(2g^2))$ apiece from half the stationary reserve.
Equivalently attach independent event tags of radius
$\exp(c_b'\theta^2/(4g^2))$ and retain the other half. Expanding the
tags costs at most $(1+\exp(-c_b'\theta^2/(4g^2)))^{6N}$.
This bound multiplies the disjoint expansion with explicit reference
scalar, without changing the original body. For real differentiation
use a smooth selector supported above $\theta/2$, one from $\theta$,
and divide the exponent by four. Fixed powers of an orbit's inverse
coupling from differentiating a price are handled with that orbit's
own reserve where its face is large, or retained in the displayed
reference jet bound. No assumption that all orbit couplings are
comparable occurs here.

Outside the wider region the density is zero by the square filling.
On the rest, neither a flat holonomy nor a contractible sector was
required. In particular the stationary lower bound was obtained
on the full supported image of these two blocks, not on arbitrary
compact outgoing data. This is where the sufficiently small fixed
collar matters. The chart condition is a curvature condition. A
fixed nontrivial center sheet or component holonomy is still integrated.
For levels where the same bounds apply and $g_j^2\le K/(j+j_0)$,
a local error $A_0e^{-c_0/g_j^2}$ sums to at most
$A_0 e^{-c_0 j_0/K}/(1-e^{-c_0/K})$. For arbitrary later blocks this
numerical sum by itself supplies no induction.

## The generated fourth degree

At fixed good output and width three use the probability law proportional
to $G_\beta T_{\rm sc}$ on the free Haar variables. Write $A=A_3$.
The raw normalized coefficient at four ordered slots $i,j,k,l$ is

$$
 \mathbb E(A_{ij}A_{kl}-A_{ik}A_{jl}+A_{il}A_{jk}).
$$

Removing the exponential of the mean quadratic replaces the three
products by the corresponding covariances with the same signs. This
is the complete fourth logarithmic coefficient. Repeated slots give
zero. It is essential that $T_{\rm sc}$ is used here. Performing the
remaining Grassmann integral uses the physical Pfaffian and all its
minors instead.

To see the extra two coupling powers take two independent labelled
copies of the insertion $A-A_*$. In each network choose one varying
link mark and keep its actual displacement bound
$C_J g |Y_e|$ in place of its saturation supremum. Smooth saturation
has bounded derivative and vanishes at zero. The cost of choosing the
mark is absorbed by the Taylor margin. Thus the rooted sum of these
insertions in $L^4$ is at most $C_J g$, with the position endpoints
and every color and spin entry included. For two insertions use
Hölder with exponents $4,4,8$ for the two marked insertions and the
short product. This leaves room also for the rare-site $L^4$ bound.
For clarity, insert the two marks by multiplying by
$(1+t_1(A-A_*))(1+t_2(A-A_*))$ with the slots independently tagged
and $t_i^2=0$. Regard each sum as the product of its individual
network factors in these nilpotent tags. Choosing the radii
$\varepsilon/g$ for both tags with small fixed $\varepsilon$ gives
the very same connected bound. The mixed log coefficient is the
bilinear covariance, since constants cancel. It follows for some
$\sigma>0$ that the connected fourth coefficient obeys

$$
 \sup_i\sum_{\substack{j,k,l\\\mathrm{spin,\ color,\ sites}}}
 e^{\sigma\,{\rm MST}(i,j,k,l)}
 \big|[\chi_i\chi_j\chi_k\chi_l]\log\rho_3[1]\big|
 \le C g^2 .
$$

Here the slots are taken in the chosen order with antisymmetric
extension and $\mathrm{MST}$ is the minimum total tree distance on
their cell positions. A traversal of the connected support gives
$\mathrm{MST}\le2|X|$. Taking all entries costs only fixed color
multiplicities at the endpoints. On nonempty other fibers the raw
antisymmetrization is still exact. There the uniform bound is on
the undivided component expansion above, without a denominator
that could tend to zero.
