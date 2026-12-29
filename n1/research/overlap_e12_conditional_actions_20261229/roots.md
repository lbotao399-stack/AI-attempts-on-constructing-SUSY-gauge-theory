# Moving square rows and the roots that retain a rotation

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Ray proof input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/46622d59faa4cd044486d96bc945b4dd98f239e8).

Use [Replacement §§1–3](replacement.md). Work first on the
comparison under the one fine product Haar law at fixed $d$.
Take any pair of compatible tree rows, any pair of compatible
four-run rows or any pair of six-run rows in this comparison.
Include passive or active incidence and the common birth
entry where applicable. Put all bounded deterministic factors
into the two profiles, expanding finitely many spin and color
components first. For complex tests use real and imaginary
parts. The constants below are uniform in the number of widths.

## 1. Root columns

For one component put
$$
       F_{h,X}(v)=c_{h,X} h^{-2} f_{h,X}(v)\mathbf1_{I(h,X)}(v),
       \qquad F_X=\sum_h F_{h,X},\qquad
       e_X^2=\sum_h |c_{h,X}|^2 .                                  \tag{1}
$$
The profiles have modulus at most one and $\sum_X e_X^2\le1$.
Use the prescribed spin signs on each lift. For four- and
six-run rows include the transverse root coordinates as
additional discrete tags on the site coordinate, so unequal
transverse tags have zero pairing. For a birth entry multiply
the site column by $\mathbf1_{(a,ah]}(z)/\sqrt2$ in an
extra real integration coordinate $z$. This gives precisely
$a(\min(h,k)-1)/2$ in
[Tree (5)](../overlap_adjoint_20261205/overlap_tree_compensation_dec29.md).
For these columns use $|c_{h,X}|\sqrt{ah}$ in the definition
of $e_X$, with the noisy square budget. An empty birth is
zero. Columns on different families can use separate
orthogonal spaces.

Same-scale columns at distinct roots are orthogonal and
$\|F_{h,X}\|\le |c_{h,X}|$, using the adjusted coefficient
for a birth. Put $h=3^i,k=3^j$. In counting square norm,
and including the extra coordinate in the birth case,
$$
 |\langle F_{h,X},F_{k,Y}\rangle|
     \le 3^{-2|i-j|}\, |c_{h,X} c_{k,Y}| .                        \tag{2}
$$
For $h\le k$ this is the bound $h^4/(h^2 k^2)$ on the
overlap, with the additional birth factor no larger than
$\sqrt{ah\,ak}$. Thus
$$
   \sum_X\|F_X\|^2\le C_0,\qquad C_0=1+2\sum_{j\ge1}3^{-2j}=5/4.    \tag{3}
$$
Indeed use twice a product at most the sum of the squares
at a fixed root, then sum the width offsets.

A pair of these rows, after separating the fixed matrix
components, has the form
$$
       \sum_{X,Y}\langle F_X,G_Y\rangle R_{XY},                    \tag{4}
$$
where $R_{XX}$ is the identity and the other $R_{XY}$ are
original connector matrices or their entries. Only pairs
having some common site and satisfying the tag condition
matter. In particular the connector for such roots is
independent of the contributing widths. For the extra paths
this is the straight line after the common suffix, with the
same short lift fixed by the two corners. For trees the
smaller root is a descendant of the larger. Its ternary
displacement from that ancestor has the same nonzero
digits for every contributing pair of widths. Adding
leading or trailing zero places leaves the ordered
connector unchanged. For a birth use Tree (4)–(5) on the
**unvaried** pair only. All active tangent estimates have
already been made in Replacement. In particular (4) is
never differentiated by appending a new prefix.

## 2. Rotations and full moments

For the tree expression in (4) one can put all roots in
the same frame within each largest grid cell. Use the
descent to each root from its largest cell corner. If
some largest widths are missing from a row, add their
zero coefficients, using the same largest available
ternary scale for both rows. On each overlap the two
descents cancel through the larger of the two endpoints.
Thus (4) is an inner product of sums of columns rotated
into the common frames, keeping distinct largest cells
orthogonal. The rotation matrices in this representation
can share bonds.

Apply independent site rotations at **all** roots to the
fine product Haar law. With the original links fixed,
an adjoint transport becomes its left endpoint rotation
times the transport times the inverse right endpoint
rotation. The common frame rotation factors out within
each largest cell. In the column sum what remains on the
root vectors is an independent centered rotation at
each distinct root, including the corner itself.
The left common rotation does not affect the norm.
For the $2l$-th moment of a column norm expand its
squared norm $l$ times. A singleton root vanishes.
For every partition into parts of sizes $b_j\ge2$ the
absolute contribution is bounded by
$$
  \prod_j\sum_X\|F_X\|^{b_j}
       \le \left(\sum_X\|F_X\|^2\right)^l .
$$
Here the column includes all widths at the same root
before rotation and the fixed test color component has
norm one. The number of partitions depends only on $l$.
This proves bounds for all fixed moments of the column
norms and by Cauchy–Schwarz for (4). There is no claim
of independent connectors in (4). For the extra paths the
stronger pointwise bound [Probes (1)](probes.md) suffices.
The bounds also hold for restrictions to arbitrary root
sets on either side.

In the off-diagonal sum of (4), two entries are orthogonal
in Haar square integral unless they have the same unordered
pair of roots. Indeed otherwise an endpoint appears only
once and an independent rotation there annihilates the
product. Thus for **any** selection $D$ of ordered pairs
of distinct roots,
$$
 \left\|\sum_{(X,Y)\in D}\langle F_X,G_Y\rangle R_{XY}
                                          \right\|_{L^2}^2
      \le 2\sum_{(X,Y)\in D}|\langle F_X,G_Y\rangle|^2              \tag{5}
$$
per matrix entry. The two orientations are grouped before
the bound, as in [RootAverages.lean](RootAverages.lean).
This estimate precedes any conditioning or observation.

## 3. The uniform cost of small roots

Suppose $\sup_X e_X\le\delta\le1$ for the first row. For
any scalar $x_X$ put $S_i=\sum_X x_X F_{3^i,X}$. Same-scale
orthogonality gives
$\sum_i\|S_i\|^2\le\delta^2\sum_X|x_X|^2$.
In the squared norm of $\sum_i S_i$ the bands
$|i-j|\le J$ therefore cost at most
$(2J+1)\delta^2\sum_X |x_X|^2$. Off these bands apply
(2) with the absolute sums of the coefficients. At width
$3^i$ the latter sum is bounded by
$\|x\|_2(\sum_X|c_{3^i,X}|^2)^{1/2}$. The tail row sum
of the geometric kernel is $3^{-2J}/4$. Again use
twice a product at most the sum of the squares. Hence
$$
 \left\|\sum_X x_X F_X\right\|^2
   \le \left((2J+1)\delta^2+\tfrac14\,3^{-2J}\right)\sum_X|x_X|^2.  \tag{6}
$$
[ShiftForm.lean](ShiftForm.lean) and
[ScaleForm.lean](ScaleForm.lean) prove the finite quadratic
bounds, including (6) with arbitrary symmetric near and
far kernels at their row sums. By testing (6) against
$G_Y$ and summing over $Y$, [GramRows.lean](GramRows.lean)
and (3) give
$$
 \sum_{X,Y}|\langle F_X,G_Y\rangle|^2
       \le C_0\left((2J+1)\delta^2+\tfrac14\,3^{-2J}\right).        \tag{7}
$$
For $0<\delta\le1$ take $J=\lceil\log_3(1/\delta)\rceil$.
In the aligned extra families one may replace the
parenthesis by $C_*\delta^2$. Indeed the same aligned
calculation as in Probes §1 with input coefficients
$x_X c_{h,X}$ on **both** sides costs $C_*$ times
their total square mass. For $\delta=0$ the row vanishes.

**Conclusion.** Keep the entire diagonal of (4). Off the
diagonal retain only pairs with both $e_X>\delta$ and
$e'_Y>\delta$. There are at most $\delta^{-2}$ retained
roots per row. By (5)–(7) the omitted sum costs
$$
    C\delta\sqrt{1+\log(1/\delta)}
        \quad\text{in }L^2,\qquad
    C\delta\quad\text{for the aligned extras}.                    \tag{8}
$$
Use the first-row estimate on all pairs omitted because
of the first root, then the second-row estimate on the
remaining omitted pairs. This allows a different list
of roots on each row, at each cutoff. To see the error
in a whole measured word, telescope the complete products
of pair entries. Use (8) on one difference, §2 and
(3) on the full and truncated entries, and Hölder on
the others. Each retained off-diagonal entry sum is the
full pair of the two restricted rows less its diagonal.
The latter costs at most $C_0$. Thus at any fixed degree
(8) is also an $L^1$ cost on the full coefficient, hence
a variation cost after any of the specified projections.
Use the physical marginal estimate of Replacement §3
in its stated order. For noisy rows apply the criterion
also to the birth columns. Arbitrary simultaneous
changes of widths, signs and profiles are allowed.

## 4. Size and examples

If one side of a pair has $\max e_X\to0$, its off-diagonal
rotation term vanishes. The deterministic remaining term
is the entire root diagonal $\sum_X\langle F_X,G_X\rangle$,
including cross-width terms at a common root. More
generally use (8) with $\delta=K^{-1/2}$ to keep at most
$K$ roots on each side off the diagonal. The bound is
independent of the depth. For smooth bounded profiles
at one shrinking physical width $u$, $e_X\le C u^2$
in the usual physical units. At two shrinking widths
$u\le v$ the equal-corner cells have volume fraction
$(u/v)^4$. This gives the same fourth-power rule as in
[Basic §3](../overlap_adjoint_20261205/overlap_joint_schedule_limits_dec26.md),
now also for four- or six-run pairs above the lower
width threshold and their corresponding active entries.
Indeed within each $v$-cell the scaled integral on the
corner $u$-cell differs from the scaled common product
at that corner by $O(v)$ times the smaller volume on a
bounded Lipschitz ball. Summing and dividing into the
common lifts gives the stated factor times the integral
up to $O_d(v)$. With $v$ bounded below and $u\to0$
the diagonal instead vanishes.

The logarithm under the square root in (8) is necessary
for the diffuse tree estimate in terms of $\max e_X$.
Take one fixed positive coarse cell of fine side $h$,
put a constant unit-weight row at its corner $Y$, and
inside it take all cells at depths $j=1,\ldots,m$
whose roots are **not** on the next coarser grid.
Use constant profiles and common weight
$\delta=3^{-2m}$ on this second row. Take $3^m\mid h$
and let $m$ increase. These roots at different depths
are disjoint. There are $3^{4j}-3^{4(j-1)}$ at depth $j$,
so the total square mass is $1-3^{-4m}$ and no root
equals $Y$. The coefficient on each corresponding
connector is $\delta\,3^{-2j}$. Use the noiseless tree
mixed pair with a nonzero unit spin contraction. A fixed
color entry of an adjoint connector at distinct roots
has mean square $1/3$ by Haar invariance. Cross terms
vanish by the rotations of §2. Thus the exact mean square
is $(1-3^{-4})m\delta^2/3$. This is sharpness for the
unprojected Haar norm. The mean of this single pair on
the empty observed graph is zero.

Finally take one six-run cell and an aligned child with
a different root along axis 2, with unit coefficients,
constant profiles, side ratio three and both sides
above $H_N$. Their entry includes $3^{-2}R_{XY}$.
Reversing and using the same entry again gives nonzero
mean square $3^{-4}/3$ even when both physical widths
vanish. Such a product can be read in two distinct
clover planes, one plane per pair, with the additional
factor $\kappa^2$. The other pairings are zero by the
plane metric. Replacing the two connectors independently
by their means would lose the whole contribution.
