# Variation for summed rows and descending paths

## Local rows in the presence of individual sites

Use the [complete-line identities](variation.md) at the
moving stop $t$, $n=D_0/a$, $y=x_N$ and $\epsilon=10^{-9}$.
The physical side is $D_0=3^i$. In comparisons of several
fixed factors use any one of their $x_N$ for $y$ in powers
and logarithms, since their ratios stay between positive
constants. Keep each actual argument in its own step.
We adapt the [mixed estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/hybrid.md)
to the varying ratios and the centered path.

Take $l$ ordinary rows with site coefficients $a^{5/2}h_z$
where $h_z$ includes bounded spin data and a local
equivariant column of [the Borel insertion](moments.md).
Allow $j$ individual unscaled microscopic coordinates at
specified positions, $m=l+j$. For the vector on the
entire retained output and a polynomial $Q=C(1+y)^C$,

$$
 \mathcal Z_{\rm ref}^{-1}\int\|T_{I,t}\|\,d\mu
       \le K'_t[Q(1+m)^2]^m a^{2l/5}.
$$

First split chiralities, including the paired conjugate
rows. For each complete assignment use the positive
color sum on each individual pair. Use a commuting
square-zero source of radius $1/[Q_0(1+m)]$ per such
pair and two odd sources of radii $a^{-2/5}/(1+m)$
per completed local row. Here $Q_0$ is a larger polynomial
chosen last. With individual sites absent let $D_r$ be
the per-anchor cost after $r$ steps of all increments
and $B_r$ that of degree at least two, counting newly
emitted numbers. With $U_r=M_{N-r,N}$,

$$
 D_r\le Q a^{21/10} U_r^{6/5},\qquad
 B_r\le Q^3 a^{21/5} U_r^{12/5}.
$$

At entry use the Borel insertion with the stated radii.
In later transfers the [one-child estimate](columns.md)
with $R^4$ children costs at most $C_j R\le R^{6/5}/2$
for either parity, here $R$ is the step ratio, $j$
its incoming order. Odd singlets have minimum weight
$7/2$ since a single adjoint has no invariant vector
and one gauge differential starts at curvature. Even
singlets after extraction have minimum weight three.
A singleton odd entry emits no number. The remaining
sum costs at most $p D_{r-1}^2$ for a polynomial $p$
by [the two rooted sums](profiles.md). Since
$p Q a^{21/10}U_r^{6/5}\le C p Q a^{9/10}$, this fits
the remaining half after enlarging $Q$ for $B_r$.
Summing the new numbers costs at most
$C Q^3 D_0^4 a^{1/5}\sum_{\substack{r\ge1\\\mathrm{steps}}}3^{-8r/5}$
by the parent count. The final remaining increments
cost at most $V_t Q a^{21/10}U_{N-t}^{6/5}$.

Now sum the terms containing any individual site label
over all anchors, denoting this cost by $B'_r$.
The first differentiated bound in the Borel insertion
gives $B'_1\le Q'/Q_0$ with polynomial $Q'$. For the
remaining steps fix one such term in the tree. There is
no child multiplicity on a sum already taken. The
differentiated geometric majorant gives

$$
 B'_r\le [C_j R^{-3}+p'(D_{r-1}+B'_{r-1})] B'_{r-1}
        \le B'_{r-1}/2
$$

by first taking the ratios large, then $Q_0$ sufficiently
large against $p',Q'$. Previous numbers are accumulated
separately. Evaluate the exponent and packing at $t$
with the [unmarked estimate](vacuum.md) and the test
$\xi$ of norm $2^{dV_t}$. Each site and each local row
is completed in only one of the two factors under the
square root. Undoing the radii costs $[Q_0(1+m)]^{1/2}$
per site and $(1+m)a^{2/5}$ per local row. Summing the
choices proves the displayed bound. No rank restriction
was used.

## Paths and their single traversals

Take ordinary rows $\sqrt a\,v^T$ in a simple summand with

$$
 v(z)=\sum_{\substack{h,X\\\mathrm{widths,\ cells}}}
 w_{h,X} h^{-2}1_{z\in B_{h,X}}
 R_{h,X}(z)^T f_{h,X}(z),\qquad
 \sum_{\substack{h,X\\\mathrm{widths,\ cells}}}|w_{h,X}|^2\le1 .
$$

Here $|f|\le1$, the aligned cells are disjoint at each
ternary width $h\le n/32$, and $R_{h,X}$ is signed
adjoint transport to the root, including all changes
of local sheet. Use the centered rule of
[the measured descents](means.md) at every width.
Also allow its direct orders and the extra monotone
routes below at fixed positive physical widths. Use a
bounded number of such families. On a compact lift
allow rays from fixed anchors with site coefficient
$a^{5/2}$ times bounded transported data. Divide the
parameter from zero to one into $\lceil a^{-1/4}\rceil$
equal parts, round all points by one tie rule, then
take the signed axial runs in increasing axis order.
Use a common prescription on a repeated pair. These
paths are coordinate monotone. Subdivide compact
supports into a fixed number of boxes with side in
sites between $c/a$ and $C/a$, with zero padding as
needed. Work in lifts of span below half the period,
or split into boundedly many such pieces with their
fixed continuation signs. For any nonempty list of
$m$ local, path or ray rows and any fixed $C'$,

$$
 e^{C'A_t}\mathcal Z_{\rm ref}^{-1}
 \int \|T_{I,t}\|\,d\mu\le [C a^\epsilon(1+m)^{9/10}]^m .
$$

Prove first the bound $(C a^{1/30000})^m$ for the
**signed** integral against $\xi$ without the outside
exponential, at $m\le a^{-1/10^6}$. For fewer than
$m/8$ path or ray rows expand just those terms in
absolute value, costing $C\sqrt a\,n^2\sqrt{1+\log n}$
per row by the counting two-norm. Apply the preceding
local estimate. The power of $a$ before polynomial
losses is at least $13m/80$.

Otherwise expand the path widths and roots. Under
independent connected rotations at the fine sites and
at their transmitted roots the output test is invariant.
It is the product of exterior exponentials of the two
signed invariant pairing forms. The local stencils
lose their rotations against their letters. An isolated
path root thus gives zero by integration of the adjoint,
including a ray anchor. With widths fixed, partition
the remaining root choices by equality, costing $m^m$.
For a block of size $r\ge2$ the sum of the absolute
weight products is at most one by Hölder with exponent
$r$ and the two-norm budgets. Fixed anchors can use point
masses. Width choices cost $C(1+D_0+y)^C$ per row.

Sample an endpoint independently uniformly in its box
per remaining row, including local rows. The prefactor
per term is bounded by $Q\sqrt a\,h^2$ including at
fixed physical widths. For $h\ge a^{-1/8}$ put
$D_*=\lceil a^{-1/20}\rceil$. A monotone path longer
than $10D_*$ has a private part between $D_*$ and
$2D_*$ steps back if its endpoint is farther than
$20D_*$ from all other paths and local sites. It stays
at maximum distance at least $D_*/4$ from its endpoint.
For a centered path look among the ternary places

$$
                 a^{-1/40}\le u\le D_*/100 .
$$

If the first digit at such a place is two, use the
middle half of the first outward run from the center,
with first coordinate from $u$ to $2u$ relative to that
parent. Its three transverse coordinates are $u$ modulo
$3u$. All earlier larger-place axial lines have those
coordinates divisible by $3u$, the incoming run is
distinct and later places have first coordinate at least
$2u$ relative to the parent. The interval is traversed
once, lies within $3u$ of the endpoint and stays at
distance at least $u/4$ from it. Except for a fraction

$$
 (2/3)^{\#\{\mathrm{tested\ places}\}}\le
 C a^{\log_3(3/2)/40}
$$

such a place exists by uniform digit counting. In each
private case the [long-product estimate](smoothing.md)
with the first separation range gives $a^{8m}$ before
the site and counting losses. All other observations
avoid the chosen portion, and the single adjoint has
Haar mean zero. This works also if earlier parts of
the same path retrace other bonds. The loss per slot
besides powers of $1+m,1+D_0+y$ is at most
$C\sqrt a\,n^2$.

## Counting the exceptional choices

For a fixed other path the endpoint test within $20D_*$
in a source box of side $h$ costs
$C(1+\log n)(D_*/h)^3$. Indeed each straight run
intersects the enlarged box in length at most $C h$,
and a monotone path has that total length there by
the four coordinate variations. Cover it by balls of
radius $C D_*$. A short monotone path from a fixed root
or a local target costs the fourth power. For each large
path choose one failed test, pointing to its target if
there is one. Remove one test on every directed cycle.
At least half remain, since cycles have length at least
two. Integrate vertices with no incoming edges first.
Every retained conditional probability is at most
$C(1+\log n)a^{\log_3(3/2)/40}$, also for the no-digit
test. There are at most $[C(1+m)]^m$ choices.

Use the [site bound](variation.md) on all coordinates
before imposing those exceptions, with $p=3/2-\epsilon$.
Repeated centered coordinates can first be set to zero.
Write $d_i$ for the capped nearest distances there.
For $v_0=6/5$,

$$
 \left(\mathbb E\prod_i d_i^{-p v_0}\right)^{1/v_0}
 \le [C(1+m)(1+n_0 D_0 H_t)^p]^m\prod_i h_i^{-p}.
$$

For each vertex use the cap term or a sum of kernels
$(1+\operatorname{dist}(z_i,z_j))^{-p v_0}$ over the
other vertices. Leaf integration on a uniform box gives
$C h_i^{-p v_0}$ by counting shells. The cyclic remainder
is the trace of a product of kernels on the respective
probability spaces. Its absolute value is bounded by
the product of the Hilbert–Schmidt norms with the same
cost per vertex since $2p v_0<4$. The cap has the
displayed bound since $h_i\le n$.

Hölder now keeps a sixth root of the exceptional
probability. At least $m/16$ large paths give a gain
in the exponent per slot of at least
$\log_3(3/2)/(40\cdot16\cdot12)$. Otherwise at least
$m/16$ paths are smaller, with
$\sqrt a\,h^{2-p}\le a^{2/5}$, gaining $1/40$.
All other factors $\sqrt a\,h^{2-p}$ are at most
$C(1+D_0)^2 a^{-\epsilon}$. The site weights, nearest
choices, failed tests, and root partitions cost at most
$(1+m)^{5m}$ times $[C(1+D_0+y)^C H_t^2]^m$.
Since $\log_3(3/2)>1/2$,

$$
 1/15360-5/10^6-\epsilon>1/30000.
$$

This proves the signed estimate after paying $e^{C A_t}$.
For $m\le a^{-1/10^6}/2$ use it on the complete
assignments with their partners, using $K'_t$ for
the empty assignment. The rows are closed under
chirality projection and paired conjugation. The
complete-line inequality after taking both square
roots and summing the choices proves the required
variation estimate in this range.

## Large degrees

The absolute site envelope $F_i$ of each column before
$\sqrt a$ has counting two-norm at most $C(1+D_0+y)^C$
by disjoint cells at fixed width and Schwarz over the
widths. Take $H=n/\sqrt m$. For $H\ge1$ bound each
$d_i^{-p}$ by $\max(H^{-p},M_{t,N}^{-p})$ and the
sum of pair kernels within $H$. Integrate in counting
measure. The terminal cost is bounded by
$C(1+n_0D_0H_t)^p n^2 H^{-p}\|F_i\|_2$.
A leaf or a cycle edge with the source envelope on
it costs $C H^{2-p}\|F_i\|_2$ by Schwarz or the
Hilbert–Schmidt bound. Summing its $m$ choices
costs $C n^{2-p}m^{p/2}\|F_i\|_2$. For $H<1$ just
use $n^2\|F_i\|_2\le n^{2-p}m^{p/2}\|F_i\|_2$.
Include the site price $(1+m)^{13/100}$ and
$\sqrt a\,n^{2-p}=D_0^{2-p}a^{-\epsilon}$.
After delay this gives
$[C(1+m)^{88/100}a^{-2\epsilon}]^m$ with the outside
exponential. The remaining degrees satisfy
$(1+m)^{2/100}\ge 2^{-2/100}a^{-2/10^8}$.
This proves the claimed bound without cutting off
any exterior degree.
