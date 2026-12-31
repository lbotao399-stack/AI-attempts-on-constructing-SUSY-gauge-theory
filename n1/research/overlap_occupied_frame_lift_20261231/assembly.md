# A signed expansion with one set of tests

Use the [table and equations (1)–(5)](reference.md) at each step.
This note verifies the kernel and integration hypotheses of
[Components §§1–5](../overlap_adjoint_20261205/overlap_occupied_components_dec24.md) and [Spin Gaussian §§1–5](../overlap_adjoint_20261205/overlap_spin_gaussian_dec25.md)
for the new reference. The pure gauge inputs are the real sector estimates
listed in Spin Gaussian §2, including the annulus error and the two
partitions. Their use below is on their original variables.

## 1. Location, also for a large raw frame

Set $g=y^{-1/2}$, $S_y=\exp((\log\log y)^2)$, $t=g S_y$,
$b=\lceil(\log x)^2\rceil$, $y=x+\ell$ with $\ell$ as in Components.
Write $m$ for the number of typed seeds in a compulsory product.
Fix the finite cover reserves and differentiation orders and take $L$,
the caps, the repair windows and $h$ in their original order. Delay $x$
so that $b$ contains every fixed stencil with room for the guard margins.
At higher orders this includes the larger matter hull of
[Order Kernels §4](../overlap_adjoint_20261205/overlap_order_kernels_dec26.md).

Take the complete fine, coarse and discrepancy test lists of
[Repair §3](../overlap_adjoint_20261205/overlap_occupied_repair_dec24.md) about a fine link. Include both repair windows,
the actual tree and all predictor samples. On an intact sector outside the
fixed enlargements of the bad lists, the fine and coarse repairs are
inactive. The tree estimate there is
$\|1-v_eu_e^{-1}\|\le C_L(t_{\rm fine}+t_{\rm noise})$ in terms of
the local defaults. Their upper bounds are fixed multiples of $t$, and
the relevant coarse defects are bounded by a fixed multiple of
$t'=\tau(x)$. After delay this is strictly inside $d_0$ even with the
plateau enlargement. Thus $X_e=V_e=(V_*)_e$ there. This implication uses
the actual joint site, bond and noise choices. In particular **every
possible discrepancy** between $X$ and $V_*$ is covered by the same
three types of tests. A fine flag requires its original incidence to a
nondefault plaquette. The failure of a hard choice is never assigned a
smallness estimate in an unrelated measure.

Use a fixed potential set of edges about each deciding test. Include the
whole test even when its outcome changes no link. Group within the
$500b$ components of the original compulsory products. The fixed
stencils fit in the available margins, so two components cannot change
different sides of the same plaquette. A union with $m$ seeds has at
most $C_Lm$ potential changes, counted with the fixed multiplicities.
All short roots failing the remote test have at most $C_L(1+b)^4m$
positions. Indeed the test radius is $O_L(b)$, and a deciding seed
must occur in it. Assign a root once, using the common priorities for
ties. This last estimate includes the enlarged predicate and path lists.
The size of a raw tree rotation in a failed window does not enter either
count.

## 2. A rule after deleting optional tests

One cannot use the hybrid argument of reference §4 at an arbitrary
selection of summands. The following is an extension of the individual
coefficients. It agrees on an intact sector before the partitions
are expanded.

1. At fixed external links and tags compute the original $U_*$. In every
   occurrence of $X$, including every path in a Gram expansion, use (1)
   on the supplied raw real link arguments. Record the tree transports,
   replica, cutoff, signs and all selection reads. The cutoff is smooth
   at fixed $U_*$ on *all* fine links. Equations (2)–(3) of reference
   hold whether or not another test in the selection is present.
2. Start a hybrid at $X$. Switch only edges assigned to selected
   components, to their actual $V_*$ values in the assigned windows.
   Leave every other edge at $X$. At a queried edge retain the membership
   test including a negative answer, and any order and tie comparisons.
   Use one priority law. When forming a difference evaluate the very
   same local kernel expansion on the two successive hybrids. Equal
   reads cancel before taking absolute values. The incoming $P_1$
   arguments may read raw links outside the assigned sets as in
   [Integrand §2](../overlap_adjoint_20261205/overlap_occupied_integrand_dec24.md). This convention need only agree with
   the final hybrid on the intact sector, which §1 proves.
3. Use the single-lattice extensions of Integrand §2 on these last
   arguments. At width greater than one, group the error in the square
   of the transported involution by equal lifted endpoints including
   their spin character. Truncate its transport difference at the
   indicated constant times $\eta_{\rm cap}(1+d)^2$, where the cap
   accommodates **both** endpoint plaquette bounds. Here $d$ is the
   total path length. Sorting proves equality on the intact caps.
   Exponential free kernels give the two extended error sums below
   $1/2$ at a smaller rate, so their binomial series and the prescribed
   derivatives converge. The bare extension instead uses the grouped
   Wilson powers of [Rotation §2](../overlap_adjoint_20261205/overlap_occupied_rotation_dec24.md). Both sides of a
   difference use the same extension. On an omitted-test branch the
   intermediate matrices need not be projections.
4. Keep the broad-domain protectors, smooth interior split and its
   signed complement, including their negative tests. Off a smooth
   chart hold the original hard readings, with a protector on the
   full read list. There is no complex deformation of a threshold,
   independent repair or Gaussian sample.

Each change generator thus has an incident edge of its own component
even after deletions. It can also query a different component, in which
case the supports meet. There is one chosen side per inspected edge
given the tags and priorities, so the bound has no enumeration of all
subsets of a long path. The use of a common field in the compression
kernels in item 1 is crucial. Replacing a summand there by a hybrid of
the two endpoint fields would require a new inverse theorem.

## 3. Absolute bound after the signed algebra

For an incoming monomial with $d$ letters discard exterior zeros before
forming the incoming list. On the entire ordered comparison product,
reduce coincident canonical coordinates and keep the incidence even if
a scalar results. Antisymmetrization retains a second list of distinct
signed slots. The two lists have different argument projections as in
reference §4. The only antisymmetrized contractions are those internal
to the second list. Pairing distinct lists uses their actual order.
All of this is done **before** separating components.

For the absolute bound let $b_L\ge1$ dominate the two sums for each
contraction including both target lists, and $s_L\le CL^{-3/2}$ the
open sums. These follow from reference §3 and the single-lattice
bounds on the incoming arguments. Send from the earlier slot to the
full signed target, or accept exactly once. Relative to $h$ per
incoming letter the open, send and accept costs are $s_L$,
$b_L/(u h^2)$ and $u$, respectively. The artificial powers cancel.
Use $u=\sqrt{b_L}/h$ and let $r_L=s_L+2\sqrt{b_L}/h$.
The exponential series for the changes has the ordered simplex
divisor at each order. By [Rotation §3](../overlap_adjoint_20261205/overlap_occupied_rotation_dec24.md) a difference
of generators costs at most a constant times the number of changed
sites. Each generated letter costs at most $2(1+h r_L)$ after the
coincident-coordinate reduction. Thus for unit incoming coefficient
the sum, at a reduced positive length rate, is bounded by

$$
      (h r_L)^d\,\exp\{C_L h^2\sum_j |S_j|\}.                         \tag{1}
$$

Here $S_j$ includes the change endpoints. The simplex estimate is applied
to the conjugated differences in the order in which the fields are
changed. There is no sum over possible priority orders. The charge
projection is contractive for this coefficient sum. This proves the
hypotheses and reproduces (3) of [Regions §2](../overlap_adjoint_20261205/overlap_occupied_regions_dec24.md) on the
extension, including arbitrary multiplicities of input monomials.

For a base of cover $n$, a total attached walk length $D$ and $d$
incoming slots the parent cover costs at most
$C(1+n/L)+Cd+CD/b$ as in Components (2). To see why the new arguments
do not introduce a fixed-$L$ loss on every step of a walk, subdivide
a doubled connecting tree into lengths at most $b/4$. The fixed
stencils about all points of one segment fit in a bounded number
of balls after delay. An empty walk at a slot costs a bounded number
as well. Thus the constants on $n/L,d$ are fixed before choosing $L$.
For exponent $A$ use $AC/L<1/2$, charge $e^{CA}$ per slot, and take
$b$ large enough to pay $CA/b$ from the path rate. Choose $h$ so that
the decorated relative open and pair sums cost $C_A L^{-3/2}$ per
letter and $b_L/h^2\le L^{-5}$ for a contracted pair, with the
required moments included. For a path hit far from its base, sum
the spare exponential over possible base sites. A fixed number of
differentiated kernels may lose their small end factors. The cost is
a polynomial in the counts and in $1+b$ at fixed $L,h$, paid by the
reserves and the positive argument variations of Components §4.
No differentiability of an incoming exceptional coefficient is used.

## 4. The seed exponent and the two sums

Work first at a finite expansion order in the variables of Spin Gaussian
§§2–3. All compulsory factors, the oriented row choices, the annulus
and the Gaussian window and ratio likelihoods are those of that proof.
In particular the marginal inverse on $I$ uses $C[I,I]^{-1}$. Neither
the insertion (4) of reference nor the choice of $X$ changes this
precision or its source. For $a_0=\operatorname{Re}\beta\ge y/2$
the compulsory bound, now including (1) and the short failures, has
logarithm bounded by

$$
 m\left[-c_L a_0t^2+C_L b^6\{|\beta|t^3+t e^{-c_L b}\}
      +C_{L,h,A}\{(1+b)^k+(1+b)^4(1+\log y)\}\right] .               \tag{2}
$$

The fixed $k$ absorbs the site, cover, placement and fixed derivative
costs. Each failed bounded short root was summed with its own exponential
divisor. A comparison incident to more than one seed is paid for once.
The exponent $-c_L a_0t^2m$ is the estimate on the *same compulsory
product*, valid on its prerequisites and zero contribution on failure.
It never bounds an individual coefficient divided by a seed probability.

Since $|\beta|\le3y$, the first positive term divided by $S_y^2$ is
$O_L(b^6 g S_y)$ and tends to zero. Every remaining positive term
divided by $S_y^2$ tends to zero, as follows by putting $v=\log\log y$
and comparing $e^{Cv}$ with $e^{2v^2}$. Thus (2) leaves
$-c'_L S_y^2m$, including an arbitrarily prescribed finite number
of reduced positive rate reserves. The Gaussian tail and ratio proof
of Spin Gaussian §3 uses only the unchanged covariance and the complete
query list. In particular its exponential moment estimate for the
ordered ratios applies jointly to this product.

On a remote protected short list all computed links on the radial
chart satisfy $X=V=V_*$ and the coarse repair is inactive. Use
Components §3's identity extension of that **local** chart, including
the strict margin on all the new reads. Subtract the signed flat
entries first on the cover, with one color transport per displacement.
A degree $j=1,2,3$ unscaled Taylor part costs $p g^j$ including six
derivatives. Each removed argument factor is replaced by its
normalized variation. The long terms use bounded smooth clipping at
fixed choices and cost $p e^{-c_L b}$. The wave difference costs
$p|z|$. Here $p=C_{L,h}(1+b+S_y)^C$ can increase a fixed number
of times. Hard short failures were already included in (2).
These three cases exhaust the occupied vertices and the smooth
interior and complement split of an incoming occurrence.

Disjointness is decided on the full enlarged supports, including
priority dependencies, frozen-link incidence, covered signs and
assignment decisions. Separated instruction restrictions are jointly
independent by [Repair §1](../overlap_adjoint_20261205/overlap_occupied_repair_dec24.md). Conditional on the common
external data, the frozen-link integrals on disjoint supports use
disjoint arguments, and their Gaussian cross blocks vanish. An added
selection altering an answer necessarily intersects a recorded
query. These are the two implications needed to assemble (11.9).
Apply the common output vector only after the coefficient products.
All vacuum components are even. The marked version keeps the original
external order.

After the spare cover unit the elementary hit $R$ is at most $pg$.
In the connected sum, $j$ children on a parent of cover $n$ use
$n^j e^{-n}\le j!$. Plane trees then bound the hit by
$R/(1-4(2b+1)^4R)$. Its ratio tends to zero. Apply this first to
the selections and again to the logarithm, using the alternating
overlap-graph bound of Spin Gaussian §4 in the second application.
Restore a missing cluster once with negative sign if it meets the
union of selected supports. Every resulting exceptional component
contains an original flag. Increase its seed weight before summing
and undo at least one such factor afterwards. Likewise on enlarging
a mask keep the signed indicator difference on the old domain.
This leaves $C_L e^{-c''_L S_y^2}$ at an exceptional hit. These
absolute bounds justify passage from finite truncations to the
signed sums and holomorphy on the fixed-test parameter lines.

## 5. What survives the leading-order extraction

The resulting regular logarithm has the $pg$ hit bound of Spin
Gaussian §1. At zero wave an incoming $E$ outside its isolated
principal occurrence costs $pg\|E\|$ by the same grading in §4.
With $E=0$ the two short cumulants there are the complete expression
(7), with the shared tags and coincident labels. Every change of
reference needs a seed, every long decoration has its cut gain,
and the remaining tail costs $pg^3$. Thus the two cumulants and the
sharp principal operator can be evaluated with the unaltered links
on their guards. Their exact signs matter for reentry. The
[feedback calculation](feedback.md) uses these facts on the
newly assembled coefficients, without assuming that two different
lists of short labels agree.
