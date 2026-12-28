# Six-plane curvature pair distribution in the original Ward comparison

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2 and E08.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **3854b445723dc42df7d2602ccdbc5ff6c3feaca7**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Use the assumptions and the two limit orders of WardLimits, together with the extra even rows of CPaths. We keep all original links and their common repetitions.

* [CPaths](overlap_local_ward_curvature_paths_dec28.md)
  **151334623f3acf48507d995828297f12dbb144bb**.
* [Edge](overlap_edge_target_dec23.md)
  **73cfa5305660856a9575bb1f6826729fc9cf01fb**.
* [Table](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Count](overlap_local_ward_count_dec28.md)
  **6fe99629fe49e47eff333bb7e856a4a6966047c8**.
* [Endpoint](overlap_measured_endpoints_dec27.md)
  **95053738d7184cde5fc35e2dade4b754733fb6aa**.
* [Networks](overlap_measured_networks_dec27.md)
  **87fce4392b9473174e14d323c690590e144650d0**.
* [Cells](overlap_equation_cells_dec27.md)
  **af4875a1a1c794cbd60fcc41e5de0e926ca04fb3**.
* [Source](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [LocalBasis](overlap_spectrum_moments_dec25.md)
  **3ba214df5fb8784b392252b6ff4ea6bbcd7d7dc8**.
* [Local](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Retained](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Contacts](overlap_joint_schedule_contacts_dec26.md)
  **24bc7c181e95df09246f538a18e4f703027665f6**.
* [Products](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Nested](overlap_measured_nested_dec27.md)
  **907afb36d315d9771b3f07f3d11f3f81864091a0**.
* [Near](overlap_local_ward_incidence_dec28.md)
  **39dcf4cad175eddb0bda9a7dcb317680d38b5183**.
* [Separated](overlap_local_ward_separated_dec28.md)
  **f95ac7e577aa2c0c487724bbaecdda9f9cf1dc55**.
* [WardLimits](overlap_local_ward_limits_dec28.md)
  **09e40adbad22748f243e378db158a8379f133ea9**.
* [WForce](overlap_local_ward_force_dec28.md)
  **5c22572432142aa9d4785edaaae6d5d1390c8807**.
* [Averages](overlap_reconstruction_averages_dec27.md)
  **1f1bea2ee7e6304f2bd9331ce4772bb3f89e8c82**.
* [Schedule](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Sewing](overlap_joint_schedule_sewing_dec26.md)
  **599d8226d8e7f5990d673531c3631825515b9c8b**.
* [Volume](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [WardMeasured](overlap_gap_ward_measured_dec27.md)
  **c764b5046916274e977075e67ae988b315510e36**.
* [Stress](overlap_joint_stress_measured_dec27.md)
  **4ce4f2a83f8b636b03723e37bc880a1b0f563936**.
* [Surface](overlap_equation_surface_dec27.md)
  **dec8a4358d5bcbaa4e84778b59b14ddf8fda793e**.
* [Support](overlap_regulator_support_dec27.md)
  **23f311b25a13055655190bd1f424938a5f5b4290**.

## 1. Pair reduction at fixed cutoff

In CPaths (1) write $v,w$ for sites
in the two cells, $p,p'$ for the positive
planes, $f,f'$ for the profiles. Use the
Euclidean frame on increasing planes and
the supplied invariant adjoint metric.
The two corner indices are left open.
Let $a=a_N$ be the fine spacing, $y=x_N$
the running parameter, $d$ the physical
period and $t$ the retained level. The
six-run connector in Table §1 is zero
if the corners disagree in coordinate
$3,1$ or $4$, and otherwise is the adjoint
straight transport from the second corner
to the first along axis $2$, with identity
for equal corners. In a tensor with two
outgoing indices use the inverse color
metric on its input.

The additional measured coefficient at
finite cutoff is the sum over partitions
of the $Y$ labels into unordered pairs.
Each pair contributes that connector
times
$$
     a^4\sum_{\substack{v\\\mathrm{fine\ sites\ in\ both\ cells}}}
       f(av) f'(av)\,
          \frac{\mathbb E_0(F_p(v)\cdot F_{p'}(v))}{3g^2}.          \tag{1}
$$
Here $\mathbb E_0$ is the **actual**
unmarked vacuum mean. The empty list
gives one and an odd list gives zero.
All connectors use the same links as
every other measured argument. In
particular the pair factor is inside
the common graph evaluation. In a
conjugate entry use the conjugate source
with its actual test. There is no
conjugation in a bilinear product.

We prove this statement as a comparison
of integrated coefficients. First take
the linear insertions of Separated (1)
with all its support conditions, or the
list with no microscopic insertion
and just retained physical operators.
CPaths (2) removes all unpaired
fermionic contributions, mismatched
scalar rays and unpairable $Y$'s at
the indicated power cost. Matching
scalar rays cancel exactly. Expand
all scalar positions at this stage,
with their polynomial total absolute
weights as in Count §1.

In a reciprocal pair each site is
within $10D_*$ in fine maximum distance
of an end of the other path, with
$D_*=\lceil y^6\rceil$. The cells
have side at most $d/32$ physically.
Their neighborhoods intersect,
so place both in a common nonwrapping
lift. Every coordinate of each end
is at most the corresponding terminal
coordinate. This gives
$$
                       |v-w|_\infty\le10D_* .                      \tag{2}
$$
Conversely (2) suffices by using both
terminal ends. In summing every such
pairing once, overcounts require at
least one connected group of three or
more close sites. A connected group
of $b$ has at most $C_d a^{-4}$
choices times a polynomial in $1+y$.
Its weight $a^{2b}$ therefore gives
exponent $2b-4$. Singleton groups
do not occur in this overcount. This
bounds all overcounts even against
the absolute linear estimate of Count
§5. There is no orientation factor
of two. The argument uses a common
lift only for two short cells at a
time.

Remove the nonaxial representatives
as in Networks §4. The remaining
scalar products, measured products
and stencils at fixed sites have at
most $C(1+y)^C$ runs including
individual links. For the following
exceptions, use Networks (1) with
no extra coordinates or output hits.
This allows any arbitrarily small
loss of power of $a$ on the original
linear coefficient at the fixed sites.
Without the insertion use Retained (1)
on the unmarked ket. No product of
separately averaged factors is being
bounded this way.

Fix all positions except one reciprocal
pair. Discard sites within $3P+40D_*$
in fine units of any face of either
cell, where $P=\lceil\beta^{14}\rceil$
and $\beta=\beta_{\rm bare}=4/g^2$ as
in Table §1. This has fine
volume at most $C a(1+y)^C$, where
each site has volume $a^4$. For every
remaining site there are at most
$C(1+y)^C$ possible offsets in (2).
Both final runs now have length $P$,
which exceeds $100D_*$ eventually.

* If the spatial coordinates differ,
  use a central $D_*$-stretch of the
  first final time run. The other final
  time line has different spatial
  coordinates. The earlier time runs
  have first coordinate shifted by
  $-P$ from their sites, outside the
  allowed displacement.
* At equal spatial coordinates and
  unequal times take instead the first
  penultimate run in direction $1$.
  Its time is $v_4-P$. The other
  penultimate time is $w_4-P$.
  The earlier first-axis runs have
  corner times, excluded by the strips.
* At equal sites take a common stretch
  of the final time run, keeping both
  uses of that stretch.

In each case a selected line has a
transverse coordinate equal to a
coordinate of $v$ or that coordinate
minus $P$. Avoid every coincidence
with a parallel line in the remaining
fixed products. This excludes fine
volume at most $C a(1+y)^C$ with
all their true positions fixed.
The terminal clovers can be excluded
on the stretch as windows. Apply
Source §2. Its individual errors
are below every requested power
after all sums. The first two cases
give zero by a single adjoint average.

At $w=v$ use one common Haar variable.
For an adjoint rotation $R$ with
probability Haar law the two-index
average of $R u$ and $R u'$ is the
inverse color metric times
$(u\cdot u')/3$ by Cells (6).
All later common rotations preserve
the dot product. Thus the surviving
pair is the original relative
transport on the two prefixes times
$$
                          F_p(v)\cdot F_{p'}(v)/(3g^2).             \tag{3}
$$
The shared stretch was averaged only
once. No pointwise independence of a
clover and its transport was used.

Cancel the common suffix in the original
relative transport. After the two short
terminal runs the remaining displacement
ends at $(v_1-P,v_2,v_3,v_4-P)$ in the
order $2,3,1,4$. With equal corners
the contraction is exact. With different
corners consider the **last** differing
axis in that order. On that axis the
uncancelled segment connects the two
corner values. If the axis is $2$
this is the stipulated connector.
Otherwise the segment has at least
the smaller cell side in bonds in
the chosen lift. Its second coordinate
is $v_2$. Earlier axes do not traverse
it, and the short terminal runs have
already cancelled. As before, outside
a strip of fine volume $C a(1+y)^C$
no fixed parallel product is on this
line. Source §2 gives zero there.

This calculation can be iterated with
the other pairs. When testing a pair,
hold every other pair fixed, including
the actual connector and stencil of
any pair already treated. The bound
on all excluded weighted terms
is still $C a(1+y)^C$ before the
arbitrarily small loss. This follows
by (2), with a factor $a^4$ on one
free site per pair, including when
the chosen test sets depend on the
other pairs. Restore the full site
ranges for the terms with (3) by
the same estimate on their marginal.
Restore the original nonaxial
products by the reverse replacement
of Networks §4, now with the scalar
stencils in place of the two paths.
Each surviving straight connector is
a product of the fixed measured grids,
possibly after adjoining the finitely
many required widths and projecting
back. Earlier common variable products
have not been read as fresh Haar
samples.

## 2. Linear, gauge and retained comparisons

For a given pairing the new remaining
factors before (1) are fixed-stencil
gauge singlet averages with weights
$a^4 f(av)f'(av)$ and the polynomial
envelope of (3). Put them among the
short averages of Averages §§1–2.
That estimate explicitly permits such
microscopic Borel singlets. It applies
together with the scalar comparison of
Separated §2, since every position and
bound used for the grid and local
entries there permits these additional
fixed stencils. More explicitly first
keep their sites during the scalar
comparison, using the polynomial
absolute costs for the exceptional
placements, and only then restore
their sums for Averages (1). This
replaces all (3) by their individual
unmarked means in (1), with no loss
of the measured graph.

Write $\mathfrak m_N$ now for the
comparison of Separated §1 with this
pair polynomial inserted **under**
its Haar integral. With $\nu$ on
the enlarged list, $\nu_\varnothing$
on the empty measured list, and
$U$ any of the linear rows there,
the result is
$$
 \left\|\nu(U,I)-
         \mathfrak m_N\otimes\nu_\varnothing(U,I)\right\|_{\rm TV}
                 \le C_{t,d,I}\exp(-c y^{1/40}).                   \tag{4}
$$
Here and below $I$ denotes the retained
physical list. The bounds on (1)
used in (4) are uniform on the unit
tests by Table §4. In particular
the component with no unpaired
labels has the surface comparison
of Separated §3 with the same
finite means. Apply its empty-list
bound to the surface, then CPaths
§4. At $S_N=\exp((\log\log y)^2)$
and $0<\epsilon<1/2$ this gives
$$
 \|\nu(Z_N\sigma\mathcal E_2,I)\|_{\rm TV}
       \le C_{t,d,I,\epsilon}
          \left(a^{1/40}+\mathbf1_{\{\sigma\ne1\}}
                                e^{-S_N^{2-\epsilon}}\right).       \tag{5}
$$
Here $Z_N=k_1/(a_N\Lambda_N)$,
$\mathcal E_2$ is the gauge equation,
$\sigma=1,\chi_N,1-\chi_N$ with
the failed-root indicator $\chi_N$
of Support. Use a smaller loss in the
surface estimate before absorbing the
constants. The nonempty unpaired-list
bounds of Separated remain valid by
CPaths (2) and its §4.

With no microscopic insertion and
retained operators at $t$ the analogous
claim is Sewing (2) on the physical
marginal, with the same added pair
polynomial. Indeed after CPaths (2)
and §1 the remaining output is the
unmarked ket with the scalar forms
of Near (1) and all the factors (3)
in their site sums. For the latter
use Local (3). In telescoping each
factor one estimates its difference
from its unmarked mean in
$L^2(|\rho_t|)$, where $\rho_t$ is
the normalized measure of the
unmarked ket. This costs at most
$C_{t,d}a^{5/4}$. Use Retained (1)
on the mass of $|\rho_t|$, and
the polynomial envelopes of every
other factor, including the actual
scalar forms. Retained physical
operators at this stage cost their
fixed-$t$ bounds of Products (12).
The remaining term has precisely
the scalar forms and unmarked ket
on the **old** list. To reinsert
the missing unpaired terms use
Contacts (2) on that list, or CPaths
(2) with no added clovers, now
against bounded coefficients of
the enlarged fixed graph. In the
centered convention this restores
all the measured incidences. Any
chosen ancillary raw output two-form
of Contacts (1) has the pointwise
cost of Contacts (3) and is treated
before the fixed operators. Apply
Sewing (2), with the perturbation
in (1) bounded on the original
grid, to conclude. In particular
a norm estimate for the old contact
error has never been multiplied by
the unrestricted site sum of (1)
of CPaths.

## 3. Distribution and limit

At the common calibrated coupling
Table §4 and LocalBasis (2) give,
with the plane metric $\delta_{pp'}$,
$$
 \left|\frac{\mathbb E_0(F_p(v)\cdot F_{p'}(v))}{3g^2}
              -\delta_{pp'}\kappa\right|\le C y^{-1/60}.            \tag{6}
$$
For $p=\rho\sigma$ the positive number is
$$
 \kappa=\int_{[-\pi,\pi]^4}
       \cos^2(k_\rho/2)\cos^2(k_\sigma/2)
      \frac{4\sin^2(k_\rho/2)+4\sin^2(k_\sigma/2)}
       {\displaystyle\sum_{\substack{\mu\\\mathrm{axes}}}
                                           4\sin^2(k_\mu/2)}
                         \frac{d^4k}{(2\pi)^4},
$$
with value zero assigned to the
quotient at the origin. Permuting
axes gives the same number for
every plane. The integrand is
bounded and positive on an open
set. For the term on the limiting
graph use the same connector with
the same common arguments and
$$
                \delta_{pp'}\kappa
                 \int_{\text{common cell region}}
                                f(x)f'(x)\,d^4x .                  \tag{7}
$$
For bounded Lipschitz tests the
quadrature difference for the
constant in (6) is at most
$2a\kappa$ times the common
volume and the Lipschitz constant of
the product. Indeed the cells are
tiled by full fine cubes and their
Euclidean diameter is $2a$. On a
joint smooth test use the simultaneous
diagonals of all paired positions.
For fixed compact support the
total variation of the additional
pair polynomial with $2n$ labels
is bounded on the unit ball by
$$
              \frac{(2n)!}{2^n n!}
                     (C\,\mathrm{vol}(K))^n,                      \tag{8}
$$
where $K$ is the fixed enlarged
support cube of Volume containing
the used cells, and $C$ includes
the bound in (6). The connector
has norm at most one. For a sum
over cells the regions in (7)
partition the relevant intersections
up to null boundaries. Use bounded
tests in the appropriate corner
coordinates before those sums.
Thus the formula is also local in
the volume limit. Terms crossing
a strictly positive separation of
the measured systems vanish for a
pair of such arguments.

Use (1), without replacing it by
(7), on **both** sides of a linear
comparison, including the moving
force WForce (5). Equations (4)–(5)
and the retained comparison prove
WardLimits (5)–(12) on the enlarged
list. In particular (6) is used
only on bounded comparisons or the
already bounded physical limits.
It is never used times the norm
of a moving force vector. In the
common-level choice of WardLimits
§5 include the finitely many extra
positive widths and integer bounds
on their reciprocal widths. Take
the same unit tensor bounds, and
use its joint-test order with
each new continuous label counted
as one position and with separate
order at least one. This gives the
same variation estimates and local
volume passage, by (8) and Volume
§§1–2. All older width tails have
just the additional fixed factor
(8).

There is no new choice of contact
at a single distinguished physical
root in this comparison. Take the
same Near (3) on the fermionic
columns only. At finite cutoff its
operator and inverse multiply the
original (1) of CPaths before
summing. In the ordered Ward identity
a link variation acts on both
$R_v$ and $F_p(v)$ in that expression,
also on the original shifted links
in the inverses, by the product
rule. Keep the derivative of every
other measured factor, including
the equation subtraction. Equivalently
use the two equation rows in
WardLimits with the entire measured
coefficient. For a nonsmooth
terminal test use the resulting
combined distribution on the graph.
Individual derivatives of Borel
functions are not asserted. The
central difference in WardLimits (3)
acts at the independent root. Hence
its cancellation on each active
set and its finite inverse are
unmodified. This does not give
the limit of each inverse term.
In particular (7) is the distribution
of two independent measured curvature
rows, not the unsubtracted diagonal
of a breaking with an equation
and curvature.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
