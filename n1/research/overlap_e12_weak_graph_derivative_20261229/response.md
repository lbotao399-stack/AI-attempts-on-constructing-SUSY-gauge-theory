# An actual tangent of an observed link product

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c61be61274d3a306270afff7885927eed52dfb31).

## 1. Response before a derivative of the test

Use [Transfer §1](transfer.md) and
[Action §§1–3](../overlap_e12_individual_fermion_rays_20261229/action.md)
including all assumptions and the full retained coefficient
variation of those notes. Use any fixed degree of elementary
rows there with their deterministic data bounds, both spins,
the unrestricted tree square norms, the two budgets for
noisy labels, the permitted shrinking four- and six-run
sides, the corrected equation stack, all the local columns
and any fixed number of rays. Include shrinking gauge
averages as in Transfer. Use field order, converting
the entire coefficient once as in Action.

For the $i$th resolved product $w_i$ take a single link
velocity from [Shift §2](../overlap_adjoint_20261205/overlap_marked_shift_dec29.md).
This means fixing the endpoint choice, the indicated spin
test and the original signs. At each of its actual traversals
use the corresponding left variation of the fine link.
Keep the sign of the differentiated inverse and the
specified one-link transport of the velocity. Let $V_i$
be the sum of those variations of $w_i$, multiplied on
the right by $w_i^{-1}$. It has three Lie components.
Use $v(\lambda)$, with its original normalization
$Z_N g^2/(2h_Nt_N)$, on the left of the translated
polynomial in Shift. The subtraction in this convention
is specified in [Weak action](weak.md). No derivative
of a graph test has been taken yet.

Denote the full image measure with one such Lie component
inserted by $\mu_{i,N}$. For each fixed product we claim
$$
                    \|\mu_{i,N}\|_{\rm TV}
                      \le C_{t,d} y^{-2/5}.                        \tag{1}
$$
This is the norm on $(w,A)$ with the full output. The
estimate holds also for the right frame and for a specified
portion of the traversals with bounded deterministic scalar
weights. Constants may include the fixed list and geometry.
The marked path need not be a row of that list.

To relate the insertion to an adjoint path, put $R$ equal
to the adjoint of $w_i$. The infinitesimal adjoint matrix
of $V_i$ is exactly $(\delta R)R^T$. The Lie adjoint of
$\mathfrak{su}(2)$ has a fixed bounded left inverse on its
image, for instance read the off-diagonal entries of the
cross-product matrix. In the unit Pauli directions of
Pivot the factor has modulus two. In the basis
$T_j=-i\sigma_j/2$ of Finite it has modulus one. Thus
we may estimate the derivative of **one additional adjoint
path occurrence**, multiply by an unchanged inverse already
known on $w$, and apply this fixed linear map. Conversion
of a prefix or suffix derivative to either frame also uses
just bounded adjoint products. The estimate will use the
word with this occurrence before making any approximation.
A derivative of a previously obtained Haar marginal would
miss the problem.

## 2. Removing the rays before simplifying a polygon

Write $P_y$ for varying fixed-degree polynomials in $1+y$
as in [Cuts §1](../overlap_e12_individual_fermion_rays_20261229/cuts.md).
At fixed positions apply Cuts §§1–5 to the marked path
occurrence of §1. A nonaxial representative is a monotone
tick path with boundedly many straight endpoint corrections.
Resolve the bounded pieces and lifts in that lemma.
The full repeated product remains in the graph. A bond
outside a set of at most $P_y$ possible bonds contributes
only the arbitrary-power errors there after summing.
The estimate is for signed integrals with the generator
and velocity letter retained. The velocity does not expose
a new root. Under an internal vertex rotation the transported
Lie vector and the generator transform by the same adjoint.
Only the endpoints of the extra path are exposed, and they
are fixed.

Here is the application of
[Witness §§1–5](../overlap_e12_individual_fermion_rays_20261229/witness.md).
The new path has **no terminal to be summed**. It has
one velocity price $a^{-1/2}y^{-1/2}$, as in
[Transport (3)](../overlap_adjoint_20261205/overlap_marked_transport_dec29.md).
Every unmatched transported site still requires a witness.
Add the fixed path with its turns and the cut to the list of
targets. In reverse order a terminal of side $h$ pointing
to that path costs at most $P_y(h+D_*+1)h^{-2}$, since the
enlarged cell meets only $O(h+D_*+1)$ vertices per lift
on a monotone walk. This counts the first request for the
cut too. If no arrow requests it, count it at the very end
using Cuts. Arrows to this path cannot be on a cycle.
The cycle and root estimates are therefore unchanged.
In particular with $q\ge2$ free ray ends the gain remains
$P_y a^{1/4}$ including the variation, by Witness §3.

For one free ray its middle-third line test in Witness §4
includes the fixed marked path among the fixed graph lines.
Splitting at any one bond adds no new line. The exceptional
volume is at most $P_y a^{9/4}$. Sum this endpoint first,
at cost $P_y a^{1/4}$ including its site envelope. Its
ordinary half power or output price pays the variation.
The same argument for a passive mismatch uses Witness §5.
Every passive match of two rays at the same anchor has
uncut identical transports. Cancel their common product
using orthogonality. This cancellation is made only on the
unmarked members of that pair. There is no differentiated
ray in the elementary list. The paid errors here include
the possible fine half forms and the prescribed output
multiplications as in Action §2. As a result no variable
ray walk with a growing number of turns remains.

## 3. Why only the ends of a nonaxial product matter

After §2 all other elementary paths have a total of
$O(1+y)$ straight runs at fixed positions, including
passive paths and any surviving births. This uses the actual
ternary digit rule and the fixed degree. The additional
stencil positions use a bounded number of runs. Take a
nonaxial representative in §1. Put $M_0=\lceil a^{-1/4}\rceil$
for the reciprocal tick spacing in
[Geometry §1](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md)
with the original rounding, as in
[Ray graph §2](../overlap_adjoint_20261205/overlap_breaking_rays_graph_dec28.md).
Write $L_i$ for the actual number of tick steps on this
representative, numbered in traversal order. Thus
$L_i=M_0\ell_i+O(1)$ with $\ell_i>0$ the fixed length
in the parameter coordinate. Put $J=\lceil y^2\rceil$.

There is a private parameter-axis run in ticks from $J$
to $2J$ and another in ticks from $L_i-2J$ to $L_i-J$,
for all large $N$. To see this, work first with the
fixed straight segment on its lift after resolving shared
portions. In a sufficiently short physical neighborhood
of either end there are no intersections with other
fixed representatives except at the end, by finiteness.
If another segment meets the endpoint at a nonzero angle,
the distance from it at parameter distance $r$ is bounded
below by a positive constant times $r$. The same bound
holds for the collinear continuation on the other side.
Include all relevant periodic copies. At the indicated
ticks $r$ is at least $cJ/M_0$. This dominates the
$O(1/M_0+a)$ path errors and endpoint rounding. Hence
these runs do not share bonds with other representatives.
For the fixed axial grid one can also use the count below.

The prescribed parameter runs have length at least
$c/(aM_0)$ and distinct parallel lines by a nonzero
transverse slope. At most $O(1+y)$ of these can be on
the other elementary lines, including any fixed gauge
stencil assignments. Ignore the boundedly many extra
excluded windows, or select inside the run outside these
windows. The fixed grid has only boundedly many lines.
The two endpoint connectors of the chosen product have
boundedly many runs and must be included in this exclusion.
The tick path itself cannot return along the selected line
by monotonicity. Each of the two groups therefore supplies
a stretch much longer than $D_*$. The choice may depend on
the elementary positions, and no uniform choice of the
**same bond** across the site sums is required.

On a tangent in the middle, after tick $2J$ and before
tick $L_i-2J$, use the two independent Haar replacements of
[Transport §2](../overlap_adjoint_20261205/overlap_marked_transport_dec29.md)
on these stretches. Freeze everything else, including the
central link and velocity. The graph reads the full product
at every occurrence. At fixed full product one independent
rotation conjugates the generator, giving zero. On the
original law the error is smaller than any prescribed
power of $a$ by [Source §2](../overlap_adjoint_20261205/overlap_coincident_marks_source_dec26.md).
Apply this to each discarded assignment. No bound on
the integral of the absolute velocity is inferred.

For a tangent at the early end use
$\delta w_i\,w_i^{-1}$ and cancel the unchanged suffix.
At the late end use $w_i^{-1}\delta w_i$ and cancel the
unchanged prefix, returning to the desired frame with
$\operatorname{Ad}(w_i)$ in the joint test. Thus only
$O(1+y^2)$ straight runs in the added path remain in
either calculation. The graph itself is unchanged. The two frame formulas,
inverse rule and subdivision identity are formalized for
matrix ring products in [TangentProduct.lean](TangentProduct.lean).
From now on the other nonaxial products, including the
full tested product, can be removed in signed estimates by
[Networks §4](../overlap_adjoint_20261205/overlap_measured_networks_dec27.md).
An interior run unused by all the polynomially many
additional straight runs is still available. A tangent
on a straight endpoint connector uses this argument
directly in its nearer frame. For an axial coordinate
one uses its straight interval from the start.

## 4. Remaining terminals

We give the last estimates because the number of possible
cuts alone would not give (1). Use
[Estimates §§1–5](../overlap_adjoint_20261205/overlap_tree_estimates_dec29.md)
and [Prefix §§3–5](../overlap_e12_individual_fermion_rays_20261229/prefix.md).
The fixed graph permits a simpler last step here.

* At fixed assignments the through-interval argument of
  Transport §2 bounds the number of possible tangent bonds
  by $P_y$. One may keep an entire truncated prefix path
  as the differentiated adjacency together with its inverse
  when using this argument. Only the chosen copy is varied.
  Indeed $\delta U U^{-1}$ still uses the conjugated
  generator with all other uses of a common interval reading
  the total product. Geometric restrictions on the traversals
  can only decrease the count. At a witness to the cut use
  the sum over its locations only once, as in §2.
* If $m$ ordinary ends and $r$ equation output ends remain
  apart from the velocity, Witness (1) gives the power
  $m/2+(2-\epsilon)r-1/2$ with $0<\epsilon<1/8$.
  The reverse arrows just added are into a known path and
  introduce no new cycle. Thus $r\ge1$ or $m\ge2$ gives
  a positive power after all the position sums.
  For $m=r=0$ the single centered velocity has the gain
  $a^{3/2-10^{-9}}$ up to fixed costs by
  [Variation (1)](../overlap_adjoint_20261205/overlap_joint_schedule_variation_dec26.md).
  Its output incidence uses Variation (7).
* With $m=1,r=0$ put $H=H_N$ for the minimum extra
  side of [Means (5)](../overlap_adjoint_20261205/overlap_shrinking_means_dec29.md)
  and $K=H^{1/4}$. For the unmatched side $h\ge K$,
  apply Estimates §§1–3 exactly with the extra path a
  fixed target. Every cross-witness to this path has
  the gain $P_y/h$ after projection onto its runs.
  Attachments and cycles of length at least three have
  the inverse-width gain there. The fixed target adds
  no reciprocal pair. On the union of reciprocal pairs
  use the offset and strip estimates of Estimates §2,
  including the extra $O(1+y^2)$ parallel line tests.
  Their inverse-width gains pay this polynomial.
  In particular a mixed ordinary and clover pair may
  survive with a common site $w$. Keep its full mass.
  The sum over the velocity sites $z$ at that $w$ is
  bounded by Estimates (3) because each enlarged ball
  of radius $R$ meets only $O(1+R)$ steps. A fine half
  contact thus has bounded multiplicity, too. As in
  Prefix (3), on unflagged sites the cost apart from the
  pair masses is $C y^{-1/2+2\cdot10^{-9}}S_N^{b'}$,
  with $b'$ the clover count. Use the polynomial bond
  count on the flagged part and the extra column gain
  on output hits, then the width sums of Estimates §5.
  There is no clover stencil variation here.
* For $h<K$ first reduce the clovers at fixed unmatched
  site by Estimates §4. The omitted parts cost at most
  $P_y H^{-1}K^3$, which tends to zero faster than any
  fixed inverse power of $y$. Keep actual equal-site pair
  weights. For $y^{100}<h<K$ use the large-side count
  of [Singleton §1](../overlap_adjoint_20261205/overlap_tree_singleton_dec29.md)
  with $O(1+y^2)$ extra runs. In detail the possible
  sites near ends or turns are bounded by $C(1+y)^{26}$,
  with at most $C(1+y)^{11}$ remaining bonds at fixed
  sites by splitting at all run ends. For a witness at
  the cut itself there are $C(1+y)^2(h+D_*+1)$ bonds
  and at most $C(1+y)^{24}$ sites per bond. Include
  $h^{-2}$. The unmatched singleton root is either a
  fixed exposed end, an embedded retained site, or another
  root, with the passive sums of Estimates §4. Even the
  bound $C(1+y)^{60}/h$ suffices before the remaining
  logarithmic width costs.
* For $h\le y^{100}$ use Singleton (1) on the fixed
  monotone path, keeping the entire $w$-site sum. In any
  ball of radius $R$ the path has $O(1+R)$ steps on the
  bounded lifts. Hence the distance sum with $h^{-2}$
  costs $C_{t,d} h^{3-2p_0}$, $p_0=3/2-10^{-9}$, **without**
  a factor for the number of ticks. A fine contact at
  equality is covered there as well. The unflagged result
  is at most $C_{t,d}y^{-1/2+202\cdot10^{-9}}S_N^{b'}$
  times the pair weights, for a fixed clover count $b'$.
  Use the position test before charging any flag. A single
  flag pays all remaining polynomial powers, and an output
  incidence pays even the full path length. The width
  sums use the two estimates of Estimates (6) and at most
  $1+100\log_3 y$ possible short widths. Since the graph
  is fixed, the exposed root list, including the sites
  of $t$, is bounded independently of $N$. No growing
  grid count is needed in the last estimate.

These are the unprojected arguments of
[Frames §2](../overlap_adjoint_20261205/overlap_frame_contacts_dec29.md)
with a fixed observed grid. Restore the local columns by
Action §3 with a mark away from every local slot. In
particular use its estimate on the local sum with the
extra monotone path and one velocity at fixed sites.
The cut restrictions in Cuts §5 can be imposed independently
of these unrecorded summations. The extra path is a known
target, so no turn loss is charged to a new free terminal.
A velocity hitting a local ordinary still supplies its
$a^{5/2}$ there, and nonempty complementary local lists
retain their power margin even after $a^{-1/2}$. The
remaining terms just restore the bounded local pairs.
This proves (1).

The estimate concerns the Lie-valued response. It has
not yet been applied to a gradient of an arbitrary test.
That step needs [Transfer (1)](transfer.md).
