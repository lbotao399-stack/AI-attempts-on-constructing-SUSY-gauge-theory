# All joint gauge and gluino coefficients at physical resolution

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D02.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [sewing (1)–(3)](overlap_mixed_sewing_dec25.md)
through **1eb86ec9b27982c16ace35c8040404696404a0b9**,
[limits §§1–5](overlap_spectrum_limits_dec25.md),
blob **2f19428dc3e6a3ba6589a983ed6b1277fa321221**,
and [the original source space (1)–(2)](sources20_temporal_forms.md),
blob **b556461134bc79ebd40b319440b0d72159e09b34**.
We prove the physical-resolution coefficient theorem
on the single subsequence of [density §3](overlap_mixed_density_dec25.md).
Here $d=3^i$ is the common physical period,
$a=a_N=1/(n_0L^N)$, the mass is zero and the bare
coupling is $\beta_N-2\kappa$ of
[probe §1](overlap_spectrum_probe_dec25.md).
Use the one real target $x_*$ of
[target (2)](overlap_division_target_dec24.md).
All integrals use the original single Majorana
normalization $\mathcal Z$ and the thermal spin
structure, including the seam signs of every row.

## 1. The coefficient tensor

Take **any** finite collection of measured widths
$u=ah=3^j/32\le d/32$ with integer $j$ and, independently,
any finite collection of fixed auxiliary levels
$l\ge0$. At all sufficiently large cutoffs the
following are simultaneous arguments.

* Keep all $4(d/u)^4$ positive fundamental link
  products at each measured width. Use the actual
  common subdivision for all paths in these graphs.
  Include the polygon observations of limits §2.
  Also keep the entire gauge history $A$ from the
  largest observing level $s$ through zero, as in
  sewing §1. If the auxiliary list is empty one
  may use $s=0$ and forget these data. Denote the
  fixed measured graph, including the polygons, by
  $W_0$. All gauge arguments below refer to $(W_0,A)$.
* Keep all $12(d/u)^4$ site, spin and adjoint color
  coordinates of **each** measured field in
  [joint (1)](overlap_division_joint_dec24.md),
  blob **a6eabf5dfdace4684494449f516d7c7c81bdc2af**,
  in the prescribed source units
  $$
             u^{3/2}\sqrt h\, Q_h D\lambda,\qquad
             u^{5/2}\chi_k,\qquad h=3^k.                           \tag{1}
  $$
  Keep the full equation self subtraction on the
  combined list, and the shared births in $\chi_k$,
  including their dependence on the same gauge links.
  Also allow the ordinary row with no noise,
  $u^{5/2}h^{-1/2}Q_h\lambda$. At $h=1$ the ordinary
  field in (1) is the unmodified microscopic field
  with its physical dilation. Its smooth tests are
  included below as the width goes to zero.
* At auxiliary level $l$ keep all $12V_l$ coordinates
  of $B_l\lambda$ in the cell units of probe §1,
  $V_l=(n_0dL^l)^4$. In field units include
  $a_l^{-3/2}$ on that slot. Take any word in these
  coordinates, with arbitrary different levels.
  Use [raw (1)](overlap_mixed_raw_dec25.md), or the
  centered polynomial of probe (1) with its
  prescribed contacts. The actual fields use the
  **whole** raw output exponential. There is no
  valence correction.

Use any bounded Borel scalar coefficient and any
bounded Borel rows on the direct sum of these
coordinate spaces, **depending jointly** on the
gauge arguments. Take arbitrary products, linear
combinations and linear combinations of their
coefficients. Gauge invariance, when required, is
on the complete polynomial. This includes all
physical-resolution gauge polynomials, covariant
gluino rows, open chains paired into singlets,
and local gauge-invariant Grassmann polynomials.
A word of any length can reuse any of the link
arguments, also with inverse orientation.

In addition allow all the following tests from
limits §1 on this same list.

1. Use the nested trees of [contacts §1](overlap_spectrum_contacts_dec25.md)
   at all widths, including the deterministic
   square sums below, the smooth unblocked and
   shrinking tests of limits §3, the extra four-
   and six-run prescriptions, rays and the sixteen
   local columns there. Use the physical profiles,
   spin lifts and noiseless alternatives there.
2. Use the gauge averages of [widths (1)](overlap_division_widths_dec25.md),
   with the fixed physical and microscopic data,
   and the simultaneous shrinking lists of limits §3.
3. Also admit the 24 current and six bilinear
   orientations of [birth §1](overlap_division_birth_dec25.md)
   with their single and double preimages and
   scalar subtractions. In the joint experiment
   use their prescribed birth at
   $t=\lfloor(\log_L\log x_N)/8\rfloor$, including
   the incident prescriptions of raw §1. Alone,
   or with the auxiliary outputs and $A$ alone,
   one can also use their original birth at $N$
   **in the centered scheme of density §1**.
   This latter option keeps the incident and
   output subtractions on the entire open ket.
   The raw auxiliary words with these additional
   renormalized labels use birth at $t$. We do
   not apply the raw comparison with a multiplier
   of size $\exp(CV_N)$.

At every fixed degree the resulting tensor of
coefficients **converges in total variation on the
fixed gauge arguments**. For continuous position
tests this is distributional convergence with the
bounds below. The selection does not depend on
the Borel rows, the gauge coefficients or the
fixed positive resolutions. No uniqueness across
different selections of the fitted sequence is
claimed.

## 2. Proof on the generating coordinates

Initially use deterministic elementary and gauge
average tests and keep the entire level-$s$
output. Project sewing (2) to $(W_0,A)$. Projection
costs at most one in variation. For fixed positive
widths the connector between two tree roots is
already a product at the finest of the fixed
widths on their overlap. Use the same products
in the straight entries of contacts, in the
observations and in the large gauge averages.
Use the Haar splitting of limits §2, including
actual rounded endpoints at ties. Multiplying
or reversing products then describes exactly
the same fixed graph for all sufficiently large
cutoffs. The limit of that projected comparison
in variation is
$$
 \boxed{\displaystyle
     \text{the measured coefficient measure of limits §§1–3}
           \ \otimes\ \lim_{N\ {\rm selected}}\nu_{s,N}.}           \tag{2}
$$
The measured factor here omits $F_d$. The
second factor exists in variation by density §3
and includes every remaining output slot as
well as the current and pair coefficients.
The limits of both factors are taken on the
same sequence. For two factors use the triangle
inequality on the two telescoping differences,
with the uniform bounds in §3. This proves
(2) also with no observations in either factor.

In detail the measured factor uses the ordered
exponential of the mixed form with coefficient
one and the ordinary skew form with coefficient
one half. There is no equation square. Integrate
the mixed entries of the table of contacts over
the actual intersections. For two noisy ordinary
labels use the tree entry times $\min(u,u')/2$,
from $a(\min(h,h')-1)/2$ before passage to the
limit. For shrinking smooth trees the surviving
mixed coefficient is limits (2), with fourth
power of the limiting width ratio. A shrinking
tree against a fixed tree gives zero. For the
gauge averages keep the fixed positive products
and the actual means in the other cases of
limits §§2–3. The proof there uses $L^1$ errors
before testing the graph and thus gives variation
also with the second factor in (2).

For each auxiliary row at $l\le s$ substitute
$B_{l,s}$ from [raw §3](overlap_mixed_raw_dec25.md)
on its own argument of the exterior coefficient.
Its entries converge at every fixed history by
density §3. This evaluation on $p$ rows has norm
at most the product of the row norms, since the
squared norm of a decomposable exterior vector
is the determinant of its Gram matrix. The maps
$B_{l,s}$ are contractions. For the difference
of the measures use these uniform bounds. For
the change in evaluation integrate the pointwise
difference against the fixed limiting variation
and apply dominated convergence. This works
also when several rows use the same output site.

It suffices now to expand each measured row in
the fixed basis of (1). Every term is a deterministic
coordinate test with a Borel scalar multiplier on
$(W_0,A)$. For a general joint coefficient tensor
of bounded Borel entries use its coordinate
expansion directly. All sums are finite. The same
operations on the original formula give the
claimed finite-cutoff coefficients, including the
equation correction by polarization. In particular
there is no requirement that a Borel test split
as a product between the two arguments of (2).
Variation convergence gives the result uniformly
on bounded sets of these scalar multipliers.
The comparison evaluates both measures at the
same multiplier. It does not assert a limit for
the values on a moving test.

Using a larger $s$ and then forgetting unused
arguments gives exactly the original experiment.
Indeed $B_{l,s'}B_{s',s}=B_{l,s}$ for $l\le s'\le s$,
the contact matrix transforms on **both** ends,
and all unused conditional laws integrate to one.
Substitution, forgetting a tag, refinement of a
gauge path and permutations therefore agree by
the corresponding finite identities and passage
to the limit. For precision, extracting a left word of $k$
odd inserted letters on an open ket first gives
the order (elementary, remaining output, inserted),
since the bra defining $\Phi$ acts on the left of
that word. In addition to the homogeneous sign of
birth §1, move the inserted group across the $q$
remaining slots with $(-1)^{kq}$ to put the output
last. For one odd insertion and one output slot
this is a minus sign. Explicit pair and scalar
terms only change the slot counts by even numbers.
Use this same permutation on both sides of sewing
(2), including the density in (2) above.
The signs are those for left sources, with $(-1)^{p(p-1)/2}$ for the change to field
order on $p$ odd labels. The empty coefficient
integrated against one is one.
## 3. Uniform bounds and the joint test space

Here are quantitative bounds, including coincidences.
Use unit inputs as follows, restoring the product
of their norms by multilinearity.

* For a deterministic measured row take the
  larger of the two square roots
  $$
       \left(\sum_{\substack{u\\\mathrm{widths}}}u^4\|f_h\|_2^2
       \right)^{1/2},\qquad
       \left(\sum_{\substack{u\\\mathrm{widths}}}u^5\|f_h\|_2^2
       \right)^{1/2} .                                             \tag{3}
  $$
  The second is used only with ordinary noise.
  The norm inside the sums uses the counting
  measure on the actual sites and the spin-color
  metric. For deterministic noiseless tree profiles
  use the square root of the sum of
  $|w_{h,X}|^2\|f_{h,X}\|_\infty^2$ over all cells
  and levels in [profiles (2)](overlap_division_profiles_dec24.md).
  For the extra bounded profiles use the supremum
  on a common fixed compact box, including the
  within-cell Lipschitz cost for the limits.
* For each gauge average use the stencil and
  profile bounds of widths §1, so its absolute
  value and that of its mean are at most $C_B$,
  the bound on the absolute profile sum in physical
  units. For the current and pair slots use the
  $C^4$ norm on that box and the fixed orientation
  basis of [density (2)](overlap_mixed_density_dec25.md).
  For a scalar multiplier use its supremum. For
  an auxiliary row in cell units use the supremum
  of its Euclidean norm at that level.
* For a Borel measured row at fixed physical widths
  a sufficient bound is
  $$
   \sum_{\substack{u\\\mathrm{widths}}}
       u^2\max(1,\sqrt u)
       \sum_{\substack{q\\\mathrm{site,\ spin,\ color}}}
                       \|f_{h,q}\|_\infty .                        \tag{4}
  $$
  This uses $12(d/u)^4$ terms at each width.
  It follows by expanding that row only, using
  (3) on each coordinate. For a sum of different
  row types take the sum of the separate costs.
  For a general coefficient array sum the
  correspondingly weighted suprema. In particular
  no microscopic dimension occurs in (4) for
  a fixed physical graph.

For $b$ elementary labels, $g$ gauge averages and
$m$ renormalized orientations, write $r>0$ for
the physical radius of density §1. On these
balls a bound on the coefficient variation,
before scalar and auxiliary evaluation, is
$$
 \begin{aligned}
 1\ &+ b!\,(1+C_B)^g(1+C_B')^b A_1
                       (8m/r)^m\\
    &\quad{}\times
       \exp\!\left\{C_B''r^2+
        [C(1+x_s)+w_0L^{-4s}+C(r+r^2)](n_0dL^s)^4\right\}.          \tag{5}
 \end{aligned}
$$
Use one for the degree-zero power. Here $A_1$
is [forest (2)](overlap_division_forest_dec25.md)
at radius one. $C_B'$ can be taken to dominate
one and all the nontree comparison entries,
for example a constant times the volume of a
unit enlargement of the support box times
$1+\max_{i,j}|G_{ij}|$ from
[moments §2](overlap_spectrum_moments_dec25.md).
$C_B''$ is the scalar bound in density §1.
The fixed constants include the fixed path
choices and the allowed number of superposed
prescriptions. For full torus tests use that
torus as box, with the actual profile sums and
scalar support constants. The $w_0$ in (5)
is that of target (2) for this period.

Indeed for the tree sublist of length $p$ the
orbit estimate of [joint §3](overlap_division_joint_dec24.md)
bounds its coefficient in rotation mean by
$(C\sqrt{1+p})^p$. By the series defining $A_1$
this is at most $p!\,A_1$. In the comparison
polynomial the other entries have no tree cross
term. The absolute pairing sum of the remaining
$b-p$ labels is bounded by
$(b-p)!(1+C_B')^{b-p}$. Use the gauge supremum,
density (1)–(2) and $p!(b-p)!\le b!$. This gives
the second term of (5) for the projected product.
The comparison error is at most one after the
onsets of sewing (2), for each fixed degree, box,
stencil and geometry, by taking
$$
 C_{b+g+m,d,s,B}\left(x_N^{-1/100}
                    +L^{-(t-1-s)/20}\right)\le1 .
$$
The estimate is for the cutoff coefficients, hence
also for their limits. These onsets can depend on
the fixed period and level. Formula (5) retains
the exponential volume cost. It does not provide
a uniform bound in the physical period. No inverse
distance between supports enters (5). Polygon
incidence stabilization uses the actual fixed
lifts and the positive gaps between **distinct**
coordinates as in limits §2. Exact equalities
and repeated observations are included from the
start, with their common intervals.

For the deterministic infinite lists with finite
(3) and the analogous noiseless budget, take all
widths present at a cutoff. Truncation in those
norms has error bounded by (5) times the norm of
each discarded tail and the remaining data bounds,
by telescoping. This proves the limit for all such
fixed tests. Bounded varying data give the uniform
estimate. One cannot deduce a limit for an arbitrary
varying choice from that bound.

For any $p\ge1$ smooth position slots take $C^4$
on each profile, which dominates the separate
costs on fixed charts with the stated physical
weights. A smooth joint test may also be Borel
in $(W_0,A)$ with uniform position derivatives.
On the product charts of limits §5, integrate
the Fourier coefficient in position only. The
supremum in the gauge arguments costs at most
$$
 C_{p,B}(1+|m'|)^{-10p-2}
                  \sup_{W_0,A}\|f(W_0,A;\cdot)\|_{C^{10p+2}}
$$
at frequency $m'\in\mathbb Z^{4p}$. Restoring
the separate costs of the modes and counting
the shells gives the convergent multiplier
$C'_{p,B}\sum_{l\ge0\ {\rm shells}}(1+l)^{-2p-3}$
of limits (4). Apply (5) to each mode with
its scalar coefficient. The tails are uniform
and the finite sums converge in variation.
At the cutoff the expansion gives the original
joint test, including the local subtraction jets,
by absolute convergence through the prescribed
orders. More generally a sum of products with
summable products of the indicated costs converges
by this same tail argument. These conclusions use
fixed physical observations. They do not identify
all varying functions of the microscopic gauge
array with tests of a fixed physical graph.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
