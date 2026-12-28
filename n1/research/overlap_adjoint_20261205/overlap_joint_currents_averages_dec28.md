# Gauge averages and shared tree transports with separated original currents

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E15.2 and E16.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **fcb94bfa2161585d3a5f3df348a6697047ad6014**.

Use the fitted massless SU(2) adjoint Majorana half-overlap,
periodic gauge links, spin antiperiodic on all four axes,
fixed smooth collar and orientation, zero angle and trivial
imposed center. Keep the positive exponent, every saturation
term and the original single vacuum division. Use the
almost-every-coupling and zero-energy selections and the
[November construction](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
(blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
§§7–16, 118–120, Proposition 118.6 and Lemma 118.7,
pp. 954–955) under the hypotheses of the following inputs.
The cutoff limit at fixed selected period precedes the local
period limit.

* [Whole](overlap_joint_currents_probes_dec28.md)
  **489d482a536ee97083e6ef81aaf548cd6744b97e**.
* [Gauge](overlap_reconstruction_gauge_dec27.md)
  **fb0e5f8981cf2e1048ae598790fa05f0cf3d3c9a**.
* [Averages](overlap_reconstruction_averages_dec27.md)
  **1f1bea2ee7e6304f2bd9331ce4772bb3f89e8c82**.
* [Cover](overlap_coincident_marks_cover_dec26.md)
  **87856cdc0193ef70861945142f15425da0555f2b**.
* [Borel](overlap_spectrum_local_dec25.md)
  **af006d4f00404d74786b2e850dc0c08e95e4c1a1**.
* [Local](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Paired](overlap_microscopic_marks_paired_dec26.md)
  **ab01574607e252b655977924dda45d43c00c6ace**.
* [Reading](overlap_division_retained_dec24.md)
  **59e21bc5fe4d4585840a014a9160bcfbcc16b8d2**.
* [Marks](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Step](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Products](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Widths](overlap_division_widths_dec25.md)
  **9bf16fb3d6a8b0ed05467a775553da470bc5698c**.
* [Table](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Schedule](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Source](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [Sewing](overlap_joint_schedule_sewing_dec26.md)
  **599d8226d8e7f5990d673531c3631825515b9c8b**.
* [Forest](overlap_division_forest_dec25.md)
  **9417225582a158e7f1eb2ebd5f8e1df18fb2499b**.
* [Angles](overlap_spectrum_angles_dec25.md)
  **adbbd09d7f19999bfd1356b3c84a31726c380523**.
* [Graph](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.

## 1. The joint comparison

Use the finite list $U$ of Whole §1 with no additional
coordinates. Keep $a=a_N$, $M=a_0/a$, $m_s=a_0/a_s$,
$H_s=M/m_s$, $y=x_N=x+(11/(3\pi^2))\log M$, the selected
period $d$, fixed output $t$ and its gauge history $A$.
Write $\nu(U)$ for the normalized coefficient on $A$
with all output slots, and use subscripts and additional
multipliers as in Averages §1. Let $W$ contain the common
ternary grid at the first width $h$ in fine units with
$ah\ge y^{-3}$, with the fixed polygon data there. Use
$H$ for product probability Haar on the fine links.

Take a fixed coefficient $P$ of the comparison exponential
of Table (3), including the actual shared births, mixed
tree terms with the deterministic square budgets, and
the straight and identity entries of Averages. Keep the
own unmarked means in the local entries. Use finitely
many averages of Widths (1) with the bounded Borel
stencils and site weights of Gauge §1. Allow also
averages over fixed microscopic singlet stencils with
polynomial envelope in $y$, and the corresponding
polynomial bound on their means in finite estimates.
For $b$ averages choose $B$ among $8,16,\ldots,8(b+1)$
so that all widths are at most $y^B$ or at least
$y^{B+8}$, possible by disjointness of the $b+1$
intervening open intervals. Denote the products by
$E_<$ and $E_\ge$ respectively. Use $\bar E_<$ for
the product of the individual unmarked means at their
actual widths. With the original signs,
$$
 \boxed{\displaystyle
 \|\nu_W(U; P E_< E_\ge)
       -\bar E_< W_*(P E_\ge\,dH)\otimes\nu(U)\|_{\rm TV}
                  \le C e^{-c y^{1/5}\log y}.}                     \tag{1}
$$
In this formula use the same measurements, joint placements,
and repetitions in the two measured factors. The convergence
of the measured factor itself on fixed graphs uses the
admissible data of Schedule. The estimate (1) is uniform
also for moving tests within the stated bounds.

## 2. An absolute estimate for the shortest averages

For $Y$ of Gauge §1 at width $u<h_c=\lceil y^{4/3}\rceil$
write $m=\mathbb E_0 Y$ in the original unmarked vacuum.
At unit envelope we have
$$
       \mathcal Z^{-1}\int |Y-m|\,\|T_{U;\varnothing,t}\|\,d\mu
                                      \le C M^{-1/5}.              \tag{2}
$$
To prove this use one of the nonnegative readings $P_t$
of Whole §2 at a time, with its selected physical pairs
and no other fine coordinates. A pair is one row and its
partner at the same links. In particular we shall not
apply Whole (10) to a list in which a current and its
partner would count as two separated positions.

Take the site singlet $Y_o$ without its averaging weight
and its own mean $m_o$. Let $r$ be the first level down
from $N$ with $H_r\ge M^{1/5}$. Then by Step
$$
         M^{1/5}\le H_r\le M^{1/4},\qquad m_r\ge M^{3/4}.
$$
On setting all physical variables to zero, Gauge §4
gives the bound $C M^{-1/2}$ for the total nonscalar
cost and accumulated scalar difference of $Y_o-m_o$
at $r$. We give the additional estimate needed in the
presence of the physical variables. For a nonempty
subset of these variables and one specified gauge
occurrence, the same costs of the **connected** mixed
coefficient are at most
$$
                         C_\eta M^{-3/8+\eta}                       \tag{3}
$$
for every $\eta>0$, summed over anchors. The numerical
subtraction $m_o$ affects only the separate scalar.

Indeed use the weight of Cover (2) on the entry with
the gauge occurrence, doubling the exponent from
$y^{-2/5}$ to two through the first
$\lceil\log_2(2y^{2/5})\rceil$ steps. The unmarked
bounds and all pure physical arrays have their
undiminished exponents. The one-site placement of Gauge
§4 includes all the actual tests and held arguments in
a connected cover of size $C'_j(1+u/b_N)$ with
$b_N=\lceil(\log y)^2\rceil$ and $j=J_N$. This gives
initial cost at most
$$
        C'_j y^C\exp\{C'_j y^{-2/5}(1+u/b_N)\}.
$$
The Borel factor stays on the original held list of
November (12.6), even at a shared argument with a clover.
There is no differentiation on that factor. A clover at
a shared argument contributes its original compact bound
and its numerical weight. The six derivatives on the
smooth factors and the density use Borel §1 and Cover
§3. A bounded number of choices of incident clover
positions per queried site costs at most a fixed power
of the size of the list. On a shared failure keep one
seed and pay the fixed order polynomials from its reserve.
Thus the extra first-step costs fit the same bound with
enlarged $C$. No selection of independent subsets of
the held links occurs.

In Cover §§2–3 the tree is rooted at the unique input
carrying the gauge occurrence. Each other marked
input on $k>0$ physical labels has hit at most
$C_\delta e^{C_\delta y^\delta}m_{s+1}^{-k/2}$
on the step to $s$, by Whole (3). This is less than
every fixed negative power of $y$ throughout the
short initial segment. Hence Cover (3)–(6) still
apply to the remaining vertices. Keep the individual
physical factors when at least one is used. More
explicitly the coefficient of fixed degree can be
obtained by first choosing all its marked vertices.
There are only boundedly many such vertices in
one sum. The extra polynomial in the number of
vertices for their placements is paid by the spare
geometric ratio of Cover (4). On the distinguished
support the corresponding powers of its cover size
use Cover (5). This costs a fixed polynomial in $y$
on each such step. The product of all initial
losses is bounded by $C_\eta M^\eta$ since
$$
  4/3-2/5=14/15<1,\qquad
  C'_j\le C_\epsilon y^\epsilon\quad(\epsilon>0),\qquad
                  (\log y)^2=o(y).
$$
One may equivalently sum over the boundedly many
levels at which new physical subsets joined the
distinguished input.

After that segment use Local (4) on the linear
intervals with the distinguished **total** root sum,
and Marks §3, Products (7) at new joinings. This
costs at most $C_\eta M^\eta$ in all, since the
linear multiplier is at most $1/4$ and the number
of joinings is bounded by the number of physical
labels. At the first attachment, on any step through
$r$, at least one physical hit gives
$m_{s+1}^{-1/2}\le M^{-3/8}$. All other negative
mesh powers may be dropped. Include the possible
scalar exit and its step sum, at most $1+N\le C(1+y)$
choices. Using smaller losses gives (3).

Take a second site $o'$ at periodic maximum distance
at least $M^{1/2}$ in fine units, using its conjugate
centered singlet. At $r$ the total cost of connected
terms carrying **both** gauge variables, with any
physical subset, including all their previous joint
scalar extractions, is at most $C e^{-y^2}$.
Use the ordinary exponents with both gauge radii
$e^{-y^P}$ for sufficiently large fixed $P$ as in
Gauge §4. A fixed number of physical inputs, even
expanded at their original sites for this estimate,
costs only $C M^C$ in all. To see the latter bound
without using a smallness estimate on a large gauge
stencil, give each clover tag radius $e^{-y^P}$ too.
At the first step the original stencil value, its
flag choices and its fixed number of letters fit
the bound in Gauge §4, allowing the full sum of at
most $C M^4$ choices per tag there. After the first
step the total of the resulting increments is below
$y^{-6}$. Use the total-root contraction and the
small additional hit series of Local §2, with spare
output exponent four on each last step. Every joint
term keeps both original position records until
its output or scalar extraction. At $s\ge r$ its
cover is therefore at least
$$
        c(M^{1/2}/H_s-1)/b_s\ge c' M^{1/4}/b_N .
$$
The drop from exponent four to two pays for every
inverse radius and the step sum. This proves the
joint estimate. The other coefficients at $r$ are
the same ones as in the one-site calculation. The
temporary radii and exponents were only used in
bounding particular coefficients.

At $r$ attach radius $M^{1/4}$ to each centered
gauge variable. The total costs of their increments
and accumulated scalar differences at these radii
are bounded by $C M^{-1/16}$ by (3) with
$\eta=1/16$, the pure gauge bound and the joint
estimate. These are costs in the connected arrays.
To continue below $r$ at fixed physical degree, root
each term carrying a gauge label at one such input.
Keep its total norm and the hit bounds on other inputs.
On each maximal linear interval the distinguished
cost contracts by Local (4) except on finitely many
fixed levels. A joining with any other marked input
lowers the degree of each entering part. There are
at most $2|U|+1$ such joinings in the entire tree.
Pure physical hits and restored scalars are bounded
by Whole §2. Therefore the cost at these radii,
including scalar extraction, is at most
$C_\delta e^{C_\delta y^\delta}$ by the finite tree
count there. Restoring the exponential with its
subtracted one-site scalars and undoing **both**
radii gives
$$
 \left|\mathcal Z^{-1}\int
       (Y_o-m_o)\overline{(Y_{o'}-m_{o'})} P_t\,d\mu\right|
             \le C_\delta M^{-1/2}e^{C_\delta y^\delta}.            \tag{4}
$$
This concerns the signed integral of the covariance.

For the remaining pairs the total absolute weight
of second sites per first site is at most
$$
        C(au)^4(1+M^{1/2}/u)^4\le C_d M^{-2}.
$$
Use the unit envelope and Whole (8) there. Together
with (4) and the bounded first weight sum this bounds
the integral of $|Y-m|^2P_t$ by the right side of
(4). Apply Cauchy–Schwarz to the complementary
readings of Reading (1) with this square on one
and Whole (8) on the other. The finite sum costs
$C_\delta M^{-1/4}e^{C_\delta y^\delta}\le C M^{-1/5}$
with $\delta<1$. This proves (2) before projecting
to any gauge observations.

## 3. All polynomial widths on the auxiliary marginal

We first prove on $A$ alone
$$
     \|\nu(U;E_<)-\bar E_<\nu(U)\|_{\rm TV}
                         \le C e^{-c y^{1/5}\log y}.                \tag{5}
$$
Remove the factors of width $u<h_c$ one at a time
by (2), with all other factors kept bounded. Fixed
powers of $y$ are harmless. For the other factors
$h_c\le u\le y^B$, expand the site sums with their
original weights. In the sum over any pair with
centers within $M^{1/2}$ the second weight costs at
most $C_dM^{-2}$ even for unequal widths. The
integral and the product of means on this set
are bounded using Whole (2). There are only a
fixed number of pairs.

On the complement, different stencils have disjoint
fine edge sets, since their radii are bounded by
$C y^B$. Each distinct unoriented edge within
one grid stencil is used as a **single** variable
with its actual repetitions and inversions. Its
entire straight interior is free of every other
edge. Apply Whole (10) to these products successively,
always on the original marginal of the remaining
arguments. The cost is bounded by the right side
of (5). No positive reading with a duplicated row
is needed on this range of widths. After replacement,
the product of the Haar expectations differs from
the product of the individual site means by the
same error by Whole (10) with empty current list
and empty output reading. Multiplying this last
error by the unweighted variation of Whole (2)
preserves (5) on choosing $\delta<1/5$. This proves
(5), with the original near pairs restored on both
sides.

## 4. Sparse products and rotations

To retain $W$ and $P$, take $h'$ equal to the
minimum of $h$ and the widths in $E_\ge$. At fixed
positions of the smaller averages they are a
bounded number of invariant windows of radius
at most $C y^B$. On any unused straight interval
of length at least $\lceil y^{B+6}\rceil$ the
argument of Averages §3 gives error $C_p a^p$
for arbitrary fixed $p$. Here are the changes
for the present coefficient. Expand the physical
rows into sites **only for this error**. Each
has at most $C M^4$ choices and its site coefficient
is bounded by Whole §2. For every such choice
exclude its bounded stencil, its prescribed
coordinate and the smaller windows. Even with the
$100\lceil y^4\rceil$ exclusions of Source §2 there
is a free stretch of length $\lceil y^6\rceil$.
Use Source (3) and the passage following it with
power above $p$ plus all site, coefficient and
interval losses. The measured arguments using the
selected product read its single common value.
On the remaining marginal restore the whole
current sum before any rotation. It is a gauge
singlet, including on a support containing a
rotated vertex.

Consequently Averages (6) holds for these rows
and windows. In detail, for a polynomial number
in $y$ of added runs on the $h'$ grid, remove
the nonaxial polygon interiors by the distinct
transverse candidates of Averages §3, excluding
the full $h$ grid and only the added runs.
Remove the off-grid axial interiors and split
the grid lines at the $h'$ vertices and the
fixed endpoints. Since $h'>2\lceil y^{B+6}\rceil$
eventually, each residual nonempty short interval
has a free end off the $h'$ vertices on just one
such interval. Its rotation fixes the output and
$A$ by $h'\mid h\mid H_t$ and Sewing (1).
This uses the short end rotation also for the
retained descents as in Averages. All long
intervals together use at most $C M^C$ replacements,
which the choice of power allows. Subdivision
and reversal agree with fine Haar.

Expand the entries of $P$ at their actual sites.
Their absolute numerical weights with transports
bounded in operator norm have polynomial sum in
$y$ by Averages §4, using the original counting
square budgets and fixed birth bound. Off the
$h'$ vertices and fixed polygon endpoints perform
the rotations of Forest (1). They preserve $U$,
the smaller singlets, $A$, $W$ and the upper
reads. The lower forest branches are integrated
by leaf removal. On a chain to an extra fixed
vertex in a cell hold its descent product fixed
and integrate all but one edge. Under fine Haar
the resulting function of the retained products
is identical. Every upper connection has at most
$C(1+y)$ straight runs on this grid. Apply the
preceding sparse comparison and restore the
multipliers. Summing first over the upper
choices gives, up to $C_p a^p$,
$$
                 W_*(P E_\ge\,dH)\otimes\nu(U;E_<).
$$
The Haar factor has bounded variation on the
data of Table by Forest (2) and Sewing §4. Even
the polynomial envelope suffices to use (5).
This gives (1).

On the fixed graph the subsequent replacements
below $h$ in the Haar factor alone use Averages
§4, including its $C_d(y^{-6}+a^p)$ error and
the specified selected means. Those errors must
be applied to a bounded physical marginal, as
in that argument. Equation (1) keeps the finite
measured factor intact until then. No convergence
of arbitrary moving Borel functions is asserted.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
