# A microscopic Ward insertion on a growing graph of straight intervals

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **d183397cc627d42af73e3311c399e582060f92a0**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Retain the hypotheses of the following results and the order of scales of Release. The output test in this note is invariant on the auxiliary history. No invariance of the test on the measured graph is imposed.

* [Release](overlap_reconstruction_release_dec27.md)
  **11b7924b4e19107648f7b350fa9fd15cd46f6103**.
* [Mixed](overlap_reconstruction_windows_dec27.md)
  **fa426851e80e9e05ddf72b0c772392007ab00435**.
* [Flags](overlap_reconstruction_flags_dec27.md)
  **20425d033cd506c5ce9755a855d68beb6de9c5d3**.
* [Block](overlap_reconstruction_tied_dec27.md)
  **044669d66363ac6297c56219124327b2c4d32600**.
* [Retained](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Local](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Bands](overlap_schedule_bands_dec26.md)
  **74bd292239c35addb62e0774ca61a0914f78a452**.
* [Step](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Borel](overlap_spectrum_local_dec25.md)
  **af006d4f00404d74786b2e850dc0c08e95e4c1a1**.
* [Marks](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Sizes](overlap_division_local_dec24.md)
  **4eaabd8fabdb19f3d377fe7701b94e11e091efe7**.
* [Conn](overlap_division_connected_dec24.md)
  **410a60374454c009fc491f795d845805283f7f17**.
* [Raw](overlap_division_birth_dec25.md)
  **170603305e81144c98941902622042c53fb9ad61**.
* [Adjoint](overlap_mixed_local_dec25.md)
  **ee580bd14008d212d859b2cb245fc6e5402b19e1**.
* [Operators](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Ops](overlap_occupied_integrand_dec24.md)
  **2d7533f6e81eb64d8a9b608248764072445d4367**.
* [Rot](overlap_occupied_rotation_dec24.md)
  **9b74dea22bc3b6cf0aa8807c834afbf127780494**.
* [Force](overlap_equation_probes_dec27.md)
  **2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**.
* [Hits](overlap_equation_hits_dec27.md)
  **aaa6602a288cf37a07038f4ee8e9718a9e2f71b0**.
* [Combined](overlap_division_combined_dec25.md)
  **6fbfd53078d21ae581c696f773d0260f59936f66**.
* [Graph](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Source](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [Averages](overlap_reconstruction_averages_dec27.md)
  **1f1bea2ee7e6304f2bd9331ce4772bb3f89e8c82**.
* [Angles](overlap_spectrum_angles_dec25.md)
  **adbbd09d7f19999bfd1356b3c84a31726c380523**.
* [Fixed](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.

## 1. Joint variation

Use $U$ in Release §1, including either charge,
the three-letter case and the allowed root tests.
Write $t$ for the fixed sufficiently large output
level, $d$ for the period, $A$ for all the history
at and below $t$, $M=a_0/a$, $a=a_N$ and
$y=x_N=x+(11/(3\pi^2))\log M$. Use the whole
exterior Hilbert space at $t$. If a fine rotation
induces a rotation there, it acts also on all the
lower arguments, as in Combined §2. Take the
projection on measures obtained by averaging this
action on $A$ and the output vector alone, using
independent probability Haar rotations at the
sites of $t$. Denote the total variation after
this projection by $\|\cdot\|_{\rm inv}$. Equivalently
use norm-one Borel tests invariant for this joint
action. The projection acts as the identity in
pairing with such a test. The measured arguments
are held fixed in this definition. The estimate
thus applies to every gauge singlet reading
below the cut, including bounded physical insertions
at fixed $t$ after allowance for their norm.

In addition to the products $W$ of Graph take
at most $C(1+y)^C$ straight coordinate intervals
at arbitrary positions on the fine torus, with
any orientations. Their lengths are at most one
circuit, with repeated uses of products allowed.
Also read at most $C(1+y)^C$ individual links.
Keep all these readings simultaneously in $D'$,
including $W$, the fixed subdivisions of Graph,
the specified descents and common occurrences.
No further cuts of a nonaxial polygon are read. The constants in the
hypotheses are fixed. The measured test can be a
joint function of all these variables and $A$.

Keep $i$ prescribed microscopic centered coordinates
and $j$ prescribed incidences with the output, with
$i+j$ bounded. In source order the latter mean exterior
multiplications by individual columns of the actual
wave-adjusted substitution $B_t$, including their
original signs. Use any fixed ordering of the
centered letters and the insertion, and take the
output multiplications on the resulting ket.
There is no contraction of these $j$ coordinates
with $U$ or with the $i$ coordinates. Their
definition is exactly the ordered adjoints on
the far left of the inserted word, by Adjoint §1
and Operators (1). Right multiplication reverses
the order of the adjoint list in the exterior
algebra. Indeed $X\Omega_+=0$ by
the displayed definition in Operators. Commuting
$X^\dagger$ to the bra through the output letters
gives the stated multiplication. Use this identity
through all ranks.

Let $\nu$ be this coefficient measure on $(D',A)$
in vacuum units, with all the specified coordinate
indices still available. For $p$ the parity of $i$,
and for any $\delta,\epsilon>0$, we have
$$
 \boxed{\displaystyle
    \|\nu\|_{\rm inv}
      \le C_{\delta,\epsilon}\exp(C_{\delta,\epsilon}y^\delta)
              M^{p/2} M^{(-5/2+\epsilon)j}.}                       \tag{1}
$$
All constants are uniform in these positions,
including the placements of the additional
intervals. In particular testing by entries of
a product of transports costs their operator
norms. There is no count of internal color
assignments on the right. This is a signed
estimate after the projection and the integrations.
Keeping every intermediate fine link of an
interval as a separate argument would exceed
the stated budget in general.

## 2. Many measured windows

First take a list of at most $C(1+y)^C$ windows
of radius at most $C(1+y)^C$ in fine units. Use,
on each window, a gauge singlet consisting of a
Borel tensor of its links and a subword of the
additional coordinates, including the adjoints.
Require that for each window the sum of the
absolute coefficients at each argument be at
most one. A constant cost is allowed per **letter**.
Use the window tensor in the original positions of
the subword, keeping all the exterior permutation
signs. The ordered lists of letters can interlace.
We claim (1) even in full variation on $A$ for
this list. We also allow a finite set of outcomes
on each window, taking the same pointwise sum
over these outcomes in the bound, and keeping
the entire list of outcomes in the variation.

Here is the extension of Release §§3–4. Let $b$
be a fixed positive integer such that both the
window count and the maximum radius are at most
$y^b$ eventually, with the same bound on the
number of additional positions. Introduce one
square-zero label per window and one for the
group of descendants of one site as there.
Use the finite coefficient algebra in which a
coefficient on a label subset is an array on
the Cartesian product of its finite outcome sets,
with the sum norm. Multiply disjoint coefficients
by the tensor product in their specified order,
and set the product zero at an overlapping label.
This norm is multiplicative on pure disjoint
products, and the total sum at positive radii
is submultiplicative. The idempotent inspections
of Flags act on the same arrays with the same
bounds.

In particular the incoming value norm takes the
supremum of the sum at a common argument.
This order is preserved in the marked estimates.
In the first integration hold the union of the
non-tree arguments as in Borel §1 and Release §3.
In a regular term, at fixed held arguments even the
outcome assignment is constant under differentiation.
Take the sum norm after this differentiation, inside
the integral, before bounding the arguments.
The change back with its Jacobian is common.
On a frozen argument take the sum norm at its
actual value. The sum norm of each directional
derivative is thus estimated by the same Gaussian
moments through degree twelve and the same support
polynomials. In subsequent steps, taking this norm
at the same arguments for each array commutes
with the majorizations by sums, products and
integrals of nonnegative bounds. In Taylor
differences take the norm under the integral of
the derivative. In particular a supremum followed
by summation over outcomes is never required.
Scalar extractions here are numerical arrays
in the same algebra. Their constant label-free
part is the original one.

Give each of the square-zero labels radius
$\exp(-y^P)$. Take $P$ large in terms of $b$
and the fixed list of letter types. The cost
through the first push is at most $y^{-6}$
at these radii with the reserves of Release.
In detail, each enlarged window has at most
$C y^{4b}(1+y)^C$ sites and bonds, using the
first-step ratio and charts of Step (3).
The cover, branch and held-list costs of
Release §3 per vertex are at most
$\exp(y^{P-2})$ by increasing $P$. The
absolute first-step cost of the bare group
is at most $M^C$ before its radius, including
the original face estimate. There are only
a bounded number of extra letters in **all**
the vertices together. Thus the raw lists
and the possible contractions into them in
Marks §2 have the same bound as for that
fixed number. Vertices carrying only
readings have no raw slot choices. For the
sum over windows use the sum of the input
costs at these radii in the total-root
bound of Local §2 and Marks §3, including
in the hit bounds of every further vertex.
Equivalently sum the positive trees with
a distinguished root and the remaining
hit series with ratio below $1/2$.
The choices among $y^b$ windows are then
already paid per occurrence. No differentiated
order is being taken once per label.

Use the input and single-step output cover
reserves two and four of Release §3. Set
$$
            T=\exp(y^\tau),\qquad 0<\tau<\min(1,\delta),
            \qquad K>P+b+5 .
$$
At an eligible site $o$ at level $s$, i.e.
$m_s=a_0/a_s\ge T$ and distance greater
than $T$ from every window ancestor, use
the ball of radius $\lceil y^K\rceil$ about
$o$. Keep the earlier failures as in Release.
The mixed increments involving the group
and another label have cover at least
$cT/b_N$ at every possible extraction, with
$b_r=\lceil(\log x_r)^2\rceil$. At the clean
test only the exceptional group entries
with a flag outside the ball can remain.
Their cover is at least $c y^K/b_s$.
The difference estimate of Flags (2)
therefore bounds the total error, even
after undoing all the square-zero radii, by
$$
 C y \exp\!\left((1+y^b)y^P\right)
       \left(e^{-cT/b_N}+e^{-c y^K/b_s}\right)
                                  \le C e^{-y^2}.                   \tag{2}
$$
This is a bound in variation on the entire
array. Every pure regular action remaining
is precisely the one in Release §3 on
the actual conditional ket, including the
other windows. At this point all their
original functions can be reassembled.
Their sums over outcomes cost at most a
constant depending on the fixed number
of letters, by the pointwise bound. The
reassembly is before any absolute bound
on a conditional integral at $s$.

## 3. The output columns

We justify the full power of $M$ on each of
the $j$ prescribed multiplications. It cannot be
taken outside the microscopic signed integral as
a deterministic coefficient. At the cut $s$,
before the regular action, each such adjoint has
become exterior multiplication by the corresponding
column of $B_s$, by the original order. This
multiplication is represented on that ket by
the linear combination of the adjoints at $s$
with those column coefficients, with the fixed
exterior signs. Let $H_l=a_l/a$. By Bands §§1–2,
at step $l$ of ratio $L_l$ there are $J_l-1$
centered boxes. Each component of the displacement
is bounded in input site units by
$(J_l-1)(L_l-1)/2$. Rescaling the displacements
to $s$ and including the centered parent error
gives the maximum distance to the parent at most
$$
 \frac{1-H_s^{-1}}2
  +\sum_{\substack{s<l\le N\\\mathrm{steps}}}
          \frac{(J_l-1)(H_{l-1}-H_l)}{2H_s}
 \le \frac{J_N}{2}(1-H_s^{-1})\le C(1+y).
$$
Here $J_N\le J_0+N$ and $3^N\le M$. Gauge
choices preserve the allowed digit displacements.

Expand one monomial of the regular action in
$X,X^\dagger$ on this level as in Block §3.
Move the $j$ designated multiplications to its
left using the anticommutator. In the term with
no deletion of a designated multiplication they
now give precisely the columns of $B_{t,s} B_s=B_t$,
in order. Their exterior operator norm is at most
$$
                    C_{\epsilon,t} M^{(-5/2+\epsilon)j}            \tag{3}
$$
by Retained (7). On the rest use Mixed (2)
with $i$ microscopic coordinates. In particular
the parity for the extra gain there is that of
$1+i$, even if some of the $j$ multiplications
have odd degree.

In each term deleting such a multiplication,
a slot of the monomial after projection must
reach the support of a designated column.
The cover at $s$ contains $o$. The other site
is at distance at least $T-C(1+y)-Cy^b$. Either
the original cover has at least $cT/b_s$
balls or a kernel moved a slot at least $cT$.
Use an extra unit of cover in Release (2)
and an extra unit in the displaced-end
majorants of Block §3. In the latter case
one can charge the move by an additional
$\exp(l/b_s)$ there, $l$ the length of that move,
by the same delayed strip bound. This pays
$\exp(-cT/b_s)$ in both cases. More explicitly
one keeps the original $k$ slot choices and
kernel sums for a degree-$k$ monomial. Each
designated deletion costs at most one in its
column entry and saves a factor $h_s$ in
the remaining slot weight, where $h_s$ is
the slot unit. The ordering of the remaining
letters and the two readings then have the
bound of Mixed §3 without the parity gain
and with a fixed extra power of $1+k$ for
the choice of deleted slots. This power is
paid by using a larger fixed pre-ratio constant
in Block, or by the geometric degree reserve.
Keep the factor $\exp(-cT/b_s)$ before summing
the monomials with Release (2). The total is
less than $C e^{-y^2}$ even with a fixed power
of $M$ and all site counts. No such step would
be valid with the **unprojected** coefficient
interpreted as the whole action.

Use the first-eligible decomposition and the
first clean identity Release (5). The number of
first sites acquires only the factor $1+y^b$
in Release (4). With $\mathcal S$ the sum of
$S_l^{3/2}$ over preceding failed levels as in
Mixed, a site at $s$ has cost apart from (2)
and the deleted terms at most
$$
  C_{\delta,\epsilon} y^C e^{C_{\delta,\epsilon} y^\delta}
   M^{(-5/2+\epsilon)j}\,
     m_s^{\,1/2-7(1-p)/5} e^{-2\mathcal S}.                         \tag{4}
$$
At never eligible leaves or on the final all-failed
term move all designated adjoints to the output
first, exactly, and use Release §4 there. This
gives (4) at $s=N$ with the indicated failures,
and the same truncation error by Force §2
and Hits §2. The polynomial number of pure
gauge readings costs one after reassembly at
each history. Sum the descendants by Release (7),
then the initial sites and levels as there, taking
a smaller $\tau$ if necessary. The sum of all errors
of type (2) costs at most $C y M^4 e^{-y^2}$.
This proves the window assertion.

## 4. Splitting a measured graph

Start with the prescribed coordinates and columns.
First use the truncations of Force §2 and Hits §2.
For estimating only the error in replacing a
product by Haar, expand $U$ at individual roots
with its original coefficients. Use (3) for the
truncation errors. For the Haar replacement
use the individual first-step windows of Retained
§5 for the designated incidences, keeping their
full dependence on all later arguments as in
Graph §2. The argument of Graph (2) now has
a bounded number of microscopic coordinates and
windows with total coefficient cost a fixed power
of $M$, before reading the graph. Thus, on any
single straight stretch of at least $\lceil y^6\rceil$
bonds free of the other products, Source §2 applies.
The bounded windows at this use have radius
$C(1+y^2)$ up to first-step enlargements.
They can be excluded with the $\lceil y^4\rceil$
separations of that result. Its conclusion is a
variation estimate with the complementary products
held. The number of those products does not enter
the estimate. Each step gives the product of Haar
with the **original marginal** on what is left,
with error $C_P a^P$ for any fixed $P>0$.

First remove the nonaxial representatives of $W$
by the free run of Graph §3 and Averages §3.
Their interior has at least $c a^{-1/4}$ runs in
the parameter direction at distinct rounded values
of a transverse coordinate. Each added parallel
interval excludes at most a bounded number by
the common lifts. This also applies to the added
single links. The fixed geometry gives a remaining
free run of length at least $c a^{-3/4}$. Integrate
the whole representative as **one** product
using that run. This does not generate a new
variable for its reverse or a second occurrence.
For the remaining axial representatives use the
telescoped straight intervals. The count of runs
including measured descents is now polynomial in
$y$, since $ah\ge y^{-3}$ on the measured grid
and each descent has at most $4(1+\log_3(d/a))$
runs.

Split on each coordinate line at all run ends,
identifying all common pieces, also at a periodic
cut. Keep one oriented product per piece. There
are at most polynomially many. Transverse
intersections share no bond. Use the preceding
Haar replacement for every piece of length at
least $\lceil y^6\rceil$, using half-circuits
or a larger threshold $4\lceil y^6\rceil$ if
a lift must be split. A product with an independent
Haar factor inside has Haar law also after the other
parts are forgotten. Under fine Haar these removals
are exact. The variation errors can be made at most
$C_P a^P$ in total for every fixed $P$, and the
original composition into all read variables is
a common measurable map. In particular a very
long product is never expanded in its intermediate
color indices at the cost of the absolute coefficient
sum.

For the remaining short pieces take all their fine
links, and include the sites of the $i+j$ specified
coordinates. Make connected components by incidence
at sites, allowing isolated sites. Each component
has diameter in fine units at most a fixed polynomial
in $y$, by the total length. Fit each into a window
of §2. Ignore the removed Haar data temporarily.
The measure on the remaining arguments is the
original marginal. In the projected reading, independent
site rotations on these components leave the output
test unchanged under the induced action. The full
$U$ is a singlet, including on its restricted
roots. At a specified slot the same rotation acts
in its color index, including for a column
multiplication by covariance of $B_t$. Thus one
can project each component independently.

For precision, partition the link arguments of each
component into any finite Borel partition. Rotate its
cell indicators jointly with its fixed coordinate
tensors and integrate the rotations. The resulting
coefficient at each outcome is a gauge singlet on
that component, with its letters in their original
places. At fixed link arguments, the sum over
outcomes of absolute coefficient values costs
at most $C^{i'+j'}$ for $i'+j'$ slots there,
by the triangle inequality under the Haar integral
and the exact partition identity. This is one
for a pure gauge component. The projections
are independent since the site sets are disjoint,
even if their covering boxes overlap. Section 2
with §3 applies. All finite partitions of the
component arguments give the same bound. It
extends to joint Borel tests by the rectangle
algebra on the finite product of the component
spaces and the retained space, approximating
simple tests in the variation of the given finite
measure. One can first project the output, so
that this argument needs no invariant partition
of a gauge orbit. Each fixed cutoff has finite
variation by the microscopic expansion and Retained.
Finally restore the independent Haar variables,
compose and remove the truncations. This proves (1).

The assertion allows arbitrary Borel tests of the
measured products after the spatial positions
are fixed. A number of **straight runs** growing
as $a^{-1/4}$ has not been allowed in the additional
list.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
