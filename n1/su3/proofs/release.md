# Common integration of original composite sources beside short windows

OpenAI Codex, 2027-01-01. E07–08, E10. Use
[inspection](inspection.md), [multiple](multiple.md),
[the held outcomes §2](../../research/overlap_adjoint_20261205/overlap_measured_networks_dec27.md),
[restricted frames §§2–3](../../research/overlap_adjoint_20261205/overlap_breaking_multiple_sites_dec28.md),
[simultaneous inspection §§2–4](../../research/overlap_e08_same_source_coincidences_20261229/common.md)
and [individual releases §§1–3](../../research/overlap_e08_same_source_coincidences_20261229/sites.md).

Use the full coefficient of multiple §3 on
$L$, with all actual fields at $N$ and all
physical coincidences. Fix $d,t$ as in inspection.
Take up to $y^b$ windows of fine links of
radius at most $y^b$ for any fixed $b$, a
bounded number of individual centered fine
coordinates, and $j$ prescribed right exterior
multiplications at the output by actual fine
columns. These multiplications use adjoints
on the far left of the raw word in reversed
order, by occupied §2. Keep a fixed positive
physical gap between every such position
and $L$. No condition concerns the retained
exterior vector and the history from $t$
through zero. Then the total variation on these
and the window results satisfies, for every
$\delta,\epsilon>0$,
\[
         C_{\delta,\epsilon}\exp(C_{\delta,\epsilon}y^\delta)
                       M^{(-5/2+\epsilon)j}                       \tag{1}
\]
as an upper bound. All fixed-list constants
can depend on the gap and the period.

## 1. A signed comparison before absolute bounds

Use arbitrary finite outcome partitions at
the windows. Give each window an independent
label. On a subset take the sum norm in
the Cartesian product of its outcome sets.
Take this norm **inside** the supremum on
arguments, also for derivatives. Multiplication
on disjoint labels is tensor multiplication
and products on repeated labels vanish.
Use one label per physical argument too.
For every short window component average
over site rotations except at embedded
$t$ sites, rotating the fixed extra letters
as well. The full output is unchanged by
these rotations. Such a component can
contain at most one embedded site since
its diameter is polynomial in $y$. The
tree slice transformations are allowed
at each subsequent step, since the
rotations fixing all next roots fix the
embedded $t$ sites. The repair rotations
act by the opposite change of auxiliary
frame and preserve product Haar. The
response at a pinned site has the identity
frame. This leaves a sum of moduli
$\le C^{k+j}$, $k$ the number of remaining
fixed letters, at a common argument.

Use radii $\exp(-y^P)$ with $P>b+5$ sufficiently
large for the following bounds. At the first
step hold the union of non-tree arguments
of a window term, differentiating only the
conditional density and the smooth factors.
On returning to integration variables the
eight-dimensional Haar Jacobians cancel,
and derivatives use at most twelve Gaussian
moments as in ordinary §1. In integrating
a bounded window functional keep the common
argument also in the outcome sum. On a
failed branch take values at the actual
arguments. Each enlarged set has at most
$C y^{4b}(1+y)^C$ links, with held-coordinate,
support and decision costs bounded by
$\exp(y^{P-2})$ after increasing $P$.
Physical stencils, their full position
sums and local coefficients cost at most
$M^C$ at entry by multiple §§1,4. For the
chain kernels use the exponential block
sums there with the affected link anchored.
A fixed number of slots is used at the
initial multiplication, irrespective of
the number of gauge arguments. This
gives total marked norm at most
$\exp(-y^P/2)$ after the first push,
using the sum over all windows as a hit
bound in the two tree sums. For true
singlet increments use inspection §1.

For terms with a restricted colour frame
leave even constant regular parts on their
original masks. Keep the entire terms and
do not extract a scalar there. One step
costs at most $C(1+y)^C$ times their
total norm, and the analogous bound for
a difference includes also the change in
unrestricted inputs. In fact use the zeroth
real marginal and its six derivatives in
orderstep §2 before any low jet cancellations.
The anchor and degree powers are paid by
the spare cover and the slot gain of
inspection (4). There is no need for a
curl in the one-slot bound. For the other
terms root at a restricted input and use
the total sum as the hit norm on others.
The geometric bound of inspection §1
applies while the restricted sum is at
most $y^{-5}$. An idempotent at radius
one costs a fixed factor per level also
on these entries. There are at most
$C(1+y)$ steps, so the initial radius
pays the entire product and this argument
closes by induction. All bounds also apply
to a deletion of entries with a given
mark, estimating the difference by a
telescoped occurrence. The surviving
terms without that mark are unchanged.
The finite variation assertions follow
from the estimates for arbitrary partitions
by approximating a finite partition on
the joint space by rectangles in the
sum of the finite coordinate variations.

## 2. One group for all physical arguments

Use $r$ of inspection with $\tau<\min(\delta,1)$.
Set $R_0=\lceil y^K\rceil$, $K>P+b+6$.
Take a larger fixed polynomial $D$ for the
distance in inspection §3, after all degree
and displacement powers. At level $r$ split
**each profile** by a periodic smooth partition
on boxes of side $C a_r$, using the AP lifts.
Use translates of a doubled smooth bump
normalized by their sum. Test all current
centers together for at least one flag in
the union of their balls of radius $R_0$.
On a clean result stop at $s=r$. On failure
keep its indicator and refine every profile
again in the same fashion at the next
level. Stop on the first clean result, or
at $N$ with no further test. The identity
is on the signed evaluation on original
histories. Partitions act before derivatives,
including derivatives in diagonal terms
and central differences. Use the summation
identities of detector §2 on the full refined
profiles. There are $C m_r^{4p}$ initial
tuples and at most $C_p L_{l+1}^{4p}$ choices
per refinement for $p=|L|$. At derivative
order $a$ the loss per argument is at
most $C_a m_s^a$ by $\sum_{l\le s}m_l\le3m_s/2$.
All estimates extend to joint tests by
the compact tensor expansion of whole §3.

At a success $s<N$, in the absence of other
marks, the full exponent coefficient for
each subset $B$ consists of its regular
and packing increments $G_s(B)$ and the number
\[
  \sum_{s\le l<N}(W_l(B)-C_l(B))-\sum_{l<s}C_l(B)+\Delta(B),        \tag{2}
\]
where $W_l$ is the total scalar at extraction,
$C_l$ its prescribed subtraction, and $\Delta$
the signed translation correction. Use $W_l=C_l$
for an ordinary singleton. In particular the
counterterms for steps below the cut are still
included. The total sum over anchors of the
increments, with the final-step cover reserve,
and the modulus of (2) cost $C m_s^A$ with
fixed $A$. For the increments use multiple
(3) or extension (2), including $C m_s^4$
sites. The first sum has the summable
$m_l^{-9/10}$ factor of extension §3. Use
the absolute Taylor cost at the finitely
many lower scales, each at most a fixed
power of $m_l$ besides the partition loss.
Use the finite logarithm on all translated
sublists for $\Delta$ at zero, by jetlimits
§5 and multiple §3. This proves the stated
cost even when a subset has negative weight.
At $s=N$ use the raw bound $C M^A$.

Replace the full group at a success by
the coefficient of the exponential of
(2) and its pure regular increments of
cover at most $c R_0/b_s$, acting on the
ket without this group. The signed error
in (1) per tuple is $\le C e^{-c y^2}$.
Indeed the gap to the windows gives at
least $c m_l>D$ in level units for all
$l\ge s$. There are no finer tests on this
group. A mixed increment or extracted
number has a representative from each
support at the level of joining, including
the original shifts of any diagonal stencil.
This follows by keeping supports at
extraction and using the forward identity
of extension §1 on the evaluated profiles.
It does not require a locality estimate
on construction of the numerical inverse.
Use the spare cover on all such terms.
A packing entry bearing a physical mark
has an assigned flag, forbidden on the
inspected sites. Any other assigned flag
requires a cover of size at least $c R_0/b_s$.
Thus removal of mixed terms, exceptional
terms and long regular terms has cost
\[
       C y^C(e^{-cD/b_N}+e^{-cR_0/b_N})
\]
at the small radii, using the last output
reserve. This bound persists by §1 up to
$\exp(C y\log(2+y))$. It pays restoration
of all radii, with logarithmic cost at most
$(p+C y^b)y^P$. Group short scalar zeros
with their masks in the deletion. Previously
extracted disjoint numbers pass outside.
The remaining physical exponential factors
in the even source algebra, and its projected
excitations multiply on the one conditional
ket by changes §3. We may now restore the
original histories of all the other marks.

For absolute bounds on the last leaves,
truncate kernel chains at $y^2$ blocks
and face logarithms below $-y^2$. The
integrated error costs $C e^{-c y^2}$.
Indeed reserve half the exponential on
chains, and use exponent $3/4$ instead of
$1/2$ in multiple §1 to take out $e^{-y^2/4}$
at a discarded face. For a fixed number
of affected faces use their positive
$\sqrt w$ weights as in hard §1 on the
two complete-line readings of variation
(2). The held startup bound there for a
fixed union, followed by the total even
sum of inspection §1, costs at most a
fixed power of $M$ including all physical
placements. Remaining log derivatives on
$w\ge e^{-y^2}$ have polynomial bounds
for fixed order: in the integral defining
$w$, split the bump product at $e^{-2y^2}$.
Above that threshold each inverse bump
argument is $\le2y^2$. Below it use the
$3/4$ power estimate before dividing by
$w$, with the additional bounded polynomial
factors. The raw costs therefore fit the
asserted bound. No truncation is made
on the regular pure group at success.

Apply inspection (3) and §3 there to all
the regular blocks of the exponential at
$s$. The pure costs just proved pay for
$e^{C_0 n} h_s^k$, retaining the $2^{-k}$.
At the last leaf the fixed fine slots can
be handled by (3) directly. Thus besides
the output power each tuple costs
$C y^C m_s^A e^{-2\mathcal S}$. At every
level of growth of $m_s^A$ past $m_r^A$
there is a required failure. By inspection
(1) one half of the failure exponent pays
the growth and all refinement counts.
A fixed number of excluded levels costs
only a polynomial in $y$. There are
$O(1+y)$ choices of stop and
$m_r<e^{y^\tau} L_r$. This proves (1)
on summing. The number of tuples is at
most $M^C$, harmless for the signed errors.
