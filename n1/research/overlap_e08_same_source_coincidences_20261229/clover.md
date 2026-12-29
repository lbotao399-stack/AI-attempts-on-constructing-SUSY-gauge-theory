# Transported curvature and a cancellation at each pair of sites

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E08.2 and E07.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

## 1. A finite rule

In [Measurements](measurements.md) include
the transported even variables of
[Paths (1)](../overlap_adjoint_20261205/overlap_local_ward_curvature_paths_dec28.md).
Use the six increasing planes with the
four leaves, and the actual path out to
$v$ in directions $2,3,1,4,1,4$ with
the six lengths there, including
$P=\lceil\beta_{\rm bare}^{14}\rceil$.
Take any of the fixed positive aligned
cell sides of that result, including
$1/32$, with side at most $d/32$.
Use separately polarized positions
with bounded deterministic site profiles
and the admissibility conditions of
[Pairs §3](../overlap_adjoint_20261205/overlap_local_ward_curvature_pairs_dec28.md)
when taking limits.

Adjoin all their site choices to
$\lambda$ in Measurements (2).
Suppress the weights $a^2 f_i(av_i)$
and write $Y_i=R_{v_i} F_{p_i}(v_i)/g$
for a single site in a component. Use
as $C_{ij}$ **zero** unless $v_i=v_j$
and the connector of Pairs §1 is allowed.
Otherwise use that same connector with
its two indices and the scalar
$$
       \frac{\mathbb E_0(F_{p_i}(v_i)
                     \cdot F_{p_j}(v_i))}{3g^2}.                   \tag{1}
$$
All connectors are on the same realized
graph with the original spin and metric
conventions. For instance the straight
connector is along direction two when
the other corner coordinates agree.
At a conjugate source use the conjugated
entry in this bilinear rule. Write
$C_\pi=\prod_{ij\in\pi}C_{ij}$ for a
partial pairing, $V(\pi)$ for its set
of vertices. The products are entrywise
in the ordered external labels, with
one common gauge configuration. Define
$$
 \begin{aligned}
 W(B)&=\sum_{\sigma\text{ partial on }B}
    (-1)^{|\sigma|} C_\sigma
          \prod_{i\in B\setminus V(\sigma)}Y_i,\\
 \mathcal Y(A)&=\sum_{\pi\text{ partial on }A} C_\pi
       \left(\prod_{i\in B}G_i\right)W(B),
                     \qquad B=A\setminus V(\pi).                   \tag{2}
 \end{aligned}
$$
Here $A$ indexes just these even labels.
Use the factor of Test (1) for each
end and turn of the path of $i$ in
$G_i$, with the repeated positions
of zero runs used once. As elsewhere
these factors multiply the **original
test** before all physical derivatives.
In particular they multiply a subtraction
in $W(B)$ as well as a remaining $Y_i$.
The choice supplies measured incidences
with those ends and turns. It adds no
cut on any pair of physical arguments.
The leading $B=\varnothing$ choice has
no such incidence.

For any one assignment, at $G_i=1$
the coefficient of a fixed nonempty
pairing $\tau$ with other sites left
raw is $\sum_{\sigma\subseteq\tau}
(-1)^{|\sigma|}=0$. Thus (2) is exactly
the original product with no physical
readings. For general $G_i$ its
coefficient at that same $\tau$ is
$$
     \prod_{i\notin V(\tau)}G_i
                 \prod_{ij\in\tau}(1-G_iG_j).                      \tag{3}
$$
This is the explicit finite list of
changes from the bare even product.
Expansion of the first product in
$1-G_i$ writes the change in the
empty pairing as well. They restrict
to sublists and can be restored by
the signed opposite changes. This
identity uses no Gaussian assumption
on the $Y$'s or independence of their
leaves and transports. In particular
no entry of a limiting covariance is
inserted at the cutoff.

## 2. Comparison including the site labels

**Theorem.** For (2), Measurements (2)
holds on this larger assignment space.
In $\mu_\lambda$ use exactly the sum
over **perfect** pairings of the even
variables with the same-site values (1)
and their actual Haar-side connectors.
In particular a prescription with one
even field uses the mask on that single
field. This is an extension by specified
contacts. It does not give a limit for
the direct unmodified variation of a
transported leaf near a physical slot.

To prove this, fix the outer pairing
$\pi$ of (2). Its site weights are
$a^4 f_i f_j$ on matching sites, up
to the bounded-index connectors and
the polynomial envelope of $1/g^2$.
Their total absolute cost is polynomial
in $y$. The case $B=\varnothing$
follows from Measurements, holding
these connectors inside the common
graph. Suppose $B$ is nonempty. We
show that the sum of variation norms
for this entire branch costs at most
$C M^{-1/20}$, also when small gauge
averages are present.

Expand $W(B)$ and fix its partial
pairing $\sigma$. Its paired positions
now also have the polynomial absolute
envelope. All remaining raw $Y$ sites
have weight $a^2$ and a polynomial
envelope. The naive free sum for one
would cost $M^2$ up to this envelope.
The unused-stretch errors of
Measurements §2.1 can absorb these
fixed powers. Every raw path is an
additional six-run product with
its terminal clover in a bounded
stencil. Its endpoints and turns
have the prescribed physical gaps
by (2). Apply the geometry of
[Extra §§2–3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1a87913d9d895250cdbb7dbfad95c73c096b4844/n1/research/overlap_e10_measured_gauge_incidence_20261229/extra.md)
including such paths among the active
additional paths. In particular the
overlaps of their axial segments are
split jointly. The terminal factors
with their transported color enter
the same short-window projection.
Their full tensors are equivariant
even if a terminal is on an embedded
$t$ vertex. All fixed-site bounds
of Measurements §2.1 hold with this
extra polynomial price. A numerical
connector in $C_\sigma$ needs no
gap of its own because it belongs
to the fixed graph.

Here is the count before the short-window
bound. Use Paths §2 and
[Endpoint §§1–2](../overlap_adjoint_20261205/overlap_measured_endpoints_dec27.md)
at the original assignments, before
splitting the occupied grid. Each
terminal clover is covariant precisely
at its own terminal. Its stencil can
be excluded in selecting the $y^6$
stretch. The root of a $Y$ is fixed.
Include the additional roots, not
all terminal sites, among the possible
witnesses for singleton variable root
classes. For a surviving path choose
one witness arrow as in Paths. Include
the actual number of turns of a ray,
at most $C(1+y)^C\lceil a^{-1/4}\rceil$.
There is no need to spend a positive
power on the physical insertion since
Common (1) is available. More explicitly,
up to polynomial factors in $y$ and
arbitrarily small power losses,

* an incoming-free vertex costs at most
  $a^{7/4}$ for a $Y$, $a^{3/8}$
  for a fermionic grid path and $a^{9/4}$
  for a ray by Paths (3). Retain the
  additional output column factors if
  present. The $Y$ bound uses the
  site weight $a^2$, including when
  the target is a ray,
* on a cycle of length $b\ge2$ drop
  the outgoing restriction at the
  smallest width. Its free count
  times all the inverse squares is
  at most the expression of Paths (4).
  Only arrows into rays cost the extra
  $1/4$ per ray. Every fermionic vertex
  contributes at least $1/2$ before
  this loss. A cycle with a fermionic
  vertex therefore gains at least
  $1/4$. A pure $Y$ cycle of length
  at least three gains at least $2$,
  since the largest width is of order
  $a^{-1}$ in fine units. A pure
  $Y$ two-cycle may have zero gain.

Apply [Count (3)](count.md) for any
local unpaired sites or local-local
centered factors, holding the path
sites fixed. Their stencils need not
enter the endpoint witness sets.
Thus a contribution without a gain
has only reciprocal raw $Y$ pairs,
no unpaired fermion sites and no such
centered local factor. Other scalar
fermion choices can be retained with
their polynomial absolute envelopes
for this count. In the remaining cases
a mismatched scalar ray gives the
exceptional estimate of Rays §3 in
Measurements, since the reciprocal
pair restrictions cost a polynomial
independent of that ray. On the
other scalar differences use Extra
§4 with the fixed reciprocal pairs
as additional runs. An ordinary
half pair still has its factor $a$.
The resulting errors are bounded by
$C a^{1/10}$ after the small power
losses, as in Measurements. So on
the part still to estimate all
other connectors are fixed straight
or nested ones. Keep the small
gauge fluctuations at fixed sites
with their masks for now.

## 3. Reduction of a reciprocal pair

In each reciprocal pair $v,w$ one has
$|v-w|_\infty\le 10\lceil y^6\rceil$
using the common two-cell lift of
Pairs (2). The possible overcounts
of these pairings have a connected
component of at least three close
sites. Such a component of size $l$
costs at most a polynomial times
$M^{4-2l}$ by freeing one position
and choosing the others within
polynomial distances. Thus it is
safe to sum over all admissible
pairings. The same estimates allow
one to restore these exceptions in
the final paired expressions.

Now use the fixed-site calculation
of Pairs §1. For clarity, first remove
the nonaxial representatives by
unused stretches. Exclude the strips
within $3P+40\lceil y^6\rceil$ of
either cell face, and the indicated
transverse line coincidences with
all other fixed paths. Each excluded
volume is at most $C a(1+y)^C$,
with a polynomial number of choices
for the partner's offset. Each
factor of $a^4$ on a free position
pays that volume count. Use the
fixed-site bound above on the
exceptions. On the remaining paths
the two last runs have length $P$
and a central stretch of the last
or penultimate run can be used.
If the sites differ, spatially
or only in time, the single adjoint
average is zero as in Pairs.
If the sites agree use **one**
Haar variable on the shared stretch.
Its two-index average gives the
relative transport times the
scalar
$$
                    F_{p_i}(v)\cdot F_{p_j}(v)/(3g^2).             \tag{4}
$$
Cancel the common suffix. A last
differing axis other than two gives
a long unused product off a further
strip of the same size, hence zero.
On the surviving connector retain
(4). Apply this successively holding
all other placements fixed. Restore
the strips and excluded sites with
the same costs and the original
nonaxial readings by reverse
replacement on the scalar marginal.

To replace (4) by (1), insert and
subtract (1) **at this site**. The
centered part is a type $C$ observation
of Sites with the product of the
two $a^2$ weights. The active factors
of (2) are still present, even when
the chosen site has become the end
of a scalar summation. They impose
the gap at $v$ and have uniform
test norms. Make the long product
replacements away from each such
stencil, restoring the full site
ranges first. The remaining fixed
centers can be chosen independently
of the sites of (4). The surviving
straight connector is fixed by the
two corners. Thus Count (3) costs
at most $C_\epsilon M^{-2+\epsilon}$
for at least one centered scalar.
Bound any small gauge fluctuations
by their fixed-site envelopes.
No use of a summed covariance is
necessary in this step.

For a fixed perfect pairing $\tau$
of $B$ there remains the product
$C_\tau$ with the original common
mask on **every** vertex of $B$.
Every $\sigma\subseteq\tau$ contributes
this identical expression on identical
matching sites, with sign
$(-1)^{|\sigma|}$. Since $B$ is
nonempty these cancel before an
absolute sum over the positions.
For odd $|B|$ there is no perfect
pairing. One may retain all other
variables, including small gauge
fluctuations, during this cancellation.
This proves the theorem. The
assignment here keeps the original
sites. The finite expansion in
$\sigma$ is a subtraction at those
sites and is not split across the
norm.

The passing of (1) to the plane metric
times the original $\kappa$ and the cell
integral is precisely Pairs §3 after
the site sums on the leading side.
The joint physical comparison and
its scope relative to earlier
prescriptions are in [Agreement](agreement.md).
