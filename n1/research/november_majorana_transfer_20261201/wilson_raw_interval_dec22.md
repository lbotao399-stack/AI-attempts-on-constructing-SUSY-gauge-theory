# Two Wilson clovers with a path going backwards and forwards in time

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
at D02–D04. Human operator Li Botao. OpenAI Codex GPT-6 /root,
22 December 2026 UTC. Base **e77fdbf7f94cf078c2657e5dc89205ca62dc325d**.

## 1. The estimate with the physical divisor

Use the [cube and thermal transfer of critical products §1](wilson_critical_products_dec21.md),
**a71f928510b93ca042d71b72a31e3ead6c82b118**. In particular use
$N^4$, $\beta=4/g^2$ with $\beta/\log N$ in a compact positive
interval, $m\in J\Subset(-1,\infty)$ real, periodic spatial spin,
antiperiodic time and the original signed integral with negative
exponent, charge division and vacuum $Z_1$. The statement uses no
hypothesis on the ratio for two antiperiodic directions.

Take translates by the spatial site $x$ of the scalar
$$
 P_x=\frac{F_{\mu\nu}(u)}g\cdot
       \operatorname{Ad}(U_{u\leftarrow v})\frac{F_{\rho\sigma}(v)}g ,
$$
with the adjoint metric, clovers of
[the original Wilson identity (4)](../stage30_20261124/wilson/ward/current_and_ward.md)
and any path from $v$ to $u$ of **fixed bounded** length.
Translate both sites and the whole path. Allow repetitions.
The two centers, temporal leaves and path lie in an interval of
$s$ consecutive slices of bounded width, with both ends of each
used transition in the interval. Lift its time coordinates.
Use spatial weights $w(x)$ with $\|w\|_1\le C_0$ and
$|w|^{1/2}$ satisfying [local sheets (1)](wilson_local_sheets_dec20.md),
**67b8f29e152ae1f1628d682f2fe934512336972c**, up to a fixed multiple.
Use that condition also for the finitely many translated weights,
with translated spatial partitions.

Use $G_R=B^{1/2}K^{1/2}$ on Gauss singlets with static list $R$,
$B=vF$ the magnetic and Fock weight (here $v$ in $B$ is a scalar),
$K$ the temporal convolution, $T=G_1^\dagger G_1$ in the neutral
sector, $\tau=Z_1^{1/N}$ and $\varrho=T^N/Z_1$. The marked
interval in kinetic centering, including the outside half kernels,
divided by $\tau^s$, is denoted by $M$ for the insertion
$\sum_{x\ {\rm spatial\ sites}} w(x)P_x$. Empty slices in this
interval count in $s$. We prove
$$
                  \boxed{\|M\|_{N/s}\le C .}                       \tag{1}
$$
The subscript denotes the Schatten exponent. Constants may depend
on the length and width bounds and the fixed physical and profile
bounds. In particular (1) takes two powers $1/g$ out of the
crude bounded-link estimate. It is stronger than just convergence
of the thermal mean at a fixed relative displacement.

## 2. Two exterior rows

Write $H_w,Q_w,L$ as in [clover squares §2](wilson_clover_squares_dec20.md),
**0ded78c62d44813eeb5687b1d91d69ae62e5c455**. Include the fixed
translated lists of faces and incident bonds used below. More
explicitly $H_w$ is one plus the sum with weights $|w(x)|$ of
$\beta(1-\operatorname{tr}_{\mathbf2}U_f/2)$ on those spatial faces.
$Q_w$ uses $d(l)=l\log(1+l/\beta)$ on spatial bonds for doubled
electric spins $l$ and $L$ is the product of
$\max(1,(l+1)/(A_0\beta))$ over all bonds, for $A_0$ sufficiently
large. By clover squares (2),
$$
 \|H_w^{i/2}G_R Q_w^{j/2}L^j\|_{2N}\le C\sqrt\tau ,
                         \qquad 0\le i,j\le2.                      \tag{2}
$$
For a larger fixed list use the same convexity proof with the
exponents divided by its size. This holds for the bounded static
lists here. A local adjoint is a summand of two fundamental
pairs on a bond with a singlet at its far end. Fundamental
temporal entries from a plaquette come in pairs on a bond.
Extra repetitions preserve bounded incidence. A projection
onto a summand commutes with the scalar weights. Formula (2)
for the unmarked half includes $i=j=0$.

For a moment keep $x$ as a direct-sum index. An internal half
using (2) on this sum costs at most $C(N^3)^{1/(2N)}\sqrt\tau$.
Do not put this factor on the $2N$ halves of the full circle.
It is used only in the fixed interval. Spatial matrices and
contractions of bounded degree between such sums are block
diagonal with bounded operator norm, with the same $x$ throughout.

Consider the following spatial sum of diagrams, initially without
the factors $\tau^{-s}$. In each diagram two distinct scaled
entries are designated. A magnetic entry is a component of a
spatial leaf divided by $g$, on one slice. An electric entry is
a temporal leaf divided by $g$, on a transition. All other
entries are bounded link polynomials with bounded absolute
coefficient sum, lengths, degrees and number of terms. Keep
the full invariant contractions and the same translations of
the diagram. Suppose one designated entry begins at the
leftmost occupied slice, the other ends at the rightmost
occupied slice, and these slices are distinct. A transition
begins and ends on its two incident slices. No condition is
imposed on the ordering of the other factors between them.
The designated entries alone can be estimated at cost $C$,
with $C\sqrt\tau$ per half in the occupied interval.

Here are the details. At the two ends split $w$ into
$\sqrt{|w|}$ and its product with the phase of $w$, using
zero for that phase at zeros. Multiplication by a magnetic
leaf at the left end belongs to a row from the direct sum
to the common exterior space. Its pointwise squared row norm
is bounded by $C H_w$ since
$|\boldsymbol q|^2\le2(1-q_0)$ for
$U=q_0 1-{\rm i}\boldsymbol q\cdot\boldsymbol\sigma$ in the
Pauli basis. Put $H_w^{1/2}$ on the exterior $G_1^\dagger$
at its spatial end. More explicitly the order there is
$G_1^\dagger H_w^{1/2}$ times the divided row, followed by
the interior direct sum of $G_R$. The other end is the
adjoint column calculation. Spatial endpoint polynomials
have bounded norm even if they include this very same link.

For an electric entry apply [ordered contacts (1)](wilson_spread_contacts_dec19.md),
**c9731e6b114babd0a7968b0387d9e152d688444f**, before the temporal
integration. Choose the derivative at the outside endpoint of
its transition. To change endpoint, conjugate the leaf around
the loop to that corner, using the one temporal edge at the
same spatial site. Keep its adjoint matrix as another static
slot. With $D^i$ the invariant derivative in the direction
$-{\rm i}\sigma_i/2$, left or right in the actual endpoint
frame, the leaf $q^i/(2g)$ on the kernel is the corresponding
signed derivative $d_i/2$ on that kernel, $d_i=D^i/\sqrt\beta$.
At the final endpoint retain the additional minus of skew
adjunction. All extra entries are outside these initial
differentiations, even when they use the very same bond.
Two derivatives on one transition use the identity
$$
     (d_i S)(d_j S)e^S=d_i d_j e^S-(d_i d_j S)e^S,\qquad
     S=\beta\sum_{e\ {\rm spatial\ bonds}}(q_{0,e}-1).               \tag{3}
$$
The last term has bounded coefficient and one fundamental
pair when nonzero. This includes the case of the same face
at its two different endpoints. It can be summed in absolute
spatial weight by (2) with $i=j=0$.

After the temporal integration the remaining derivative
commutes through its kinetic half on its own side. All the
temporal entries on the transition were integrated at once.
At the leftmost slice with the spatial coefficient $A$ the
order, before the singlet restrictions, is
$$
 K^{1/2} B A d_i K^{1/2}
   =d_i K^{1/2} B A K^{1/2}
      -K^{1/2}\big([d_i,B]A+B[d_i,A]\big)K^{1/2}.                  \tag{4}
$$
The derivative in the first term is now on the exterior side.
Retain its color as an extra adjoint on the adjacent inside
copy of $K^{1/2}B^{1/2}$. Indeed under site rotations the
three derivatives transform by the adjoint at that site. The
row contracting those components is an intertwiner. The
input to the row is the direct sum of the corresponding
singlet spaces, and its output is neutral. This placement
follows by inserting the joint projections after contraction
on the unrestricted spaces. Projecting an individual open
color onto neutral states would change (4).

The row with entries $\sqrt{|w(x)|}d_i$ has squared norm
at most $C Q_w L^2$ on each joint electric tuple, by the
Casimir $l(l+2)/(4\beta)$ and
$(l+1)^2/\beta\le C(1+d(l))L^2$ of clover squares §2.
Divide the row by $Q_w^{1/2}L$ on this tuple and put that
factor on the direct sum of $G_R^\dagger$ on its right,
using (2). The scalar factors commute with these derivatives
and respect all the projections. The hit on $A$ in (4)
is a bounded row by finite degree and the bound on $\|w\|_1$.
For $[d_i,B]$ use relative multiplication between the two
factors $B^{1/2}$. The derivative of the magnetic logarithm
is a sum of bounded multiples of incident scaled magnetic
components, and hence has the same $H_w$ row estimate.
The derivative of the Fock weight has relative operator norm
at most $C_J/\sqrt\beta$ by the two-row insertion of
[local pressure (4)](wilson_local_pressure_dec20.md). These
commutators have no remaining derivative. The rightmost
slice uses the adjoint of (4). In particular when both
derivatives in (3) survive the two passes are on different
slices. The product is estimated by Hölder over its $2s$
halves. Finite harmonic sums justify the moves and (2)
gives convergence with the polynomial angular weights, or
one can use the smooth kinetic kernels at each fixed cutoff.
This proves the assertion for separated exterior slices.

If the two designated entries are the left and right
ends of a single occupied slice, both are magnetic. The
spatial sum is bounded pointwise by $C H_w$ by the two
column squares. Use (2) directly on that slice.

## 3. Moving the earlier part of the path

Expand the two clovers as leaves, keeping their adjoint
components. Let $[t_-,t_+]$ be the smallest interval containing
both leaf supports, including both endpoints for a temporal
leaf. Hold the two leaves fixed. If the connecting path lies
in this interval, the preceding argument applies. Indeed the
two supports are integer intervals of length zero or one, so
one can choose two different labels attaining the two ends
of their union. When both endpoints are equal the magnetic
calculation on one slice applies.

Suppose first the path reaches an earlier time $d<t_-$.
Its endpoints are in the leaf interval. Each visit to its
lowest slice is bracketed by a downward and an upward step.
Lift the spatial part of each such visit **one slice** by
replacing a spatial bond by the three sides of the elementary
temporal face going up, across and down. Use successive
replacements in path order. Cancel inverse adjoined steps
when the visit has been lifted. Zero-length visits cancel
outright. This is a telescoping identity, with a term for
the fully lifted path and one error for each actual replacement.
Each error contains one factor
$$
       \operatorname{Ad}(U_f)-1
$$
on a face of the transition $[d,d+1]$, multiplied in the
appropriate order by the other adjoint matrices. This follows
from $A-B=(AB^{-1}-1)B$ for the two transport matrices.
It does not require a small face or a choice of gauge. Repeat
on the fully lifted path until its lower time is at least $t_-$.

For the time-first tree the original path never exceeds $t_+$,
since both branches go monotonically from their common
ancestor to the sites. We first finish this case. In the
adjoint representation, in the orthonormal Pauli coordinates
and with the usual oriented cross product, one has
$$
 (\operatorname{Ad}(U_f)-1)y
    =2 q_0\,\boldsymbol q\times y
       +2\boldsymbol q\times(\boldsymbol q\times y).               \tag{5}
$$
This is the product of the unit quaternion, the pure vector
and the inverse quaternion. Thus every error has a sum of
terms with **one** component $q^i$ of this temporal face
times bounded polynomials. Put $1/(2g)$ on that component
and the compensating $2g$ on the earlier clover leaf, leaving
it unscaled up to its fixed coefficient. Use the new temporal
entry as the left endpoint and the original leaf ending at
$t_+$ as the right endpoint. When either original leaf ends
there, choose just one. Section 2 applies, with the remaining
original leaf, paths and other quaternion entries included in
the bounded coefficients. In particular no norm at a fixed
spatial site for a scaled magnetic field has been assumed.
If only a later excursion is present use the same argument
from the right.

For a path with both excursions, lift the earlier visits
first. On the fully lifted path use the later argument just
given. In each earlier error term whose path still has a
later excursion, lower that excursion by telescoping from
its latest slice, keeping the new left entry fixed.
The fully lowered term still has its original right entry.
Every new difference uses (5) at that later transition,
now transferring the factor $1/(2g)$ from the **remaining**
scaled original leaf. Both original leaves are then bounded
entries. The two new entries occupy the ends of this term.
An earlier error at $d$ used no slice later than $d+1\le t_-$
in its new face factor, and the later error never uses times
below $t_+$. Thus there is no need to commute the two
replacements. The number of terms is bounded at fixed path
length, and every temporal link addition transmits only
adjoint slots or boundedly many neighboring fundamental pairs.

Pad the resulting words to the original $s$ slices with
ordinary neutral halves. The number of terms and the constants
in (2) may depend on the fixed relative path data. The factor
$(N^3)^{s/N}$ from the internal sums is bounded uniformly in
$N$. This proves (1) with the original thermal normalization.

## 4. A centered interval

Write $u_N=\operatorname{Tr}(\varrho^{1-s/N}M)$. Then
$$
 \boxed{\displaystyle
  \left\|\varrho^{(N-2s)/(2N)}
      (M-u_N\varrho^{s/N})\right\|_2^2
       \le C\|w\|_1\|w\|_\infty+o(1).}                              \tag{6}
$$
Indeed this is the reflected adjacent interval calculation
of [clover squares §4](wilson_clover_squares_dec20.md) with
width $s$. It is the thermal reading of two consecutive
intervals in reverse adjoint order, less $|u_N|^2$. At fixed
width the [signed patch theorem (1)](../joint65_20261211/wilson_patch_limit_dec12.md),
**626607a1cbf3dc60934ca61aba658e8ec6a4ce16**, applies directly
to the original two scalar words, also in the reversed interval.
The spatial weight cost for its uniform error is at most
$C(1+\|w\|_1)^2$. All unscaled transports become identity.
In the free calculation, after the mean product is removed,
each term has two cross contractions. Fixing one translate
$x$, each such edge as a function of the other translate has
spatial counting square norm at most $C$. It is a row of the
four-dimensional curl projection restricted to one slice,
with fixed translates and the clover averages. Cauchy–Schwarz
in the other translate gives (6). The same proof applies at
the opposite end. The $o(1)$ is uniform in the stated range,
with fixed relative path bounds. This use of the patch theorem
requires no quantitative error for growing patches.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
