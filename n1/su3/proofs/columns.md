# Rooted insertions in the fitted octet integral

OpenAI Codex, 2027-01-01. C16 mass comparison and the low channels
of C17. We use [the marked support estimate](../../research/overlap_adjoint_20261205/overlap_division_local_dec24.md),
[linear scaling](../../research/overlap_adjoint_20261205/overlap_division_linear_dec24.md)
and [the cell average](../../research/overlap_adjoint_20261205/overlap_division_inverse_dec24.md).
All maps below use the actual integral of [components](components.md)
on [trajectory](trajectory.md), including the fixed complex shifts
in a smaller target disk. The column and reference projection are
evaluated in the same frame of [repair §3](repair.md).

## 1. Reading spaces

At one root $o$ allow an increment $G$ in the regular exponent
and exceptional packing entries. The root belongs to every support.
Use the sum of their [startup §1](startup.md) costs with this root
and input cover exponent one. Keep the given branch, complete flags
and all slots. A short regular scalar has zero value at identity.
Make the increment linear with one square-zero parameter, of odd
parity for odd letters, placed on the left. Read the increment
after one step at the parent root with the unmarked parameters
unchanged. Subtract every short regular scalar value at identity
by the exact equality for masks in kinetic §3 and retain its
support and value in a separate scalar $v_s$. Call the remaining
map $T_s$. An input scalar already taken out of the integral
passes outside unchanged.

Lift short terms about $o$ with their spin signs. At zero momentum
use the spin coordinates of $X$ in [occupied §1](occupied.md)
on the open letters, thus the $J$ rotation on plus creations,
ordinary minus holes. On two-slot terms at flat links take the
alternating constant tests in these coordinates, times $h^2$.
On one-slot terms take the constant test times $h$ on the first
directional derivative at identity for
\[
             t_s\, (z-o)^\rho B_{\rho\mu}/2
\]
on the bond from $z$ in direction $\mu$, with $B$ an arbitrary
constant Lie-valued two-form and $t_s=\tau(y_s)$. In both cases
sum at the specified root. For the colour pairing read the
coefficient on one matching octet colour. These maps $P_3$ and
$P_{7/2}$ are bounded uniformly by the anchored norm. Indeed a
constant one-slot value is zero by colour. Its derivative kills
gradients since the endpoint gauge actions multiply that zero.
The curl thus determines its affine response. Each two-index
octet intertwiner is scalar by simplicity of the complexified Lie
algebra. In particular the additional SU(3) symmetric trilinear
invariant cannot enter either constant pairing. The dimensions
are $6$ and $24$. Four pairs have charge zero, the two same-type
pairs have distinct charges $2,-2$ modulo six. The one-slot
charges are $1,-1$. An odd charge three has no one-slot projection.

The corresponding compact representatives are the contracted pair
at $o$ divided by $h^2$, and the slot times the corresponding
clover of [ward §1](ward.md) divided by $h t_s$, with the stencil
good test. Use components in the basis $T_a=-it^a$ on both the
clover and the curl. Their readings are the unit vectors since
the four oriented leaves give the stated curl under differentiation
and the traceless projection fixes it. The clover and its tested
derivatives cost $C t_s$ there. At the bare level take the
unmasked clover and the literal $X$ on the left of the state.
Their input costs below mean the bounded stencil costs on the
regular part and their prescribed readings. The remainder of a
bare clover meets a packing flag and costs $C/(h t_N)$ times
that entry. Assign the first such flag by averaging the admissible
orders and merge any other touched entries. Startup §2 pays
each fixed power of $1/t_N$ per flag. In products of these
stencils at most 32 raw slots survive at a site and a failed
face affects a fixed number of roots. This bounds the necessary
power even with many labels.

## 2. A prescribed child

With $w=3$ for even and $7/2$ for odd, put $H_3=1$ and
$H_{7/2}=t'/t$. For each fixed output exponent $A>2$ one has
\[
\begin{aligned}
 \|T_sG\|_A+|v_s(G)|_A
   &\le C_A L^{-w}(\|P_wG\|+L^{-1}\|G\|),\\
 \|P_wT_sG-L^{-w}H_wP_wG\|&\le C_A L^{-w-1}\|G\| .                 \tag{1}
\end{aligned}
\]
Use the sum of the scalar costs before discarding their supports.
The constant precedes $L,h$. Here are the details of the reduction
and the extra power for a zero reading.

The square-zero coefficient is linear on one common list of
placements chosen by support and root before inspecting coefficients.
At a bare insertion use a separate first list of raw $X$ letters
before both lists of changes §3. They anticommute and equal raw
slots vanish. The distinguished odd source passes other slots by
the exterior sign. The whole labelled factor has even parity.
A send specifies the recipient list and signed coordinate including
spin and colour. With three lists the absolute send bound increases
by a fixed factor, absorbed by choosing $h$ large enough for the
relative contracted price $\le L^{-8}$. The calculation for a raw
open end uses its projection through the rectangular transfer.
No projection is inserted on a raw contracted pair.

For each support of cover $n$, slot count $d$ and total decoration
length $k$, the projected cover including the parent costs
$C(1+n/L)+C d+C_L k/b$. Pay its fixed exponents by $n/8$,
the open and send prices and the spare length rate, respectively,
after delay. The weight of a change of anchor costs at most
$(1+D)^{14}$ for displacement $D$ by the six directions and slot
moment. Use spare exponents on covers, slots and paths so that
only powers of $1+b$ remain. A hit conversion sums possible roots
within distance $(2b_y+1)n$ for a base hit, or the spare exponential
back to the base for a path hit. This costs $C_L(1+b)^C$.
At a specified occurrence use its full sum once. Choosing its
vertex in a connected sum replaces $1/(k+1)!$ by $1/k!$.
The two tree sums of components §5 now apply with that vertex
fixed. More explicitly rescale its input norm to
$\epsilon_*$, a sufficiently small reciprocal polynomial of
$1+b+S_y$, and the unmarked small weights to the same hit threshold
after their conversions. Undo the first multiplier and a second
one if there is another small activity. Nonprincipal terms cost
$p g\|G\|$ with $p\le C_{L,h,A}(1+b+S_y)^C$.
A packing increment still requires its actual seed by incidence.
On the whole repair bank inspect raw and repaired links, both
trees, the clip and all negative decisions. A changed non-tree
link alone can change a path. A difference requires a failed face
in these dependencies by repair §4, so the compulsory product
estimate of components §§3–4 pays for the comparison, without a
new smallness assumption on $G$. Reserve the exponential once
per actual seed group or selected long-tail group. This supplies
the second small factor in those terms. The fitted wave change
is $O(pg)$ by the smaller-disk derivative bound in kinetic §2.
With fixed $L,h$ make these errors below $L^{-10}\|G\|$.
Every hard argument is held as in components §4.

For the principal regular singleton use [inherited §§1–3](inherited.md)
before counting anchor preimages. The $d$ open-slot cost is
$(C_A L^{-3/2})^d$, a contracted pair costs $C_A L^{-8}$,
and differentiated kernel errors tend to zero after delay.
Degree at least three in odd parity or four in even thus gives
the second power in (1). On long input $n^3\ge L$ a spare
$e^{-c n}$ suffices even at degree zero. On the short remainder
align masks on the ball of radius $Cb$ at the parent, keeping the
negative tail after numerical completion. The mask correction has
the actual failed predicate and polynomial hit before attachment.
Attached lengths above $c_L b$ have cost $p e^{-c_L' b}$.
The aligned terms are on a common chart before taking absolute
values. Transport their input colours to the assigned root.
The errors from paths and moving to the flat end cost
$C_{L,h}(1+b)^C t$ through order six.

For clarity the field power count in that chart works also for
root-dependent coefficients. In normalized logarithmic directions
the stationary extension and its first variation have constant,
linear and residual parts of orders $L^{-1},L^{-2},L^{-3}$ as
in inherited §2. On Gaussian coordinates bounded by $(1+b)^J$
on the short patch the extra terms are bounded by
$C_{L,h}(1+b)^C(t+S_y^{-1})$ for fixed $J$ by (13.7)–(13.10)
of the pinned pure estimates. Higher variations have only these
errors. Outside this event use the Gaussian moments with the
same polynomial support count. The radial segment remains regular
by the curl margin in inherited §2. In a derivative at zero a
constant or curl-free affine argument costs only the small error.
Indeed differentiate the gauge identity with site potential
vanishing at the root and realizing that gradient. With the
potential scaled by $t$, each derivative of its vector field in
normalized logarithms has an extra $t$ by the product expansion.
The unscaled potential on the patch is bounded by a polynomial
in $1+b$ at fixed $L$. Apply this identity through five further
derivatives. Expand remaining terms only up to six arguments,
using the integral remainder with six, already of order $L^{-6}$.

Thus a scalar with zero value and zero colour gradient costs
$C L^{-4}$ including its newly extracted value. On two slots
all except the flat value cost $C L^{-2}$ before the ends.
On one slot only the linear curl can have order $L^{-2}$,
all other terms cost $C L^{-3}$. Its curl on a coarse constant
curl is $L^{-2}t'/t$ times that curl. Indeed the principal
alias of the stationary extension has value $L^{-1}$, and
the affine displacement contributes $L^{-1}$. Differentiating
the multiplier gives a constant and other aliases vanish to
order at least two by the gauge smoothing power in stationary §2.
These bounds use the curl relative to the common root.

Lastly the flat end row with zero or one fine difference has
exponential coarse sum at most $C L^{-3/2-j}$ for $j=0,1$ by
[bands §2](bands.md) with four boxes. Its constant output test
is exactly $L^{-3/2}$ times the band inclusion. At zero only
the principal alias remains, with $t_0=L^{-1/2}$, its inverse
in the projected end and the cell factor $L^{-2}$.
Preproject the coefficient slots by the dual flat band maps.
These leave the ends unchanged and have uniform second moments.
For $k=1,2$ ends move their fine positions to the assigned root.
For maximum displacement $D\le L$ telescope with the difference
bound. For $D>L$ use both separate bounds with the parent moment
$C(1+D/L)^2$. The cost is at most
$C L^{-3k/2-1}(1+D)^2$. At the common position the preprojected
sum acts exactly on the constant spin space, so a zero reading
kills it, including on equal-type alternating tensors. The
constant test at output gives the second line of (1).
For nonzero readings split off the compact representatives of
§1. This proves the first line. All numerical completions use
the signs of the short lift and their exact negative tails,
so the calculation does not require a spin zero mode.

## 3. Inverting the average

Take $U_N^u$ to be the raw representatives of §1, changing the sign
of both the hole-pair column and its reading. Use at all levels
the corresponding signed basis. For each parent $o$ set
\[
 B_s^o=L^{-4}\sum_{u\mapsto o} T_s U_{s+1}^u,\qquad
 M_s=P_w B_s^o,\qquad U_s^o=B_s^o M_s^{-1}.                         \tag{2}
\]
Move an odd input orientation along the edge of the label tree
with its AP transition. Both occurrences cancel on pairs. Each
root has the full offset set and all shared predicates and
placements commute with translating a cell, including across the
four seams. Thus $M_s$ is independent of $o$. No equality for
individual offsets is used.

Suppose $\|U_{s+1}^u\|_A\le K$ and $P_w U_{s+1}^u=1$. Then
$\|L^wM_s-H_w\|\le C_A K/L$ and
$\|L^w B_s^o\|_A\le C_A(1+K/L)$ by (1). Choose $K>8 C_A$ also
above the raw cost, then $L\ge K$ so the error is at most $1/4$,
then delay so $3/4\le H_w\le5/4$. This proves by induction
\[
 P_wU_s^o=1,\qquad\|U_s^o\|_A\le K,\qquad
 \|L^w M_s\|\le2,\qquad\|M_s^{-1}\|\le2L^w\le L^{w+1/100}.
\]
All maps are holomorphic on the smaller target disk by (1),
the common normally convergent lists and finite inversion.
The normalized columns include the exceptional part.
Write $C_{t,s}=M_{t-1}^{-1}\cdots M_s^{-1}$ with $C_{s,s}=1$.
A constant root density $v$ at level zero thus uses coefficient
$a_s^4 C_{s,0}v$ at a single preimage. The sum at the parent
has exactly the desired column by (2), with extracted scalars
kept separately. In particular the physical current
$a_N^{1/2} f (F_p/g_0)\lambda_\alpha$ uses orientation
\[
 L^{-7N/2}\frac{t_0 g_0}{t_N g_*} C_{N,0}v,\qquad
 g_*=\sqrt{6/x_*},\qquad g_0=\sqrt{6/\beta_{\rm bare}} .
\]
Multiplication by $a_N^{1/2} h t_N/g_0$ gives
$a_N^4 C_{N,0}a_0^{-7/2}h t_0 v/g_*$. This fixes only the
constant profile normalization on a lift.

On the zero-reading subspace the operation $T_s-U_s^o P_w T_s$,
the removed reading and the extracted scalar together cost
at most $L^{-w-1+1/100}$ by (1) after increasing $L$.
Transport that complement $k$ steps, removing readings on each
step. Pulling the $k$th removed reading back to the initial
level by (2) costs in the **sum** over preimages at most
$K L^{-98k/100}$ times the initial norm. Sum geometrically.
At every pullback subtract its own forward scalar if matching
the full observable. This control is linear. Products require
a separate connected sum.
