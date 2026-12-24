# Contraction of the full incoming regular interaction

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16, C17. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [components](overlap_occupied_components_dec24.md),
[generated](overlap_occupied_generated_dec24.md) through
**387d15cd84b66b35211ca8586870a3ffbe860228** and
[November (10.20), Lemma 10.8, Lemma 13.1,
(119.5) and (120.5)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).

## 1. Input and estimate

At zero wave take the difference of the two regular
logarithms with and without $E$. Keep the other
data, in particular $K$, identical. For the input
require that each scalar on $n=n_{b(y)}(X)<m_L$,
$m_L=\min\{m\ge1:m^3\ge L\}$, has zero value and
zero Hessian on affine pairs at identity on its
lift. Require that the two-leg coefficient on
these same short patches, summed at identity and
lifted with the thermal signs, has projected
symbol with zero value and zero first derivatives
at the origin as in [cancellation §1](overlap_occupied_cancellation_dec24.md).
These are linear conditions, used also on complex
input lines obeying them. Use the slot norm and
component hypotheses of components §1. The two-leg
sum is invariant under signed translations, meaning
that translation of an endpoint across the time
seam includes its spin sign.

There is a representation of the difference on
the same good domains, allowing the changes of
masks in components §5, of anchored norm at most
$$
             (C_A/L+\varepsilon_{L,h}(x))\,\eta,\qquad
                   \lim_{x\to\infty}\varepsilon_{L,h}(x)=0,          \tag{1}
$$
at each prescribed output exponent $A$. The constant
$C_A$ can be fixed before $L,h$. The total exceptional
hit after the mask changes is still at most
$C_L e^{-c_L S_y^2}$. The same estimates hold in
the complex range (1) of components. In particular
the regular error together with generated (1) fits
$C'_A w(x)/L$ after delay.

By components item 2 the cost outside a principal
singleton is $pg\eta$. In the singleton all incoming
slots open or pair internally, no other change of
occupied state is present, and every gauge window
has empty seed geometry. For each decorated term
the analogue of (13.4) is
$$
 \int d\vartheta\int
     \chi_{\rm int}(Z)\,E_i(V)\,
       \mathcal K_i(V,U)\ dN(0,yC[I_i,I_i]/\beta)(Z).                \tag{2}
$$
Here the integral includes its assigned good
indicator on output, $V$ is the fine field at
$a=\bar a+gZ$, $U$ the coarse field, $\mathcal K_i$
the indicated product of Wick kernels with its
pairing sign, $I_i$ the full Gaussian input list
and $\vartheta$ the tree tags on its windows.
The integration of unused independent choices
gives one. An interior profile is used on every
listed position as in components §3. It is even,
independent of $U$ at fixed $Z$, and its support
is strictly inside the required input good region.
No $H$-dependent output projection is imposed
a second time inside (2). The remaining open
letters are evaluated by $E_H$ on the output ket.

## 2. Costs common to all degrees

Anchor (2) at the parent of the input anchor
except for the aligned sum in §4. Let $d$ be
the number of its input slots and $D$ the total
attached kernel length of components (2).
For an open end at coarse distance $l$ from
the parent of its input site, the open sum
with weight $(1+l)^2$ is at most $C L^{-3/2}$,
at a smaller positive length rate. For the free
lift this is end (8). For the error in curved
transfer §4 insert the two moments at cost
$C L^6$ by (1) there, since the length rate
is $c_0 L^{-3}$ in fine units. Its bound is
then $C\delta L^{186}\le C L^{-14}$. If the
rate available for a stationary row is smaller,
use the following convention in this estimate:
first include the two endpoint moments in the
matrix multiplication. The weight $1+$distance
between parent sites is submultiplicative,
and the stationary graph cap can be made
arbitrarily small in the twice-weighted norm
by the argument of repair §2 at fixed $L$.
Apply the error estimate at the original
rate to terms with no graph. For terms with
a graph use the resolvent identity about
the zero-graph inverse in this twice-weighted
norm, at a common smaller positive exponential
rate. Its constants are finite at fixed $L$
and the change can be made $\le L^{-14}$.
The fine projection on the argument has both
weighted sums bounded independently of $L$
by the individual-lattice estimates. On the
guarded readings the actual independent
projection can use its local extension from
integrand §2; the same estimate holds by its
grouped series. All these bounds are for the
entries before summing their input coefficients.

For the final farthest-slot weight use
$$
     (1+d_{o'}(I'))^2
       \le C(1+d_o(I))^2
                  \prod_{\substack{i\\\mathrm{open\ ends}}}(1+l_i)^2.
$$
Indeed the distance of a projected input site
from $o'$ is at most $1+d_o(I)/L$, and only
the largest additional displacement is needed.
Include this weight in the send estimate.
All contracted sums are bounded by $b_L$ as
in regions §2. Enlarge $h$ after fixing $L$
so $b_L/h^2\le L^{-5}$ in addition to (2)
there. The enlargement (2) of components
and the wave-independent kernel sums now
give, relative to the old weighted coefficient,
$$
    C_A e^{C A n/L}\,(C_A L^{-3/2})^d                                \tag{3}
$$
for the unvaried end and contraction costs.
For exactly two letters both contracted,
use $C_A e^{C A n/L} L^{-5}$ instead. Length
reserves cover fixed stencil enlargements
by delaying $x$; they need no change in the
leading constant.

Here is the derivative justification for (3)
when no short cancellation is used. Evaluate
(2) at fixed $Z$ on the guards. For each
fine direction use (10.30), centered at the
original fine anchor, on its own tested
neighborhood. A first sensitivity in the
old direction unit has bound
$C+C_L(1+b)^C t(1+|Z|)^C$. Higher sensitivities
have just the second bound, with additional
powers of $1+n+d+D$. For the leading term all
six first sensitivities can be used together
without any factor for the number of coordinates,
since an input derivative acts on directions
on the entire array. This is the argument for
(13.5), valid also for an individual entry with
slot indices, using (10.30) back in the original
trivialization. Each derivative hitting a
kernel costs at most $C_L(1+b+n+d+D)^C t$
times a Gaussian polynomial in the differentiated
sums at a smaller length rate. Indeed the
unscaled link derivatives have those sums
and an actual positive variation carries
$t$ times the stated polynomial. The corresponding
open or contracted factor can lose its small
bound, at most six times. At fixed $L,h$ these
losses cost fixed constants. A derivative of
the marginal density at fixed $Z$ contains a
positive derivative of the covariance, hence
the same explicit $t$ by (10.20). Every
Gaussian polynomial so introduced costs
only powers of $1+b+n+d+D$ at fixed $L$.
The absolute marginal loss of components §2
is $e^{\epsilon_L(y)m}$ with $m$ bounded by
components (2). Reserve a fixed extra output
exponent for it. The leading term still has
(3), with a fixed increase of $A$ and $C_A$.
After the old exponent, the spare length
and the per-letter gain, all the errors in
this paragraph cost at most
$C_{L,h}(1+b)^C t\eta$ in anchored norm,
including the $L^4$ preimages of an anchor.

If $n^3\ge L$, the unused old exponent gives
$e^{-p_0 n}$ with $p_0>0$ fixed before $L$.
Thus $L^4 e^{-p_0 n}\le 15!/(p_0^{15}L)$.
This argument includes winding supports and
periodic flat holonomies. For $n^3<L$ the
leading costs after summing anchor preimages
are bounded by $C_A L^{-2}$ for $d\ge4$ and
$C_A/L$ for the contracted two-letter input.
Charge zero modulo four permits only opposite
types when $d=2$. For $d=0$ use (13.13)
directly: the scalar has both required zeros,
its gradient vanishes by color invariance,
and (13.12) applies on its lift. Its bound
per anchor before the preimage count is
$$
           C L^{-5}+C_L(1+b)^C(t+S_y^{-2}).
$$
The symmetric-noise cancellation there holds
also for the even complex marginal. Its absolute
cost on bounded covers tends to one. The
admission of an input scalar of size $\eta$
uses (13.13) for a single coefficient linearly;
the earlier multi-occurrence estimate already
used this allowance in components §5.

## 3. Two open letters on a short patch

The remaining case has $d=2,\ n^3<L$ and
both ends open. Restrict first to $D\le c_L b$
with the fixed small cut of components §3.
The omitted terms have bound
$C_{L,h}(1+b)^C e^{-c'_L b}\eta$ by the
attached lengths and the rough estimate.
The whole protected region fits on the lift.
Use a common axial gauge of $U$ based at $o'$,
fixed at the evaluation point as in §13.1.
For use of (13.6) transport the two
input color slots along fixed paths to $o$,
forming a tensor at $o$, and include the
inverse transports on the adjacent kernels.
Choose these paths when making the principal
and companion split in components §3, with all
their fine input guards, indicator and tree halos
and Gaussian arguments even off $X$. They lie
in the chosen rectangle. They and their inverse
cancel in the exact integrand, so this enlargement
requires only the same remote and tail estimates.
On the transported coefficient the only
remaining fine action is at $o$. Thus one
can evaluate it at the fine gauge of (13.6)
and undo the rotation at $o$ explicitly.
This last matrix and its inverse have distance
$C_L(1+b)^C t$ from identity, with the same
bound for normalized positive derivatives.
The end kernels still use the original slice
and its copied field. This does not require
invariance of the block map under an independent
fine gauge at coarse roots.
Any fixed-dimensional changes of basis on
the two slots have bounded cost. The fine
gauge change on the transported tensor is used only
where the guarded links are unrepaired.

For the transported coefficient let $F_i(u)$
be its expression on $\exp(tu)$ in fine
logarithmic coordinates. Remove the input
slot weights temporarily and let $c_i$ bound
the original two-slot tensor and its tested
derivatives in the same coordinates. The
conversion (13.9) and differentiation of
the transporters give
$\|\partial^j F_i\|\le C c_i$ for $0\le j\le6$
on both paths of (13.8)–(13.9). Every positive
derivative of an added path costs at most
$C_L(1+b)^C t$ there. The identity value
$F_i(0)$ intertwines constant color rotations.
For every constant potential $c$,
$$
                      \partial F_i(0)[c]=0.                         \tag{4}
$$
In fact the infinitesimal site gauge linear
in position vanishing at $o$ has that constant
gradient on the lift, and acts trivially on
the two transported indices at $o$.

Write $T$ for the scaled centered response
of §13.1, with its zeroth, linear and
remaining spatial parts of (13.10).
On the entire evaluation and each first
direction these parts have bounds
$C/L,C/L^2,C/L^3$ respectively in the
input weighted direction norm. Here the
coarse logarithm divided by $t'$ and
each normalized first derivative are bounded
in the anchored coarse norm by (13.6) and
the preceding axial strip estimate.
Consequently $F_i(Tu')-F_i(0)$ costs at
most $C L^{-2}c_i$ in value and through six
derivatives on the deterministic response,
apart from the higher coarse chart variations
$C_L(1+b)^C t c_i$. For the value use (4)
on the first Taylor term and two response
factors on the integral remainder. For the
first derivative subtract $\partial F_i(0)$
and use one response factor on each side
of the second differential. For two through
six derivatives the first sensitivities
already contribute at least two response
factors. No seventh derivative of the
inherited term is required.

For the actual argument use (13.7)–(13.9)
on the interior support. Relative to $T u'$
the input displacement in the weighted
directions is bounded by
$C_L(1+b)^C(t+S_y^{-1}(1+|Z|)^C)$
by integrating (13.7) along the two verified
paths. In values and first derivatives this
costs the same times $c_i$ after Gaussian
moments. For two through six derivatives
apply the preceding bound on first sensitivities
directly at the actual field and include the
higher sensitivity errors of (13.7). Thus
the bound on the difference from $F_i(0)$
is
$$
       \{C L^{-2}+C_L(1+b)^C(t+S_y^{-1})\}\,c_i .
$$
Use the two open end bounds in (3) for this
difference. The term with a derivative on
an end, on the additional paths or on the
density already costs $C_L(1+b)^C t c_i$.
This gives $C_A L^4 L^{-3}L^{-2}\eta$
plus $o_{L,h}(1)\eta$.

It remains to evaluate the transported flat
tensor. Replace its two open kernels by their
flat values in the common gauged coordinates.
At all arguments in these short terms the
gauged coarse and fine link logarithms have
size at most $C_L(1+b)^C t$. The added
transports and the fine gauge of (13.6)
have this same distance from identity.
Using the differentiated kernel sums on the
radial segment gives error
$C_L(1+b)^C t$ relative to the weighted
input, including output derivatives. For
the actual integral of the resulting constant
the interior-profile deficit and its derivatives
cost $C_L(1+b)^C e^{-c_L S_y^2}$ by (12.4)
and (10.20). This is uniform on each short
read list. The remaining tree measure has
mass one. When undoing the axial gauge,
the color intertwiner between output sites
can use any one canonical path on the lift:
two such transports of length $C_L b$
differ by at most $C_L(1+b)^C t'$ by the
strip or plaquette exchanges, also through
six normalized derivatives. This comparison
is made on a common good hull, with the
indicator cost below.

## 4. Alignment without a position loss

Write $Y$ for the displacement from the first
output slot to the second in the lift. The
short input cover gives diameter at most
$(2b(y)+1)m_L$ in fine units. For $D\le c_L b$
the two output slots therefore satisfy
$|Y|_\infty\le b$ for sufficiently large $L,b$,
taking the cut smaller if necessary. All original
output indicators, kernel tests, common gauge
paths, and the fixed remote margins of (2)
fit in a box of radius $C b$ around the first
output slot, with $C$ fixed before $L$.
Use its good indicator for every such flat term.
A root change and the indicator and path
comparisons of §3 are made before cancellation:
for the first use the original weighted slot
cost, the diameter bound and the count of
possible original roots. These cost only
$C_{L,h}(1+b)^C\eta$ in hit for the indicator
differences, which are assigned to flags. The
path error has the extra $t'$ and is regular.
In particular no factor $(1+b)^C$ is put on
the leading aligned sum. For the common
flat transporter between the two slots take
the average over axis orders of the coordinate
path, recording the same support for the
whole tensor. Its value costs a fixed constant
and its derivatives cost $C(1+b)^C t'$ for
the fixed six orders after delay.

At fixed $Y$ in this range complete the
**flat numerical sum** over the two kernel
lists by adding the omitted tail and keeping
its negative on this same indicator, with
this same transporter. The numerical tail
has norm $C_{L,h}(1+b)^C e^{-c'_L b}\eta$.
Indeed for an unconstrained lift, changing
anchor from an input translate to the first
output site amounts to summing over its
offset and the output displacement of its
first end. For an input shape with first
slot at offset $u$ from its anchor, fixing
the first output site at zero leaves one
input anchor $x-u$ per fine site $x$ of the
first slot. Sum $x$ in cells, using the
reverse end sum, and the second endpoint
using the forward sum. If the individual
anchor bounds vary, at a fixed first slot
there are at most $C_L(1+b)^4$ original
anchors on these short lifts. Use this loss
only in the exponentially small tail. Keep
a spare exponential
in $D$ for the tail and the original slot
moment for $u$ and the other slot. These
are the same estimates as (3) with an
allowed fixed-$L$ constant. On the thermal
torus one may complete the sum on the cover:
for the short lists the displayed lift is
unique and all spin signs reduce to the
common endpoint sign. Added winding walks
are included in the tail count. This operation
adds and subtracts **numbers** after evaluation
at identity; no link data have been dropped
from a field-dependent term.

Let $k(z)$ be the resulting incoming
translation kernel of short two-leg terms
at identity in lifted fine displacement $z$.
The whole free sum just constructed for
$|Y|_\infty\le b$ is
$$
  \sum_{\substack{x,z\in\mathbb Z^4\\
                  \mathrm{fine\ sites\ and\ displacements}}}
             E_p(x,0)^\dagger J(z) E_h(x+z,Y),                      \tag{5}
$$
where $J$ is the kernel of $(1-P_M)kP_M$
as in cancellation §1, using $M$ in (5)
for the **incoming** accumulated width.
Indeed the incoming
projections in the two open kernels have
exactly these factors by rectangular (6)–(8).
To bound the weighted row of $k$, average
that row norm over every first fine site.
Signed translation invariance makes the
average equal to the original norm. Take
the triangle inequality inside the average.
Every anchored ordered slot pair occurs once,
and the volume divisor cancels the anchor
count even when individual translated shape
bounds differ. In particular for
$\rho=1/[8(2b(y)+1)]$ after delay,
$$
 h^2\sum_{\substack{z\in\mathbb Z^4\\\mathrm{displacements}}}
         (1+|z|_1)^2 e^{\rho |z|_1}\|k(z)\|\le C\eta
$$
by cancellation §3. Apply cancellation (2)
to (5) **before** restricting the output
absolute sum to $|Y|_\infty\le b$. Its
two vanishing moments are the input conditions,
including the fine band factors. With weight
$(1+|Y|_1)^2$ the bound is $C\eta/(h^2 L)$.
The common box above costs only $C_A$ in
the cover weight. Restoring the two $h$'s,
the single path transporter and its derivatives
now gives $C_A\eta/L$. Axis averages translate
the whole construction, including old and new
masks. This proves the last leading estimate.

The regular errors in (1) can thus use a
finite sum bounded by
$$
 C_{L,h}(1+b)^C
       \{g(1+S_y)^C + S_y^{-1}
                      +e^{-c_L b}+e^{-c_L S_y^2}\}
$$
as coefficient of $\eta$ in addition to
$C_A/L$. Every mask attachment satisfies
components §5 on the full tested supports.
This proves (1) with no fixed accumulation
of a power of the logarithmic radius at
the leading order.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
