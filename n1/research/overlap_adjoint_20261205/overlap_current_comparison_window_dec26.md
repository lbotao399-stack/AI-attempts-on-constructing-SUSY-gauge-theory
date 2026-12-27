# The gauge and projected spin contractions in a finite interval of the increasing schedule

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E09, E11, E12.2, E13.2, D06.2 and D08.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **232d38767ed2b5d65f395c4dae0afffce25257f7**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use Theorem 8.1, §8.2, (8.37), Lemmas
10.5–10.6, (13.7)–(13.9), §16.1 and
the two eliminations in §122.2 with
the indicated hypotheses. The color
metric is $-\operatorname{Tr}(XY)/2$,
with one adjoint Majorana field. No
numerical running coefficient of the
chiral example is imported.

* [Common (1)–(4)](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Integration §§1–3](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Spin history (1)–(7)](overlap_schedule_bands_dec26.md)
  **74bd292239c35addb62e0774ca61a0914f78a452**.
* [Stationary §§1–3](overlap_schedule_stationary_dec26.md)
  **2aed01970a66f66d323d33ed362d1e66aabe5280**.
* [Columns (2)–(7)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Ratio §§3–5](overlap_schedule_ratio_dec26.md)
  **da2614105c391e79be4e5a213805338f0ff91923**.
* [Marks §§2–4](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Gaussian §§2–3, 5](overlap_spin_gaussian_dec25.md)
  **212e71e34a99046ca939b7b14b8947b2d1f4d4d5**.
* [Short distance (4), (12a)–(20)](overlap_short_distance_dec25.md)
  **d15ad761d9ce7ffdf0b246d21c0c47e56441c27b**.
* [Phase (1)–(5)](overlap_current_phase_dec25.md)
  **74ff4c73469dbef9ecc1b11e5e54a8da1c763000**.
* [Eliminations (2)–(4)](overlap_window_step_dec25.md)
  **9e55a3f76dc47e8cf526a6654bcbbbbf7bc9cd5c**.
* [Gauge (1)](overlap_window_gauge_dec25.md)
  **25bba83cdbfe256887b59afe61ea52c6561beb53**.
* [Insertions §§1–2](overlap_division_insertions_dec24.md)
  **580320f6fd4bbbce6466c0472710532b7ed59b82**.
* [Current §§1–2](overlap_gram_current_dec25.md)
  **7ecbab3ee4ef257b869ea60f1e3562b8c0e60005**.
* [Witness (21), (27)](overlap_running_witness_dec25.md)
  **fc25eb5e0e1942bc56f8295f3e91f6762e24fed1**.

## 1. Scales and statement

Use the fitted second integration in
Common at mass zero with the four
antiperiodic spin signs. Take
$$
   K=\lceil\sqrt{\log x_q}\rceil,\qquad
   s_1=q-K,\qquad t=q+2K<N,\qquad
   \varepsilon=a_t/a_q=L^{-2K}.
$$
In this note $s_1$ is the lower end of
the interval. Require $[s_1,t]$ to lie
in a plateau of one index with ratio
$L$ and $q$ large. Such $q$ tend to
infinity by Common §1. For example take
the first level crossing the square
of the initial $x$ of each plateau.
Each increment is bounded by
$C(1+\log\log x_l)^{1/10}$ by Integration
(3). Thus both margins eventually
exceed $2K$, since the plateau lasts
to at least the cube. No assumption on
the absence of a slot-weight ramp is
needed.

Take two regular stencils of Insertions
§2 at $t$, both in the same space of
weight $w=3$ or $7/2$, and use the
columns of this start to lift unit
reading vectors at $q$ by Columns (7).
Use smooth bounded profiles
$f((x-z)/a_q)$ and $g((x-z)/a_q)$
with supports in the rescaled unit
ball at fixed positive rescaled separation.
The labels are centered as in Insertions
(2). Keep the actual integration and
kernels. Use $\widetilde w_{\{1,2\}}$
for the field-order sum of the extracted
joint scalars from $t$ to zero and
$\widetilde A_l$ for the propagated
nonscalar coefficients on either
singleton or the pair.

Write $n,k$ for the numbers of curvatures
and spinors **per label**, respectively
$(0,2)$ or $(1,1)$, and put
$\widehat S_q=t_q\sqrt{\beta_q}$ with
the actual real running coupling at $q$.
Use $\Phi$ of Short distance (4) with
the placement and sign of Phase §1.
With $p_q=\exp(C(1+\log\log x_q)^3)$
we prove
$$
 \left|(\widehat S_q^n h_q^k)^2
             \widetilde w_{\{1,2\}}
          -\langle\Phi_1(f)\Phi_2(g)\rangle_0\right|
       \le p_q\left(L^{-29K/10}+\varepsilon\right)
                    +p_q^{C K} x_q^{-1/2}.                         \tag{1}
$$
The constant of $p_q$ may increase
finitely often. We use the following
input bounds, with the sum norm over
roots and the regular and exceptional
pieces included:
$$
 \max_I |\widetilde A_{s_1}(I)|_1+
 \sum_{\substack{0\le l<s_1\\\mathrm{steps}}}
          |\widetilde W_l(\{1,2\})|_1
                        \le p_q L^{-29K/10}.                       \tag{2}
$$
Here $I$ ranges over the three nonempty
subsets and $\widetilde W_l$ is the step
scalar. The proof below is local to
the interval apart from (2). Its errors
are uniform in period, depth and spin
frame. All fixed-order constants used
on this interval can be included in
Integration (3)–(4). In particular
$x_l/x_q$ is between $1/2$ and $2$,
$|\beta_{l+1}-\beta_q|\le K p_q$
by Integration (5) and Stationary (1),
and $d/a_{s_1}$ exceeds every fixed
power of $x_q$ at the periods $d\ge3$.
For the last assertion use
$\log(a_0/a_q)=3\pi^2(x_q-x)/11$
and $K\log L=o(x_q)$.

## 2. One step retaining the gauge fluctuation

Use the forms, axial slots, strips and
cover comparison of Short distance
(12a)–(14c) with Phase §§2–3. Here
we verify their use with the whole
increasing history. Use the largest
derivative and moment orders of the
current index on the interval. In
particular no step is tested against
a future, unbounded order. In the
flat substitution of Short distance (13)
the fine curl in the normalized link
logarithm at $l+1$ becomes
$$
  \frac{t_l}{t_{l+1}}\,d_1\mathsf A_l u'
            +\frac{1}{t_{l+1}\sqrt{\beta_q}}\,d_1 Z ,               \tag{3}
$$
where $u'$ is the output logarithm
in units $t_l$, $\mathsf A_l$ the
stationary linear lift and $Z$ has the
unit-scale fixed-output covariance of
Eliminations (3). Use the actual two
flat open ends and the **projected**
contraction of Phase (2) for spin.
Connected terms of the logarithm are
chains with two free ends, or cycles
with no free ends. Indeed every
incoming quadratic vertex has two
half-edges. A one-vertex loop is a
singleton scalar and cannot join
another vertex. The two families of
Gaussian variables have no mixed
contraction. A sign is always the sign
of the source permutation in this
connected expansion.

The following details are needed for
the error in the full norms.

1. Use one small exponential rate
   $\kappa$ on the interval, retaining
   the largest distance to a projected
   original label as well as both slot
   distances. The row rates for (3) use
   the gap at fixed output and the
   exponential bounds in Theorem 8.1.
   The spin rates use Spin history
   §§3–4 and Stationary §2 with recovery.
   Their minimum and the neighboring
   rates can be decreased once before
   delay. Phase (4) costs at most $6/L$
   of the incoming rate and three times
   the cost for each attached row.
   Taking $6/L\le1/2$ and $3\kappa$
   below half the attached rate leaves
   enough for every polynomial from
   the strips and from the moment
   orders. In particular the product
   of input absolute sums over roots
   suffices. At a cycle the final row
   can be bounded by its absolute row
   sum. A convex choice among incident
   roots gives the same estimate, since
   that path bound starts at any one
   such root. Hence (13a) there costs
   at most $p_q$ per step.
2. In the cover sums restrict total
   displacements and attached lengths
   to $c'_j b_l$ with $c'_j>0$ sufficiently
   small at fixed ratio. Only on that
   common lift realize the forms as in
   Phase §3 by transports and good
   indicators on the finite torus. A
   change to another period costs the
   tail already excluded. The discarded
   model part costs at most
   $p_q e^{-c''_j b_l}$ by the spare
   rates. This applies also when cuts
   use total path length with nearby
   endpoints. Each reciprocal rate
   here can be included before delay.
   With $b_l=\lceil(\log x_l)^2\rceil$
   this error is below $x_q^{-1}$ after
   multiplying by $p_q^{C K}$. On the
   retained box move all indicators by
   the two identities in Phase §3
   before collecting scalars. Differences
   use the compulsory flag bound of
   Marks §§2–3. In particular one does
   not replace the value of a masked
   scalar by its value on a larger
   box without the complementary term.

3. Additional unmarked occurrences,
   changes of fitted wave, exceptional
   labels and their companions use
   the independent increases of marked
   and unmarked weights in Marks §3
   and Integration §2. Undo one increase
   on an unmarked occurrence to gain
   $p_q x_q^{-1/2}$. For mask and
   profile errors use $p_q e^{-c'_j S_l^2}$
   with the current Gaussian moment
   orders. These estimates hold for an
   extracted scalar too. With only
   principal vertices left, the first
   and mixed second coefficients of
   the logarithm are the mean and
   covariance on the common Gaussian
   lists, including the spin kernels
   and the shared tags. This follows
   by subtracting the product of the
   means with the source signs.
4. On this list keep first the **linear**
   part of the noise in (3). Merely
   estimating it by the second summand
   in Marks (4) would give only a power
   of $S_l^{-1}$. In the chart (13.7)
   the affine noise is
   $\beta_{l+1}^{-1/2}Z$. In the
   unscaled chart each normalized
   variation of the slow arguments
   has a factor $t_l$ and the arguments
   themselves cost
   $p_q t_{l+1}(1+|Z|)$ including the
   stationary mean, since
   $t_l/t_{l+1}\le2$ and
   $1/\sqrt{\beta_{l+1}}\le C t_{l+1}$.
   For the mean use its stationary
   derivative at identity by Phase (3).
   The difference from that derivative
   applied to the argument has two
   such factors by the second variation
   of the smooth local mean. The
   exponential chart, clover logarithm,
   commutators, tree changes on a curl
   and transports after their linear
   term have the same bound, or a
   factor $p_q t_{l+1}$ multiplying a
   slot. Dividing the curl by $t_{l+1}$
   leaves $p_q t_{l+1}(1+|Z|)^C$.
   For derivatives, at order one one
   factor is a variation and the other
   an argument, and at orders at least
   two there are either two variations
   or the higher derivative of the
   chart with these factors. These
   uses of the smooth local rows are
   those of Gaussian §§2, 5, Marks §4
   and Short distance (14). The
   comparison with the unguarded mean
   has in addition the exponential
   guard tail in item 2. Use the
   actual allowed argument before
   removing the Gaussian profiles.
5. For the covariance use Phase (3)
   with the marginal of the **whole**
   Gram matrix, including crossing rows.
   The restricted entries of the
   inverse of the full precision
   change by $p_q e^{-c'_j b_l}$ on
   undoing the row cuts. Indeed the
   two absolute sums on either side
   of the inverse difference are
   bounded by exponential row sums
   of the gapped inverse. At the
   actual good arguments use (10.20)
   and the first variation from the
   identity germ at fixed mask, costing
   $p_q t_l$. Positive normalized
   derivatives through the current
   order cost the same by Gaussian
   §2 and the local row bounds.
   In scaled units the prefactor
   $1/(\beta_{l+1}t_{l+1}^2)$ is
   bounded. Replacing $\beta_{l+1}$
   by $\beta_q$ has relative cost
   at most $Kp_q/x_q$. For separated
   lists the actual cross covariance
   vanishes on disjoint windows and
   the missing full row has the length
   gain of item 2. On short reads the
   curved spin ends and contractions
   differ from the flat ones by
   $p_q t_l$ by Spin history §4 and
   Marks §4. This includes the
   variation of their transports.
6. At identity the full curl law with
   the minimizing predictor is independent
   of the gauge fixing trees by the
   root-fixed gradient change of
   Short distance (14c) and Phase §2.
   This change is applied before a
   momentum cut. The full spin kernels
   are also independent of the tags.
   Thus for the covariance of two
   conditional means over tags one
   may first subtract each full mean.
   Each remaining error has the preceding
   bounds on intersecting windows, with
   at most $p_q$ possible placements
   relative to one hit. The disjoint
   windows have independent choices.
   For all full chains missing because
   of the window rule use the spare
   rate of item 1 along a joining row
   or at an input length as in item 2.

Consequently the cost of a step in total
norm on a specified partition into inputs
is bounded by $p_q$ times the product
of input norms, for both the model and
the full calculation. On model inputs
the difference after realization is
bounded by the same product times
$p_q x_q^{-1/2}$. An incoming error
uses the first estimate. The constants
from Gaussian moments, derivative
orders, masks and inverse rates are
among the finite fixed-ratio choices
at the active index in Integration
(3)–(4). To use this assertion for
Gaussian moments of a polynomial of
order depending on the index, include
its moment constant and the degree
of its polynomial in $1+b_l$ in the
delay. This gives a common $p_q$ for
a **single** step. The total loss
over the interval is estimated next.

## 3. The scale factors at the start

For a single normalized column on a
constant profile, the flat reading of
the average over the children in
Columns (4) multiplies the input
reading by
$$
   L^{-w}(t_l/t_{l+1})^n(h_l/h_{l+1})^k .                            \tag{4}
$$
Indeed on a constant curl the lift
has factor $L^{-2}$ by Theorem 8.1,
since the principal potential is
linear, the nonprincipal aliases
vanish to order at least two and
a constant potential has zero curl.
On each constant spin test the
factor is $L^{-3/2}$ by Spin history
(2),(7) at zero and the projection
there. The weights are those in the
two readings. No internal contraction
of a quadratic form can contribute
to this reading.

Here one may use one root and the
supremum form norm on its descendants
for the average, instead of summing
over the torus. The same estimates of
§2 hold for one input, paying even
the full $L^4$ in $p_q$. Start with
the regular stencil and its quadratic
part at $t$, at cost at most $p_q$
and discrepancy $p_q x_q^{-1/2}$ by
the clover expansion in item 4. Track
a model and the discrepancy for the
normalized column. At each step use
the **actual** inverse of the matrix
in Columns (4) on both, of norm at
most $p_q$ by Columns (5). The bound
for both costs is multiplied by at
most $p_q$, and the discrepancy has
the additional forcing $p_q x_q^{-1/2}$
times the model cost. For a reading
use the retained jets of Phase §3,
with the omitted model tail of item 2.
The actual input reading is the
identity. Thus through the interval
the scaled one-step matrix $L^w
\widetilde M_l^{(w;w,0)}$ differs
from the last two factors in (4)
by at most $p_q^{C K}x_q^{-1/2}$.

Use the inverse difference identity
on each factor of Columns (7), with
the intervening factors kept in their
order. With at most $2K$ factors of
size at most $p_q$ the error retains
the bound $p_q^{C K}x_q^{-1/2}$.
Multiplying by $\widehat S_q^n h_q^k$,
the leading coefficient at $t$ in
front of the **unweighted** stencil is
$$
 \begin{aligned}
 \widehat S_q^n h_q^k
       \varepsilon^{4-w}(t_t/t_q)^n
            (h_t/h_q)^k\,t_t^{-n}h_t^{-k}
             &=\varepsilon^{4-w}\beta_q^{n/2}.                     \tag{5}
 \end{aligned}
$$
Thus $h_t$ cancels even if it differs
from $h_q$. The conversion is only
for evaluating the test vectors.
The original coupling in Insertions
(1) and the physical fit are unchanged.

## 4. Two evaluations of the flat forms

For a fixed step the normalized
Gaussian calculation of Eliminations
(2)–(4) applies on a common folded cut
in direction three. It uses the rooted
gradient identity and one fixed choice of
tree. The transverse inverse obtained
by integrating the coarse variables and
the root potentials is precisely Gauge
(1) on curls. Integrating the fine
variables first instead gives the coarse
classical Hessian by Theorem 8.1 and
the independent fluctuation in (3).
The symbol on curls is bounded. Removing
the cut thus proves composition at
each step without a uniform estimate
on a gauge potential at the cut. The
covariance for $t_l d_1u'$ uses the
common factor $\beta_q^{-1}$.

For spin use Phase (1)–(2) with
$P=P_{l+1,N}$ and with the output
projection $P_{l,N}$ of Spin history
(2). For example with $X$ the graph
over plus spin, put $M=\binom{1}{X}P_+$
where $P_+$ returns the plus coordinates.
Then
$$
       PM=M,\qquad MP=P,\qquad P M(1-P)=M-P.
$$
With a regular start use this last
contraction even at $t$. The two ends
already have the projected ranges.
The finite exterior calculation in
Phase (2), applied to every pair with
its original order, therefore gives
composition. The cover limit can be
taken from finite antiperiodic meshes,
using the integrable $C_j/|p|$ near
zero and the shell bound of Ratio §2.
The logarithm of the two-label coefficient
then gives exactly Short distance (16).

At the start the total norms cost at
most $p_q^{C K}$ since at most
$C\varepsilon^{-4}$ sites contribute.
There are at most two blocks per level.
Expansion over $3K$ steps in §2 thus
costs $p_q^{C K}$ in total, and in any
difference at least one factor has
the gain $x_q^{-1/2}$, including the
error in (5). At the lower end the
remaining terms of (16) are a single
joint form or two singleton forms
in the free cumulant. The unscaled
site contractions are bounded by
$p_q$ times the strip lengths for
axial coordinates, by the bounded curl
symbol and the spin integral just used.
By Phase (5) each weighted coefficient
sum needed there is bounded by
$$
 p_q|\widetilde A_{s_1}(I)|_1
   +p_q^{C K}(x_q^{-1/2}+e^{-c'_j b_{s_1}}).
$$
Indeed one recovers just the short
coefficients from the constant two-slot
value, first variation of a one-slot
coefficient or second Taylor coefficient
in independent non-tree links. The
formal slots precede projection. The
number of pairs of directions and the
strip factors on the retained box
are polynomial in $1+b_{s_1}$. No
recovery of windings from the torus is
needed. By (2) the lower end and the
omitted steps have total cost at most
$p_q L^{-29K/10}+p_q^{C K}x_q^{-1/2}$,
including the factors on the left of
(1). This leaves only a connected
flat pairing at $t$ with (5).

## 5. Position kernels

Restore the components of Insertions
§1. Each cross contraction of two
curvatures at the start with the
factors in (5) uses the covariance
of $d_1$ applied on both sides of
Gauge (1), with the clover averages.
The color metric on these generators
is $\delta_{ij}/4$. Its inverse gives
four. Theorem 8.1 gives $H(0)=1$,
analytic strip bounds and ellipticity.
Thus near zero the symbol is the
Maxwell curl symbol of Short distance
(4) plus a remainder with derivatives
of order $m\le6$ bounded by
$C'_j |p|^{1-m}$. In fact the precision
equals $|p|^2 1$ up to an analytic
remainder vanishing to order three.
Its inverse differs by at most
$C'_j/|p|$ from $|p|^{-2}1$, with
one inverse power lost per derivative
by the inverse derivative identity.
Both curl factors vanish to order
one and each clover multiplier has
the same value on constant curls.
Away from zero all necessary
derivatives are bounded at this index.

For opposite spin slots the graph
has principal part $-2\mathrm i
\slashed p/|p|^2$ up to the specified
plus rotation. The removed block
$P_{-+}$ is analytic by Spin history
(6). The remainder has derivatives
through order five bounded by
$C'_j |p|^{-m}$ by Ratio §5 for the
whole filter history. In particular
the other chirality and the order
of the spin pair are determined
by the antisymmetry and Phase §1.
At distance $R\ge1$, on a dyadic
shell of radius $r$ the two errors
in position space are bounded by
$$
 C'_j r^5(1+rR)^{-6},\qquad
 C'_j r^4(1+rR)^{-5}.
$$
This follows by integration by parts
in a coordinate of displacement at
least $R/2$. Summing separately for
$rR\le1$ and $rR>1$ gives
$C'_j R^{-5}$ and $C'_j R^{-4}$.
For the continuation of the principal
homogeneous transform outside the
cutoff ball use respectively six and
five derivatives, integrable at infinity.

Only contractions between the two
supports remain. For $R\ge c/\varepsilon$
the errors therefore gain one $\varepsilon$
after restoration of the field dimensions.
The two site factors $\varepsilon^4$
in (5) give the Riemann sum on the
rescaled profiles. Its error is at most
$C\varepsilon$ uniformly in the common
translation by the bounded derivatives
away from the diagonal. This proves (1).
The right side tends to zero because
$K(1+\log\log x_q)^3/\log x_q$ tends
to zero and
$(1+\log\log x_q)^3/K$ tends to zero.
No convergence of the interaction to
a Gaussian at a fixed physical distance
is claimed.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
