# Joint bounds, limits and completed rows

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e32dbea65a30f50886f46bf3072b7adeb596136d).

## 1. Comparison before the graph limit

Use the hypotheses of [Chain §1](chain.md). The estimates
below are for each fixed degree, smooth order, finite list
of field weights and chosen compact test box. All sublists
and their relabelings can use the same onset. Start with
tensor tests and the full coefficient norm, before pairing
with a Borel test on the common graph. Include the row norms
of [Schedule §5](../overlap_adjoint_20261205/overlap_joint_schedule_limits_dec26.md).
For unit inputs suppress the dependence on the box, order
and measured list.

Let $M=a_0/a_N$, $s$ fixed below $q<t-1$. In the two
continuing expressions of [Conditional §1](conditional.md)
use the finite measured factor of
[Sewing (2)](../overlap_adjoint_20261205/overlap_joint_schedule_sewing_dec26.md).
The **comparison errors** up to the physical batch and
the stated discrete measure are bounded by the following
quantities after enlarging constants.
$$
 \begin{aligned}
 e_{q,t,N}&=
 C_{q,t,d,I}\left(e^{-c y^{1/40}}+M^{-1/40}+y^{-1/60}\right)
      +C_{q,s,d,I}(a_{t-1}/a_s)^{1/20},\\
 e_q&=C_{s,d,I}(a_q/a_0)^{1/8}.                                  \tag{1}
 \end{aligned}
$$
Use the second line for the event error **in the
limiting physical product** at fixed $d$. Keep separately
the convergence of the chosen finite physical list and
its projections. No rate of convergence for those
quantities is used.

Indeed the $U_*$ comparison in
[Calibration (8)–(9)](../overlap_adjoint_20261205/overlap_completed_calibration_dec28.md)
costs the first line with $1/20$ in the first spacing
term. The current uses
[Ward limits (5), (7), (9)–(10)](../overlap_adjoint_20261205/overlap_local_ward_limits_dec28.md),
where $1/40$ suffices throughout. This comparison includes
the change of measured factors at the intervening widths
**after** the bounded physical comparison. Consumed groups
and unvaried products use Sewing (2). The same estimate
pays the two differences in Conditional (4) by
[Observations (6)](observations.md), with $s,d,t$
fixed at the cutoff comparison. The powers there are
applied to the full differences, inclusive of output
terms. Taking the physical batch limit and deleting its
events gives $e_q$ by Ward limits §5. A fixed number of
factors bounded on the selected tail, including $q_N^{-1}$
and $Z_N/\beta_*$, increases only the constants. In
particular the size of a **bare** multiple of a pure
row never occurs on the right of (1).

For example let $T_R$ denote the final target at this
period and stage of comparison, with the same graph
factor. If $\|\mathcal B_R-T_R\|\le r$ and
$\|\mathcal B_*\|\le b$, put $z=|Z_N/\beta_*|$,
$p=|q_N^{-1}|$. With $\eta$ the bound of Observations (6)
one has
$$
 \|D_L\|\le\eta+zb,\quad
 \|D_G+T_R\|\le
       \eta+p(r+zb)+|1-q_N^{-1}|\,\|T_R\|.                         \tag{2}
$$
This is the triangle inequality applied before replacing
a coefficient by its limit. In this use $r$ includes
any finite physical convergence errors. At the graph
limit add the graph error on the bounded target if
$T_R$ was still discrete.

## 2. Inserting the smaller blocks

Consider any one term in [Marks (1)–(2)](marks.md).
For the field choose the fixed finite complement basis
at its allowed weight. For a basis entry $F$ let $R_N(F)$
be the actual unvaried product on the remaining list with
that entry, and $R(F)$ its limiting reading, including
the entire measured list. For a coordinate $c_N\to c$
use
$$
 \|c_N R_N(F)-c R(F)\|
 \le |c_N-c|\,\|R_N(F)\|+|c|\,\|R_N(F)-R(F)\|.                      \tag{3}
$$
Use this first at fixed $d$, then for the successive
limits as $d$ increases. The estimate for the first
factor on the right is the bounded unvaried comparison
of §1. The detectors defining $c_N$ are the original
polynomial detectors, with no division by a measured
coefficient.

For a scalar $\sigma_N$ use the uniform finite order
on fixed boxes from
[Marked §3](../overlap_adjoint_20261205/overlap_marked_action_dec29.md)
and the following elementary consequence. If distributions
$S_n$ converge on smooth tests supported in a box and
are bounded there by $C\|\cdot\|_{C^j}$, convergence
is uniform on its smooth $C^{j+1}$ unit ball. Indeed
this ball is totally bounded in $C^j$ by equicontinuity
of the finite jet. Take net centers within the smooth
ball itself and use the bound for both the sequence
and its limit. The same proof works on any fixed
larger box needed for the cutoffs.

Apply this with test
$\partial_z^\gamma h_{A,\beta}(x_0,z)$, with $z$
the remaining coordinates, all $|\gamma|$ up to the
order of the unvaried product. Evaluation of a
continuous scalar functional commutes with these
smooth derivatives by convergence of the difference
quotients in $C^j$. Thus
$$
 \|(\sigma_N-\sigma)h_{A,\beta}\|_{C_z^k}
  \le o(1)\|h\|_{C^{j+1+k+|\beta|}}                               \tag{4}
$$
on the fixed box. The same estimate applies pointwise
in an external graph coefficient with the same constant.
Equivalently use tensor expansion as in §3. This proves
the scalar version of (3), including convergence on
the test **after** the scalar has been applied. Repeat
for the scalar limit at increasing periods. The scalar
of the local limit uses the actual integration in
$x_0$. It need not be represented by integration at
intermediate cutoffs.

For fixed cutoffs $\chi_i$ multiplication by the mask
of Marks (4) costs at most a constant at each of these
finite orders by Leibniz. For a nonempty mark the
error relative to Marks (5) is at most the error in
(2) on the masked test plus the sum of (3) and its
scalar counterparts over all disjoint nonempty blocks.
The jets of the meeting blocks are unchanged exactly.
This proves the estimate also for marks on the whole
list and supports touching a diagonal of spectators.
It avoids a uniformity assumption for tests changing
their localization radii with $N$.

## 3. One selection on smooth and completed tests

Increase the polynomial profile order to $k'$ to
include the finite derivative costs in §2, all prescribed
coordinate restrictions, and the physical estimates
of Ward limits §3. Increase once more when a finite
net on smooth test balls is needed. For $l>0$ continuous
measured positions with separate smooth order $m$,
the bound on a joint test can be taken to be
$$
          C\sup_{W_0}\|\Phi(W_0;\cdot)\|_{C^{k'+(m+4)l+2}}.        \tag{5}
$$
Use $C^{k'}$ for $l=0$. In fact the joint Fourier
expansion on an enlarged box of
[Measured (3)](../overlap_adjoint_20261205/overlap_gap_ward_measured_dec27.md)
costs at most $(1+|n|)^{ml}$ for the measured factors.
The remaining summable majorant in dimension $4l$ is
$C(1+|n|)^{-4l-2}$. Any additional continuous
fine-site variables of the mask comparison use smooth
multipliers as in Calibration §4. They do not take
new derivatives of a completed row. To use elementary
tensor estimates for graph-dependent polynomial
profiles, one may also expand the smooth polynomial
variables before pairing with the graph. Increase
$k'$ by the dimension of those variables plus two
in that implementation. All Fourier coefficients are
then bounded Borel multipliers and one sums in
coefficient variation. This also justifies §2 for
profiles with graph dependence.

Exhaust the countable data by finite lists, adjoining
all sublists, marks, detectors, measured coordinate
terms, field substitutions and both reflections
needed at each step. At fixed period choose the
event level $q$ to pay $e_q$, then $t$ to pay the
second term of $e_{q,t,N}$, and only then the onset
in $N$ to pay its first term. Include the original
physical convergence at fixed earlier indices,
the finite tests and nets of Ward limits §5, the
coefficient convergences of §2 and the other schedule
thresholds at this last step. Equations (2)–(5)
and their finite sums now give boundedness on the
selected tail at fixed degree and support, independent
of the stage. For any fixed additional mask the same
conclusion follows on smooth balls by multiplication.
The convergence assertion is for each fixed mask.

A telescoping truncation of several measured rows
costs at most a constant times
$$
 \sum_i
  \max\{\|r_i-r_i^{(b)}\|_1,\|r_i-r_i^{(b)}\|_2\}
       \prod_{j\ne i}\max\{\|r_j\|_1,\|r_j\|_2\},                  \tag{6}
$$
where the two norms denote the **two square budgets**
of Schedule, and $r_i^{(b)}$ is a coordinate truncation.
Use the bounded truncation constants if needed. For
the substitutions of Observations use the corresponding
bounds on the replaced rows of
[Action §4](../overlap_e12_individual_fermion_rays_20261229/action.md).
For finite-width Borel sums use their summable coefficient
tails on the common graph. First truncate and compare,
then remove the tails. This proves the same selected
graph limits by Schedule §3. Apply
[Volume (1)–(4)](../overlap_adjoint_20261205/overlap_joint_schedule_volume_dec26.md)
to the resulting terms and use (3)–(6) for the local
period limit. In particular all contacts on a coincident
list use the same selections as its separated sublists.

These statements concern fixed data and the prescribed
moving representatives and completions. A sequence of
unrelated unit rows need not have a limit. The obstruction
for larger weak closures in
[Trace §§1–3](../overlap_e12_conditional_actions_20261229/trace.md)
is relevant to individual variations. A uniform bound
on a sum of products alone does not supply the tails
used in (6).
