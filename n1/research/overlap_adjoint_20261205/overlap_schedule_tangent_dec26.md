# The mass and axial responses on the increasing schedule

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D03.2.2, D04.2, D07.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **f921a940c3442c5042eb2b6dbcf6a66bef1e00b7**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use §§8–9 for the classical and conditioned gauge
rows and §§13, 118–120, 126 for the local comparisons.
The massless physical measure and signed column
are those of Spin history §1. Keep the hypotheses
of the cited calculations.

* [Spin history §§1–4](overlap_schedule_bands_dec26.md)
  **74bd292239c35addb62e0774ca61a0914f78a452**.
* [Stationary history §§1–5](overlap_schedule_stationary_dec26.md)
  **2aed01970a66f66d323d33ed362d1e66aabe5280**.
* [Integration §§1–4](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Fixed comparison §§1–4](overlap_order_running_dec26.md)
  **ba6bc61899545c7db2ba84f64bdcf0d81f561da5**.
* [Fixed marks §§2–4, 6](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Fixed integration §§2–6](overlap_order_integration_dec26.md)
  **b02b1eb09ca4622023ba5ec0ac1bf3cbfb7130e9**.
* [Fixed vacuum §3](overlap_order_vacuum_dec26.md)
  **1ef67351493cd6eb3b4f2c9c4fcc570035972204**.
* [Tree (1)–(3) and §4](overlap_window_tree_dec25.md)
  **002b3d6d8e26d18537b122bae1a9df1d572a4d68**.
* [Loop (1)–(4)](overlap_window_loop_dec25.md)
  **adfd5193f2963937adb8c996f1ea587c3362ee59**.
* [Match §§1–5](overlap_window_match_dec25.md)
  **e3d30da0d8f82675dcd1fe6be16ec830ece9209b**.
* [Pole §§1–3](overlap_window_pole_dec25.md)
  **4aeccfbd196154aa6a6885ee2e334b5fca5e0674**.
* [Gauge §§1–3](overlap_window_gauge_dec25.md)
  **25bba83cdbfe256887b59afe61ea52c6561beb53**.
* [Step §§1–4](overlap_window_step_dec25.md)
  **9e55a3f76dc47e8cf526a6654bcbbbbf7bc9cd5c**.
* [Witness §§1–5](overlap_running_witness_dec25.md)
  **fc25eb5e0e1942bc56f8295f3e91f6762e24fed1**.
* [Linear (1)](overlap_division_linear_dec24.md)
  **46cb5a1bb46922831f48fca12c52cc5c390f9c41**.
* [Inverse (1)–(4)](overlap_division_inverse_dec24.md)
  **f12ef0115a40495304f9fa842698258455c299b8**.
* [Insertions §2](overlap_division_insertions_dec24.md)
  **580320f6fd4bbbce6466c0472710532b7ed59b82**.
* [Charge §§1–3](overlap_charged_charge_dec25.md)
  **113d6f840526e4684b891dbfd6d36ed68a916771**.
* [Transport §§1–3](overlap_charged_transport_dec25.md)
  **78d58c4e625f6eebd70bb0d34e15bec3a3627bf3**.
* [Powers §§1–2](overlap_charged_powers_dec25.md)
  **0becea78f48aaa7516c8513f9be4e1d338b00cfa**.
* [Scalar §§1–2](overlap_charged_scalar_dec25.md)
  **3c4ac85e8fb875b02a9c89d58229b48954abe62f**.
* [Cancellation (2)](overlap_occupied_cancellation_dec24.md)
  **cd213eb2739fe44ee330d8cffb65d7b236714e6c**.

## 1. The units at adjacent levels

Use the level parameters of Integration §§1–2,
including the incoming index $j=J_{s+1}$ and
ratio $L=L_{s+1}$ for a step to $s$. We may
increase pre-ratio requirements, then the finite
lists for (3)–(4) there, before choosing the
lengths of the plateaus. Work on any real flow
in the stated bands existing down to a level
with $n_s\ge b_s^2$. All estimates use only
the flow at and above the levels in question.

Take the two charged and four neutral insertions
of Witness (1), in its order on the raw centered
letters. The two charged insertions are
$\mathsf M_\pm$ and their sum is the mass
direction. The neutral ones are the components
of $\mathsf A_\mu$. Denote the weight-three
matrices of Inverse (1) with weights $h_s$
by $M_s$. Distinguish them from the **length**
ratios $M_{s,t}=a_s/a_t$. Use $T_s$ for the
one-mark map of Linear §1 and $U_s^o$ for the
column of Inverse (1) at output root $o$.

To compare a physical pair let $H_s^o=h_s^2U_s^o$
as in Tree (1) before applying the orientation.
The reading of a pair in these units is $P_3/h_s^2$,
where $P_3$ is Insertions §2 with weight $h_s$.
Use the norm of the one-label array divided
by $h_s^2$ in this calculation, including the
marked scalar estimate. Thus the raw pairs
at $N$ have no prefactor. By Inverse (1),
$$
 \begin{split}
  L^{-1}\sum_{\substack{u\ \mathrm{at}\ o\\\mathrm{children}}}
            T_s H_{s+1}^u
    &= H_s^o\, L^3(h_{s+1}/h_s)^2 M_s,\\
   L^3(h_{s+1}/h_s)^2 M_s
    &=
   \begin{cases}
       \lambda_s^{\rm a}\,1 &\text{on the axial block},\\
       a\,1+b\,\sigma_1 &\text{on the signed mass block}.
   \end{cases}
 \end{split}                                                       \tag{1}
$$
Here $a,b$ are the two real entries of the
exchange matrix of Witness Lemma 1 and
$\lambda_s=a+b$ on the mass sum. In particular
one must convert the letter weights **before**
forming the logarithms below.

**Proposition.** Both factors and $a-b$ belong
to $[3/4,5/4]$. The ordered product of the
second matrices of (1) on the mass block,
divided by the product of the $\lambda_s$,
differs from the identity by at most
$C_B x_i^{-B}$ on $i\le s<t\le N$ for every
fixed $B>0$. On the same interval,
$$
 \begin{split}
   \left|\sum_{\substack{i\le s<t\\\mathrm{levels}}}
           \log\lambda_s-\log(\beta_t/\beta_i)\right|
    +\left|\sum_{\substack{i\le s<t\\\mathrm{levels}}}
           \log\lambda_s^{\rm a}\right|
    \le C\left\{\frac{(1+\log x_i)^{1/100}}{n_i}
           +\frac{(1+\log x_i)^2}{S_i}\right\}.
 \end{split}                                                       \tag{2}
$$
These bounds are uniform in the number of
joints, including a truncated last plateau.
They involve the unmarked couplings at
the two ends of the interval.

## 2. Single arrays

Keep the six derivatives and two position
moments of Match §1 on marked comparisons
as in Fixed comparison §2. The unmarked
parameters are still constructed with the
full norms of Integration. Use $C_j$ and
$C'_j$ with its pre-ratio and fixed-ratio
meanings. All $p_s$ below are bounded by
fixed powers of
$\exp((1+\log\log x_s)^3)$ by (4) there.
For every fixed $\epsilon>0$ such a power
times $x_s^{-\epsilon}$ eventually decreases
as a function of $x_s$. This gives a common
decreasing majorant even across a change
of order.

First estimate one child at weight $h_{s+1}$
on both sides as in Integration §2. The
argument of Linear (1) uses the following
bounds with constants fixed before $L$.

* At one anchor, three or more pairs of
  open ends have the cost of the product
  of their $C_j L^{-3/2}$ bounds. Four open
  slots already cost $C_j L^{-6}$. A closed
  pair costs at most $L^{-j-3}$ relative to
  the two weights. This includes a scalar
  produced from an axial pair.
* The short scalar has zero constant after
  extraction and zero first variation by
  color. Its cost is $C_j L^{-4}$ from
  the two curvature factors, by Fixed marks
  §4. For two open slots use the exact
  constant test at every child of Spin
  history §3. On a zero reading the
  telescoping difference of one open end
  gives the extra power $L^{-1}$. For
  displacement exceeding $L$ use the two
  undifferenced end sums with the two
  position moments. These are the bounds
  of Linear §§3–4 and use no lower bound
  on a rate chosen after $L$.
* The principal output of a short term
  under the common-ball procedure of Linear
  §2 is still short. Its cover is bounded
  by a pre-ratio constant of the incoming
  index, since the old cover projects with
  cost $C_j\lceil L^{1/3}\rceil/L$, and the
  extra paths are cut at a sufficiently small
  fixed multiple of $b_s$ in output units.
  Choose $L(J_s)$ so the new short cutoff
  exceeds this constant for **both** possible
  incoming indices. All other mask differences
  meet flags. The old long terms retain their
  exponential gain. The additional errors of
  Fixed marks §§3–4 tend to zero with the
  lower inverse coupling, by the same bounds
  as in Integration §2. Put them below
  $L^{-j-2}$ by delay. For a raw pair use
  Fixed marks §2 and the actual bare list.

Decrease the weight at output to $h_s$.
In the norms divided by the two weights
squared, respectively, the increase relative
to this proof is at most four by Integration
(1). The flat value of the pair in the new
reading has no such loss. With $P=P_3/h_{s+1}^2$
on the input and $P'=P_3/h_s^2$ on output,
the resulting estimates at a single child are
$$
 \begin{split}
    L^3(\|T_sG\|+|u_s(G)|)&\le
                C_j(\|P G\|+L^{-1}\|G\|),\\
    \|L^3 P'T_sG-PG\|&\le (C_j/L)\|G\|.
 \end{split}                                                       \tag{3}
$$
Here $u_s(G)$ is the additional marked
scalar of Linear §1. On unmarked errors
use their full norms without this division.

For clarity fix a nondecreasing sequence
$K(j)$ exceeding the bare bounds and eight
times all $C_j,C_{j+1}$ in the first
line of (3). These are pre-ratio data.
Require $K(j)/L(j)\le1$ and
$C_j K(j)/L(j)\le1/4$ in the second
line. By (3) the matrix in (1) is within
$1/4$ of the identity and the normalized
column norm is at most $4C_j\le K(J_s)$
if its incoming bound was $K(j)$. This
constructs the columns by induction. They
include all the exceptional entries. Signs
of labels are transported on the parent
edges. Charge modulo four, pair flips and
the signed permutations of Fixed vacuum §3
give the two blocks in (1), exactly as in
Witness Lemma 1 and Scalar §§1–2. Every
normalized coefficient in (1) is real
in that basis.

Use the integer comparison of Charge §1
and Transport §§1–3. A change on a
supported unpaired occurrence still needs
a seed. The range for the transported ends
and the repair inspections enters the
delay conditions. Unmarked terms of wrong
integer have at least four open slots.
The homogeneous factor in the two norms
before and after decreasing the weight is
bounded by
$$
       C_j L^4\sup_{d\ge4}(C_jL^{-3/2})^d
                              +p_s x_{s+1}^{-1/2}.
$$
For the normalized marked part after
removing its own reading the factor is
at most $C_j(1+K(J_s))/L$ by (3), with
the inverse bounded by two. The homogeneous
coefficients can be taken below $1/4$.
Wrong unmarked inputs forcing the marked
part cost at most $p_s$ times their norm.
Each new seed has cost
$C'_j\exp(-c'_j S_{s+1}^2)$ by Integration
§2. For any fixed $B>0$ these recurrences
starting from zero give $|b|\le C_B x_s^{-B-2}$
at the input of the product in (1). Indeed
first use exponent $B+4$ on unmarked terms,
then $B+2$ on marked terms, since
$p_s\le C x_s$ and $x_{s+1}\ge x_s$.
Sum the absolute logarithmic difference of
$a-b$ and $a+b$ in the common eigenbasis.
The positive lower bound on
$x_{s+1}-x_s$ gives the asserted product
bound.

## 3. The cover comparison

Use the Tree and Loop operations in unweighted
spin coordinates, at zero field, with the two
actual history projections. In Tree (1) use
the left side of (1) on the mass sum and
separately on each neutral direction. The
normalization of the external parameter is
a factor $L^{-1}$ on each child. The axial
calculation retains the open term and treats
the closed term separately as in Witness §4.
Use the following order of the additional
rows after the stationary rows.

1. The order-zero projected pair of Tree §2,
   subtracting the projected matching pair
   with the prescribed constant reading.
2. Its two coefficients on based curvatures
   of Tree §3, in increasing order.
3. The unmarked four-slot then two-slot
   tensors of Loop (3).
4. The marked four-slot then two-slot
   tensors of that equation.

For the first row include $(1+r)^2$ in
addition to the exponential of Tree §2,
where $r$ is the sum of the two distances
from the assigned root. This permits a
constant independent of the minimum rate.
Use the same weight for the Loop tensors,
with $r$ as defined in Loop §4. For the
curvature coefficients the exponential
alone suffices. Take a sufficiently large
fixed geometric constant $C_0$ so the old
length in all outgoing weights is at most
$C_0+C_0 r/L$ apart from the new kernel
displacements. There are at most four
external slots and two curvature arguments.
This bound follows by projecting the root
and each argument into its parent cell.
In the unmarked kernel use each possible
first slot, keeping the original order in
the coefficient. Work from rate $a$ to
$a'$ with $2C_0 a'\le L a$ and both below
the specified pre-ratio upper bounds. The
flat inherited factors in the list are
$$
 \begin{array}{c|c}
 \text{row}&\text{factor}\\\hline
 \text{pair with zero reading}&C_j/L\\
 \text{curvature order } k=1,2&C_j L^{-2k}\\
 \text{unmarked four slots}&C_j L^{-2}\\
 \text{unmarked two slots}&C_j(L^{-1}+L q_{f,s+1})\\
 \text{marked four slots}&C_j L^{-3}\\
 \text{marked two slots}&C_j/L .
 \end{array}                                                       \tag{4}
$$
For the first and last rows the input is
projected on both slots. On a zero reading,
its sum over the two positions vanishes,
since the six invariant alternating pairs
exhaust those constant projections. Subtract
the two-end product at the assigned root.
For $r\le L$ the cost relative to the input
after the child sum and the $1/L$ is at most
$C_j r/(L(1+r)^2)$ by the first difference
of Spin history. For $r>L$ the two individual
terms cost $C_j (1+r/L)^2/(1+r)^2$.
The inherited curvature factors are
$L^{-1}L^4(L^{-3/2})^2L^{-2k}$, by the
linear curl row. The two factors for four
slots are $L^{5/2}(L^{-3/2})^3$ and
$L^{-1}L^4(L^{-3/2})^4$, using the reverse
sum only in the first.

For unmarked degree two the *incoming*
finite wave zero leaves a first derivative
bounded by $C_j q_{f,s+1}$ times that norm.
Use Cancellation (2) on the difference
with its unit derivative stencil. Its proof
with the actual free projections applies by
the two end bounds and differences of Spin
history §3, or directly by Fixed integration
§6. The two rates obey $a'/L\le a$.
The stencil itself has transfer bound $C_j L$.
Refit at $q_{f,s}$ with denominator of
modulus at least $1/2$ by Integration (7).
Thus it is $L q_{f,s+1}$ in (4), even at
a joint. By (2) of Integration it is at
most $L e^{-L}$. All four Loop radii can
be multiplied by $x_s$ at output and
$x_{s+1}$ at input, since $x_s/x_{s+1}\le1$.

All forcing terms have finite bounds at
positive rates when the earlier rows do.
For the first row this uses the undifferenced
ends and the matching pair. For the next
two, covariantly complete the lower order
by the paths and the actual projections.
The residual kills gradients in each link
argument by the lower zeros, as in Tree §3.
Use the differentiated inverses of Stationary
history §2 to bound the new coefficients.
For Loop (1) the six-slot disconnected
term cancels. In its connected term a
crossing contraction fixes the unmarked
location, so the product is bounded in a
smaller rate by the two kernel sums. The
pair of derivatives in Loop (2) uses the
fixed-step inverse slice precision. Its
factor $1/\beta_{s+1}$ pays the extra
$x_s$. Wave differentiation also uses
the actual two flat ends. Its constant
reading on either marked pair is minus
the reading, since each open factor gives
$e^{-z/2}$ there. In particular neither
the tree calculation nor the coefficient
$\alpha_s$ of Loop (3) has a factor
$h_s^2/h_{s+1}^2$ in these coordinates.

Take the bounds in (4) below $1/4$ and
$L\ge4C_0$. Apply the recovery construction
of Stationary history §2 to this longer list.
Explicitly choose the normal rates and
radii successively on constant steps, with
each radius at least four times the forcing
bound and large enough at startup. At a
transition first lower the rates as required
by $2C_0 a'\le L a$ and the new forcing.
After the earlier rows have returned to
their normal bounds on both ends of a
constant step, the rate for the next row
can at least double up to its normal rate.
Its excess initial radius $B$ contributes
at most $4^{-k}B$ after $k$ such steps.
Later rows in this finite interval have
finite bounds at some positive rates.
Include these lengths in the plateau
requirements before placing the jumps.
There is no assumption of a full last
plateau in a truncated history. Thus Tree
has bound $C'_j$ and Loop (4) has bound
$C'_j/x_s$, including the wave and the
reading. For the bare jets use the actual
two projections on the bare pair, and
zero extra Loop terms.

The common lift estimate of Tree §4 uses
the same order of the list. A missing
path of span comparable to $n_s$ costs
$C'_j e^{-c'_j n_s}$ in a weaker rate,
including fixed-order differences of
the slice inverses by the resolvent
identity. The terms propagated from
the already constructed stationary
data cost $C'_j e^{-n_s^{3/4}}$ in
the weaker norms of Stationary history
§3. For the added rows one may use
$\exp(-n_s^{2/3})$ as a common upper
bound for the sum of the discrepancies.
Indeed the one-step error for the whole
finite list is bounded by a fixed-ratio
constant times the sum of the input
errors and these two local costs. This
follows by substituting the earlier rows
on that step, keeping the indicated
output rates sufficiently reduced for
the finite products. The incoming error
has exponent at least $L^{2/3} n_s^{2/3}$.
The resulting induction holds by (3)
of Integration, after delay. This proves
the comparison through all the required
jets on the actual spin mesh.

## 4. Comparing to the fitted integrals

In applying Match §§1–4, cut the comparison
jets of §3 at the lengths allowed in the
common chart of each adjacent step. Retain
the actual lift and both signed mask
corrections. Use the incoming and outgoing
short tests of Integration §§2–3. The
constant comparison pair in (1) has
unweighted regular norm at most $C_j$ with
the convention of §2. To see the dependence
on $L$ here, apply the first-row recurrence
of (4) **also at rate zero**. The projected
matching pair and its two-open image have
bounded second moments with pre-ratio
constants. Use the same choice of neighboring
radii as $K(j)$ in §2, increasing them for
these pre-ratio bounds. The short realization
may use one common ball and the full position
weights. Transport and frame derivatives on
it contain at least one weak factor, and
the higher curvature terms are small by
delay. Removed tails use the fixed-ratio
positive rates. This proves the required
pre-ratio bound also after restoring the
constant reading with a matching pair.

Let $R_s$ denote the unmarked positive-degree
regular remainder after subtracting the
localized Loop tensor as in Match (4).
Use $G_s$ there for the remaining error
after the tree and marked Loop tensors on
one normalized mass or axial column. In
the axial case remove also the nonconstant
closed scalar $\Sigma_s$ of Witness §4.
The norm on $R_s$ is **not** divided by
$h_s^2$. In the marked estimates use the
divided norm of §2. In both use the six
derivatives and two moments. Let $\zeta_s$
be the Loop wave, $\alpha_s$ the Loop
reading, and $\widetilde\lambda_s$ the
factor in this comparison placement.
Then for $g=x_{s+1}^{-1/2}$ the inequalities
of Fixed comparison (3) hold as follows,
$$
 \begin{split}
 \|\Sigma_s\|&\le (C_j/L)\|\Sigma_{s+1}\|+p_s g^2,\\
 \|R_s\|+h_s^2 |z_s-\zeta_s|
    &\le (C_j/L)\|R_{s+1}\|+p_s g^3,\\
 \|G_s\|+|\widetilde\lambda_s-1-\alpha_s|
    &\le (C_j/L)\|G_{s+1}\|+p_s\|R_{s+1}\|+p_s g^3 .
 \end{split}                                                       \tag{5}
$$
Use the axial superscript for the last two
marked factors in that case.

Here are details of the error count and
normalizations at a joint.

* Use Match §2 on the common axial domain
  with one short open pair. Its degree-zero
  part factors out of the conditional
  exponential, including in the presence
  of an unmarked scalar. Removing the
  profiles only on this pair gives the
  original other marginal. For a large
  other support first use the spare cover
  at size above $(1+b_{s+1})^2$, as there.
  The terms through degree two are the
  stationary derivatives, the conditional
  pair and the two wave derivatives of §3.
  The conditional linear mean is independent
  of the tree in rooted coordinates. One
  can therefore subtract the common value
  before summing the covariance over
  intersecting tag windows. All these
  operations use only the two actual
  columns and the flat identities at this
  step. In particular a principal open
  displacement is never replaced by the
  one of a constant-order history. The
  unmarked comparison includes its connected
  term with the pair, with exactly the
  subtraction of Loop (1).
* The remaining link terms have three weak
  powers, or one such power multiplying a
  Loop correction or wave of cost $p_s g^2$.
  This follows from the degree count of
  Match §2 with the path derivatives of
  Fixed integration §3 through order eight
  and the radii of §3 here. Their cost is
  $p_s g^3$. The cover errors of §3, the
  length cuts at a fixed fraction of $b_s$
  and the profile costs of Integration §2
  are below $g^3$ after the prescribed
  powers. A temporary $g^4$ on a distinguished
  mark can be undone in a flag or tail
  estimate. In particular the axial
  closed summand $\chi f$ with flat value
  $c$ is treated as
  $c+\chi(f-c)-(1-\chi)c$. The first term
  drops out of connected expressions with
  another occurrence. The last keeps its
  flag. The linear coefficient of $f-c$
  vanishes by color. This gives the first
  line of (5) by (3) and the child count.
  Iteration bounds $\|\Sigma_s\|\le p_s/x_s$
  using the decreasing majorant. Any
  contribution to slots needs a connected
  partner of size at most $p_s g$. The
  scalar cancels in the quotient of Pole §3.
* For the $R$ term use the actual unmarked
  two zeros and the difference of the
  two restored wave stencils as in Match
  (5)–(6). From weight $h_{s+1}$ on both
  sides the reading costs $C_j/h_{s+1}^2$
  and the stencil $C_j h_{s+1}^2$. Both
  copies at the outgoing short cutoff have
  the bounded multiplier of Integration
  §3. Decrease the weight only after those
  operations. The unmarked scalar and
  exceptional part are present with their
  original bounds. In particular the
  unmarked lifted line and wave still
  determine the same coupling and $z_s$
  on their common identity germs.
* The zero marked reading of $G_{s+1}$
  gives $C_j L^{-4}$ per child by (3).
  Terms with the other remainders obey
  the distinguished estimate of Fixed
  marks §3, at cost $p_s\|R_{s+1}\|$ or
  $p_s|z_s-\zeta_s|$. The extra product
  of $\alpha_s$ and the localized Loop
  term costs $p_s g^4$. As in Match (7)
  the outgoing reading is real and a
  multiple of the prescribed direction.
  The resulting error before division
  gives $|\widetilde\lambda_s-1-\alpha_s|$
  by the divided reading. Division by
  $\widetilde\lambda_s\ge1/2$ and restoration
  of zero reading cost a pre-ratio factor
  by the constant-pair estimate above.
  The lower bound follows on each step
  from $|\alpha_s|\le C'_j/x_s$, the
  incoming estimates below and delay.

All leading coefficients in (5) can be
taken below $1/4$. The errors vanish at
the raw initialization. Since $p_s g^{1/4}$
can be taken arbitrarily small simultaneously,
induction and the logarithm Taylor bound give
$$
     \|R_s\|\le x_s^{-11/8},\qquad
     \|G_s\|\le x_s^{-5/4},\qquad
     |\log\widetilde\lambda_s-\alpha_s|
                              \le C x_{s+1}^{-5/4}.                 \tag{6}
$$
For the last inequality use in particular
$(C'_j/x_s)^2\le x_{s+1}^{-5/4}$ by delay.

**Endpoint comparison.** Undoing the step
divisions in the two placements gives
the same uniform tangent on the weak
neighborhood, as in Witness (13). In
(1) the factor $L^{-1}$ is common at
each child. The external normalizations
and the raw pair at $N$ are the same.
Take the two-slot coefficient on the
smallest opposite diagonal momenta
$\pm\pi(1,1,1,1)/n_s$. On the short
lifts the two unit readings incur an
error at most $C'_j/n_s$ by the first
position moment and the projection
derivatives. In the comparison placement
the long terms cost $C'_j/x_s$ by (6)
and Loop (4). In the first placement
their norm, including also exceptional
entries and higher degrees, obeys
$$
       q_s\le\tfrac12 q_{s+1}+p_s x_s^{-1/2},\qquad q_N=0 .
$$
Indeed the principal output of a short
regular term of at most two slots stays
of this type by §2. All other contributions
from that term have a tail, a flag, a wave
or an additional vertex by Powers §1 and
Witness Lemma 3. The link dependence of
a leading term stays in the leading
part. On the other inputs use (3) on
zero reading. This gives $q_s\le p_s x_s^{-1/2}$
with a larger majorant. Thus both tested
coefficients are within
$C'_j/n_s+p_s x_s^{-1/2}$ of one. Divide
the two equalities at $i$ and $t$. For
$t\ge i$ the bound $(1+\log x_t)^{1/100}/n_t$
is decreasing since $n_{s+1}=L n_s$ and
$x_{s+1}\le 2x_s$. It majorizes $C'_j/n_s$
at the corresponding level after delay.
The resulting bound on the difference
of the two log sums for either orientation is
$$
 C\left((1+\log x_i)^{1/100}/n_i+p_i x_i^{-1/2}\right).             \tag{7}
$$

## 5. Summing the responses

Use Pole (4)–(6), Gauge §§1–3 and Step
§§1–4, with Witness (8)–(11) for the
axial component. In the two eliminations
at $s$ the squared principal column
multiplier is $L^{-1} h_L(p/L)^{2(j-1)}$
with $h_L$ the centered probability box
and $p$ output momentum. It has the
same value at zero as in Step. The
insertion parameter is divided by $L$.
By Spin history (2),(6) the adjacent
graphs agree under this transfer, with
the same principal singular part. At
a fixed cut $d>0$ in component three,
take the auxiliary period to infinity
first. The nonprincipal aliases are
regular at the external pole. A change
of an external column has at most one
external propagator, since the inner
momentum is kept off zero. Its test
vanishes by Pole (5) or Witness (9).
The conditioned part permits removal
of the cut by the $C'_j|k|^{-2}$ bound
on the insertion derivative of the
inner inverse in Step §4. This argument
is on one step, and no common gap for
the slice Hessians at unbounded $j$
is required.

Use $J_s(d)$ in the following display
only for the cut response of Gauge §1,
with the argument distinguishing it
from the smoothing index. Write
$P_s^{\rm loc}$ for Pole §3's local
response. One obtains
$$
 \begin{split}
     \alpha_s&=P_{s+1}^{\rm loc}-P_s^{\rm loc}
                              +u_s/\beta_{s+1},\\
     u_s&=\lim_{d\downarrow0}
               \{J_{s+1}(d)-J_s(L_{s+1}d)\},\qquad
     |P_s^{\rm loc}|\le C'_j/x_s .
 \end{split}                                                       \tag{8}
$$
Here $u_s$ is the **response** of Step (1),
distinct from the extracted scalar of
Integration. The same identities hold
with the axial superscript. The local
bound uses the two external attachments
of Pole §3 and (4). The coefficient of
the zero-momentum gauge vertex follows
from covariance and the derivative of
the pole inverse at zero, with the metric
normalized at zero by Theorem 8.1. Hence
with $\omega=k/|k|$ the angular weights
are precisely those of Fixed comparison §4,
$$
          4-2+4\omega_0^2,\qquad
             (2-4\omega_0^2)-2+4\omega_0^2 .
$$
The second vanishes, and the first averages
to three. In these units the adjoint
Casimir is eight, giving
$2\pi^2\cdot 3\cdot 8/(2\pi)^4=3/\pi^2$.
The integrable error is bounded by
$C'_j |k|^{-3}$ near zero. The slab loss
is at most $C'_j d/r$ on shells of
radius $r\ge d$. Thus for $0<d\le1$,
$$
 |J_s(d)-(3/\pi^2)\log(1/d)|+|J_s^{\rm a}(d)|
                                             \le C'_j .
$$
All constants here use only the recovered
bounds at $s$ and adjacent data. At any fixed
interval $[i,l)$ take the cut $M_{s,l}d$
at level $s$ before sending $d$ to zero.
In (8) the same $J_s(M_{s,l}d)$ occurs on
the two neighboring steps even at a joint.
Consequently
$$
 \left|\sum_{\substack{i\le s<l\\\mathrm{levels}}}
            \left(u_s-\frac3{\pi^2}\log L_{s+1}\right)\right|
  +\left|\sum_{\substack{i\le s<l\\\mathrm{levels}}}u_s^{\rm a}\right|
                        \le C(1+\log x_l)^{1/100}.                  \tag{9}
$$

Apply Stationary history (1) also to the
sum of center increments. The same bound
as (9) holds for the partial sums of
$u_s-(c_{s+1}-c_s)$. Furthermore
$$
 \begin{split}
   \beta_{s+1}-\beta_s&=c_{s+1}-c_s+\Delta_s,\\
   |\beta_{s+1}-\beta_s|&\le C(1+\log x_s)^{1/100}.
 \end{split}
$$
The second line uses (3) of Integration
for $\log L_{s+1}$. By summation by parts
with $\beta_{s+1}^{-1}$, any of the two
partial sums just needed, of the mass
difference or the axial response, costs
after weighting at most
$$
 C\frac{(1+\log x_t)^{1/100}}{x_t}+
 C\sum_{\substack{i\le s<t\\\mathrm{levels}}}
              \frac{(1+\log x_s)^{2/100}}{x_s^2}
       \le C\frac{(1+\log x_i)^{2/100}}{x_i}.
$$
Indeed successive inverse couplings differ
by at most $C (1+\log x_s)^{1/100}/x_s^2$
and the $x_s$ have a positive minimum
spacing. The same sum bounds the Taylor
cost of replacing
$(\beta_{s+1}-\beta_s)/\beta_{s+1}$ by
$\log(\beta_{s+1}/\beta_s)$. Finally by
Integration (8) the error from the
$\Delta_s$ is at most
$$
 C\sum_{\substack{s\ge i\\\mathrm{levels}}}
          \frac{(\log x_s)^{1/100}}{x_s S_s}
 \le C\left\{\frac{(\log x_i)^{1/100}}{x_i S_i}
      +\int_{\log\log x_i}^{\infty}
                           e^{-v^2+(101/100)v}\,dv\right\}
 \le C\frac{(1+\log x_i)^2}{S_i}.
$$
Use $2v-101/100\ge1$ in the last step.
The errors of (6) have sum at most
$C x_i^{-1/4}$. Adding (7) and the local
endpoints of (8) proves (2). This estimates
the transfer of the two insertions. A
comparison of normalized bare measurements
still needs separated profiles and the
compensated vacuum.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
