# Stationary propagation of all five spinor readings on a constant stretch

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **8650434429aefe368c251089f4e588d76568c45c**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Regular (1)–(2)](overlap_channel_regular_dec27.md)
  **6393df347b18e59c4a1f82137f14bf22df8dbb6d**.
* [Breaking (1), (3)–(5)](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Columns §§1–2](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Supercurrent §§1–3](overlap_supercurrent_separated_dec25.md)
  **c7243f773b7215c5e43a3654569860108ad099b8**.
* [Jets §§1–4](overlap_regulator_jets_dec27.md)
  **2e87e557dde4e78770cd8285c1c4b6620f25e8f2**.
* [Spin history (2), (7)](overlap_schedule_bands_dec26.md)
  **74bd292239c35addb62e0774ca61a0914f78a452**.
* [Stationary history §§1–3](overlap_schedule_stationary_dec26.md)
  **2aed01970a66f66d323d33ed362d1e66aabe5280**.
* [Step §§1–2](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Stationary §§2–3](overlap_occupied_stationary_dec24.md)
  **be6db9289afcec35ad04616a858153b785a437dd**.
* [Ends (3)–(7)](overlap_occupied_ends_dec24.md)
  **3c27ff60b3809220492baf75556549295d15ff1b**.
* [Rectangular (6)–(8)](overlap_occupied_determinant_dec24.md)
  **99ccc444c8cc938df7160bc6f07061d8c77ef898**.
* [Loop §2](overlap_window_loop_dec25.md)
  **adfd5193f2963937adb8c996f1ea587c3362ee59**.


## 1. The five leading moments

Use Regular §1. On an interval $[i,t]$ of levels
assume
$$
          t<N,\qquad J_s=j,\quad h_s=h,\qquad x_t\le2x_i
                \qquad(i\le s\le t).                               \tag{1}
$$
Every step internal to the interval has the
same ratio $L=L(j)$. Neither its incoming
gauge history nor its incoming band is reset.
The interval may be shorter than one recovery
length or arbitrarily long. On it
$t_s/t_t\in[1,\sqrt2]$, and every actual
inverse coupling $\beta_s$ lies between
$x_t/4$ and $2x_t$ by Step and Common as in
Regular. Here $t_s$ is the weak radius.

Use the plus output of charge $-1$ of
Supercurrent §3, and its reflected version.
Write $c=(v,x)$ for the two profile and
three field readings in Supercurrent (4),
with $x$ here a three-vector. The profile
$f$ has norm $\max_{k\le3}a_s^k\sup|\partial^k f|$
at level $s$. In particular $v$ tests a
constant curl and constant spinor against
the affine profiles $\ell_\mu$ in that
equation. The three other readings test
a constant curl and linear spinor or a
linear closed curl and constant spinor
against the constant profile.

At $t$ use the stencils of Supercurrent (7)
and the two currents with one derivative on
the profile. Use them as **regular one-slot
coefficients** in the incoming exponent.
Give them the short test at the assigned
root. Only the linearization at identity
of their one-slot coefficients is needed
to prescribe $c$. With $1/(h t_t)$ removed,
take their first three ordinary Taylor
degrees including the projection of the
slot, with its paths as in Jets §3. As
in Jets call this list $G$, and write $Q$
for the flat three-open coefficient, initially
zero. Dependence on the initial $c$ is linear.

Use the stationary operations of Jets §§1–4
with the actual rows of the schedule. At each
step include all $L^4$ children, followed by
multiplication by $L^{1/2}$ on **both** lists.
Thus $G$ is composed with the stationary field
and the single open end at zero wave and
retained through degree three. The flat
three-open input is put through the three
flat ends. Before multiplication by $L^{1/2}$
also add Jets (6),
$$
       \beta_{s+1}^{-1}
             \mathbb E\big(G_1(Z,0)\,W_1(Z,0)\big),                \tag{2}
$$
where $G_1$ is the first-order marked image
at fixed links including the child sum, $W_1$
the first-order unmarked occupied difference
summed over translates, and $Z$ the centered
slice Gaussian of unit-inverse-coupling
covariance. The marked slot precedes the two
unmarked slots. Keep the original divisor
$1/(ht_t)$ outside these linear recursions.

**Proposition.** In ordinary coefficients give
a kernel the absolute sum norm of Jets §1 with
weight $(1+r)^3 e^{c' r}$, where $r$ is the
sum of distances to the root and $c'>0$
a rate specified below. Use the profile
functional norm inside these sums. Throughout
(1),
$$
 \boxed{\quad
   \|G\|+x_t\|Q\|\le C'_j|c|,\qquad
       (v,x)(G)=c,\qquad P_{7/2}G(1)=0,\qquad P_{9/2}Q(1)=0 .
       \quad}                                                      \tag{3}
$$
In (3) read the ordinary first-order tensor
with unit link and slot arguments. In the
level weights after restoring $1/(ht_t)$
the five readings are $(t_s/t_t)c$.
The notation $C_j,C'_j$ is as in Regular.
There is no dependence in $C'_j$ on $t-i$.

## 2. Exact readings and the linear norm

The incoming linear potential tensor kills
gradients by covariance and its zero flat
value. Use the full incoming band. By Spin
history (7) the one-step spin kernel has
absolute row sums with three coarse distance
moments and a small exponential of the coarse
displacement bounded by $C_jL^{-3/2-k}$ on
$k\le2$ fine differences, including across
cell boundaries. For the gauge lift modulo
gradients use November Theorem 8.1 as in
Jets (2) and Stationary history §2, with
$C_j L^{-1-k}$ for $k\le3$. For these
estimates and flat projections take a common
positive rate depending on $j$ before $L$.
Only one step of the actual history is used.

On polynomial inputs all nonprincipal aliases
vanish through the orders tested by (3).
The principal alias takes a constant spinor
to $L^{-3/2}$ times that spinor, and a linear
one to $L^{-5/2}$ times its linear part plus
a constant. For a constant curl and a closed
linear curl the corresponding factors are
$L^{-2}$ and $L^{-3}$, again with a possible
constant in the second case. These statements
include projection, as follows by differentiating
the projected plane wave in Spin history §3.
A change of the center or a derivative on
the analytic spin frame contributes at most
the lower test. The parent profile $\ell_\mu$
on a child is its child version divided by
$L$ plus a constant.

At each child the constant profile with
constant curl and constant spinor pairs
to zero by the charge and signed permutations
of Supercurrent Lemma 2. The same symmetry
excludes a constant three-spin test. The
lifts, the child sum and (2) preserve the
symmetries, by the averaged placements and
the covariance under changes of slice of
Stationary history §2 and Loop §2. Thus
every possible lower test above vanishes
**before** summing the child displacements.
Each of the five remaining moments has
one of the three factors
$$
 L^{1/2}L^4 L^{-2}L^{-5/2}
   =L^{1/2}L^4 L^{-3}L^{-3/2}
   =L^{1/2}L^4 L^{-1}L^{-2}L^{-3/2}=1 .
$$
This proves the readings in (3), also on
nonconstant profiles with a derivative at
the original root.

To bound the first tensor at each level
subtract the projected linear representative
of those same five moments at that level.
This subtraction is only in the norm estimate.
Its size is $C_j|c|$ by the finite stencils and
flat strip bounds. On the difference apply
the proof of Jets (3). In detail, the Taylor
costs of the profile about each child in the
test norm are $C,C/L,C/L^2$ through the
remainder. For a constant profile expand
the potential at the input root through
degree two, and the spin end through
degree one. The gradient part cancels
inside the potential sum. The remaining
potential costs are $C_j L^{-2},C_j L^{-3}$
and $C_j L^{-4}$ through the remainder.
The spin costs are $C_j L^{-3/2},C_j L^{-5/2}$
and $C_j L^{-7/2}$. Products above
$L^{-11/2}$ vanish by the zero constant
and first moments, including the leading
product with the linear profile. The
telescoping costs at distance $r$ are
polynomial of fixed degree as in Jets §2,
paid by the spare input exponential since
the old length in the new weight is at
most $C r/L$ apart from the attached rows.
This gives $C_j L^{1/2+4-11/2}=C_j/L$
in the same rate. No independent absolute
bound on the Bianchi components was used
before the cancellation.

The image of the subtracted representative
costs at most $C'_j|c|$ in that rate, by
the same rows without any cancellation and
the finite child sum. Consequently the norm
of the linear tensor at level $s$ is at
most $C_j/L$ times its incoming norm plus
$C'_j|c|$. Choose $C_j/L<1/4$ before the
delay. Iteration proves the first-order
bound.

## 3. Higher tensors and finite charts

Complete the linear tensor by based circulations,
transports and projection as in Jets §3. At
order two subtract the completed lower order,
then use based curvatures on the difference.
At order three subtract both completed orders.
In each first unmatched order the differentiated
covariance identity kills gradients separately,
and the projection identity leaves that tensor
in the flat band. One may therefore use the
same axial rule for each new order. Keep the
linear coefficient in potential coordinates
for §2.

For an inherited term of order $k=2,3$ use
the based curvature representation directly.
The diagonal map uses $k$ copies of the linear
curl row and the flat end. At every rate below
a fixed upper bound the coefficient is bounded by
$$
           C_j L^{1/2+4-3/2-2k}=C_j L^{3-2k} .
$$
Indeed the weight on the old arguments is
at most $C_j(1+r/L)^3 e^{C c'r/L}$ besides
the attached row weights. No axial conversion
is iterated on the inherited term. For each
generated term use Jets (5) with the actual
slice Hessian and classical action, and
differentiate the open end at most twice,
since one link is already in the mark.
Stationary history §§2–3 give the positive
rates and finite bounds for both occupied
graph orders, the classical derivatives and
the rectangular solves at this index, also
inside a recovery segment. The third
stationary response in Jets (5) is a finite
product of these inverses and the cubic
and quartic action derivatives. Summing
from the marked root along joined kernels
therefore gives a finite $C'_j$ after the
fixed polynomial losses on each differentiated
path. These products include the completions
of lower output orders. Choose a smaller
positive rate for order two and then for
order three. The incoming same-order rate
can be reused on the diagonal map since
$L$ absorbs the factor $C$ on $r/L$.
Thus the forcing of each norm is bounded
by $C'_j|c|$ in succession, and all diagonal
coefficients can be taken below $1/4$
before the ratio is fixed. This proves
the bound on $G$ without a loss of rate
at every step.

For $Q$ use Jets (7) at the actual flat
ends. With constant profile the product
of the ends at the child root has zero
pairing by the last identity of (3).
The first difference in one end for
$r\le L$ gives a relative $C_j r/L$.
For $r>L$ use $(1+r/L)^3\le8(1+r)^3/L$.
The nonconstant profile remainder costs
$C/L$. Hence after the normalizing factor
the diagonal bound is $C_j/L$, independent
of how small the positive rate is. A pairing
leaving a single flat slot is zero by color.
The covariance in (2) joins the marked and
unmarked roots, so its rooted sum, at a
possibly smaller positive rate, is bounded
by $C'_j|c|/\beta_{s+1}$. Multiplying by
$x_t$ costs at most $4C'_j|c|$. This yields
(3) by the same geometric sum.

On the covering lattice all these calculations
use the actual history data with the seam
transitions restored on descent. As in Jets
§4 choose short charts by cutting the connected
length at $\delta_j b_s$ for a sufficiently
small fixed $\delta_j>0$ after fixing the
ratio. Use the same lifted paths and root
on the retained sums, extending the absolute
moment estimates through any **fixed** further
powers by a last rate decrease. The cut error,
including projection and the finite-chart
reading error, is bounded by
$C'_j e^{-c'_j b_s}|c|$ for some $c'_j>0$.
In winding terms a connected lift has length
at least a fixed fraction of $n_s$, the side
in sites, or a row has the winding discrepancy
of Stationary history §3. Their cost obeys
the same bound since $n_s\ge b_s^2$. Correct
the five readings on the chart to exactly
$(t_s/t_t)c$ by the compact one-slot
representatives, at the same exponential
cost with a smaller rate. This uses the
identity on their first moments and the
finite projected version of the reading
of Columns §1. Equivalently, if a projection
has been cut in this last operation, invert
the resulting five by five matrix within
$C'_j e^{-c'_j b_s}$ of the identity. Delay
for this error to be below $1/2$.

At the top of the interval the unprojected
compact one-slot stencil can itself be used
in the excitation coordinates with the
projection understood on its slot. Its norm
there with divisor $1/(ht_t)$ is bounded
by $C_j|c|$ **before** $L$, from its finite
range, the weak link factors and the actual
flat band. On the chart the projected
Taylor list is the list just defined. Retain
this compact representative at $t$, allowing
the tail correction above. Elsewhere realize
the three orders by the indicated completions
and use the three-open list with its transports.
The ordinary zeroth term of a one-slot mark
vanishes, so every such completed term or
normalized derivative costs at least one
weak factor $t_s$ times a fixed power of the
path lengths. The three-open contribution
costs at most $C'_j x_t^{-1}/t_t$ in weighted
units. By (1), (3) the resulting regular
arrays have norm at most $C'_j|c|$, with
all the moments and derivatives of Columns
§2 at index $j$. They are comparisons on the
short chart. The actual failures of its test
must still be included in comparing two
successive levels.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
