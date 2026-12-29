# A summable complete remainder and agreement of the physical products

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E08.2 and E07.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

## 1. Discrete statement

At fixed $q,t,d$ use [Test](test.md)
and [Measurements](measurements.md),
including [Clover](clover.md) when
specified. Use the notation $V_N$
there for the actual centered output
on $A$, $\mu_\lambda$ for the actual
comparison on $W$, and a star for
projection to $W_*$ as in
[Vertices](vertices.md), keeping $A$.
The measures incorporate all the
source-order signs. Fix the physical
test on its stated unit ball. Put
$$
      \eta_N=|r_N-1|+|1-q_N^{-1}|+H_t^{-1/20},
      \qquad R=1+\log(1+|P|).
$$
Denote by $L^\flat_N$ the list with
each **designated** complete breaking
replaced in its original slot by
$-J_N^\flat(\partial^c f)$, extended
in the independent variables of a
joint test. Other positions may include
further original rows.

**Theorem 1.** On this same product
at every sufficiently large cutoff,
$$
 \boxed{\displaystyle
   \sum_\lambda\big\|U_{\lambda,*}(L)
      -\mu_{\lambda,*}\otimes V_N(L^\flat_N)\big\|_{\rm TV}
   \ \le\
       C_{q,t,d,L,J}\big(e^{-c y^{1/40}}+R^{m/2}\eta_N\big).}       \tag{1}
$$
In particular on $W_0$ the right side
tends to zero. One may use different
bounded Borel tests of $(W_0,A)$,
including output components, for
**every** assignment, with no loss.
The result for the residual
$Z_N b(f)+J_N^\flat(\partial^c f)$
at one slot is (1) with zero comparison
and an enlarged constant. With a
deterministic $|\theta_\lambda|\le1$
one also has on the full $W$
$$
  \left\|\sum_\lambda \theta_\lambda
         \big(U_\lambda(L)
           -\mu_\lambda\otimes V_N(L^\flat_N)\big)\right\|_{\rm TV}
           \le C_{q,t,d,L,J}\big(e^{-c y^{1/40}}+\eta_N\big).     \tag{2}
$$
All these estimates apply on **every**
sublist, with the original prescription
and the constants of that sublist.
They apply to the same finite weights
even if the measured data have no limit.
The graph in (1) can grow if the
displayed cost is retained. The number
of elementary factors is fixed.

*Proof.* With $F=Z_N\mathcal E_1$,
$A_2=Z_N\mathcal E_2$, $B=Z_N b$ and
$S$ the sum of the six brackets in
[Rows (3)](../overlap_adjoint_20261205/overlap_breaking_multiple_rows_dec28.md)
the following are exact:
$$
 \begin{aligned}
     q_N A_2-F &= J_N-S,\\
     B-F+A_2 &= r_N J_N^\sharp,\\
     B &=-J_N^\flat+(r_N-1)J_N^\sharp
        +(1-q_N^{-1})J_N+(1-q_N^{-1})F+q_N^{-1}S .                \tag{3}
 \end{aligned}
$$
Here each current uses the positive
central derivative in the row argument.
Use the first two lines and $J_N=
J_N^\sharp+J_N^\flat$ for the third.
All three hold on the normalized
product by linearity of its basis
prescription. In particular they
hold under the assignment reading
with its contacts. The two rooted
summations by parts in Rows cancel
on the whole test. They are still
present in the recursion before the
full sum.

By [Local (8)–(10)](../overlap_adjoint_20261205/overlap_local_breaking_expansion_dec29.md)
and [Several (4)–(6)](../overlap_adjoint_20261205/overlap_breaking_multiple_products_dec28.md)
we have
$$
            \|V_N(L)-V_N(L^\flat_N)\|_{\rm TV}
                            \le C_{t,d,L}\eta_N .                 \tag{4}
$$
For the variant with further rows,
telescope in the designated slots.
Every term uses a small scalar
coefficient in (3) with bounded other
factors or has one marked difference
in a block and uses Several (6).
This proves (4) without estimating
one growing numerical contact. Apply
Measurements (2) and project. Its
absolute error is already summable.
For the remaining term use (4)
times **Vertices (1)**. This proves
(1). For (2) instead take the
unchanged factor of (4) outside the
signed measured sum and use Vertices
(2). The same argument proves the
claim about the corrected row.

More generally on fixed $W_0$ one
may replace **each** original row
by the finite directions of
[Measured (1)](../overlap_adjoint_20261205/overlap_breaking_multiple_limits_dec28.md)
with the joint assignment error
$$
      C_{\epsilon,q,t,d,L,J}
        \left(e^{-c y^{1/40}}+H_t^{-1/20}
                              +y^{-1/6+\epsilon}\right) ,         \tag{5}
$$
for $0<\epsilon<1/6$. Indeed the
residual for $A_2$ is
$q_N^{-1}(F-S)$ and that for a part
is its bracket plus $e_N^i$ times
this residual. Use Several §§1,5
on $F$ before the preceding argument.
Keep the finite comparison currents
with their given coefficients. There
is no rate assumption for the
separate trace weights.

## 2. Where the derivative acts

In (3) on the measured side the
current difference acts on the input
**including** a mask $G$ of Test §2.
If it is moved through that mask,
the difference between the orders in
a given direction is
$$
  \partial^c(G\Phi)-G\partial^c\Phi
      =\frac{(G_+-G)\Phi_+-(G_--G)\Phi_-}{2a}.                     \tag{6}
$$
Subscripts denote the two actual
shifts, with the spin transition
on the test. This is an incident
term, supported within one extra
spacing of a changing mask in this
argument. With several such factors
use the commutator rule
$[D,GH]=[D,G]H+G[D,H]$. For shifts of
the independent physical arguments
keep the resulting mixed commutators.
Thus, for example, shifting a current
past the elementary incidence is not
a definition of the entire product
on a diagonal.

On each active branch both orders
in (6) have the same required
measurement support with half the
plateau and uniformly bounded smooth
norms at fixed $q$ by segment
averaging. This includes a repeated
mask in a number and the terms
with an extra site in a difference.
For such branches the discarded-term
proofs of Measurements §§2.2–2.3 and
Clover §§2–3 apply to (6), keeping
the same profiles throughout a
centering or a pairing cancellation.
In particular a small gauge weight
is still summed and the mixed
commutator is applied to both terms
of a subtraction. For inactive
comparison branches $G=1$.
Consequently changing this order
*with the correction retained* is an
exact finite identity. The correction
alone has the summable error of
Measurements (2) on the indicated
active terms. Equivalently one can
keep (6) throughout without using
this last estimate.

## 3. The common measured limit

Sum the assignments in the original
order and project to the fixed graph.
Let $\mathfrak m_N=\sum_\lambda
\mu_{\lambda,*}$ in this paragraph.
It has bounded variation by Vertices.
We explain the precise match to the
earlier comparison, to avoid taking
limits of assignment sums from
pointwise convergence.

* With the physical list empty all
  incident factors restore the original
  measured coefficient by Test §3.
  Apply Measurements (2) and take
  the empty output reading with the
  unmarked histories integrated. The
  result differs from $\mathfrak m_N$
  by at most $C e^{-c y^{1/40}}$.
  For the same measured coefficient
  use [Contacts (4)](../overlap_adjoint_20261205/overlap_breaking_multiple_contacts_dec28.md)
  and [Ray contacts (1)](../overlap_adjoint_20261205/overlap_breaking_rays_contacts_dec28.md).
  Equivalently use the last comparison
  of [Small](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1a87913d9d895250cdbb7dbfad95c73c096b4844/n1/research/overlap_e10_measured_gauge_incidence_20261229/small.md)
  and [Rays §3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1a87913d9d895250cdbb7dbfad95c73c096b4844/n1/research/overlap_e10_measured_gauge_incidence_20261229/rays.md).
  Thus the older placement of the
  width threshold and its choice of
  discrete local entries give the same
  limit. A profile or list outside a
  convergence assertion uses only
  (1)–(5).
* For Clover the leading sum has
  finitely many perfect pairings.
  Their total site envelopes are
  bounded, with exactly the common
  connectors of [Pairs §§1,3](../overlap_adjoint_20261205/overlap_local_ward_curvature_pairs_dec28.md).
  Use the preceding argument on
  the graph enlarged by those fixed
  connectors. Pair means tend to
  the plane metric times $\kappa$
  by Pairs (6) and the prescribed
  site quadratures converge on the
  admissible data there. This proves
  the claimed larger comparison.
* Now [Sewing §§2–4](../overlap_adjoint_20261205/overlap_joint_schedule_sewing_dec26.md)
  and Schedule §§3–5 identify the
  limit $\mathfrak m$ in total
  variation on $W_0$, with the
  original lifts, fixed graphs,
  shrinking data and selected
  ratios. At fixed positive widths
  take the coordinate expansion
  before the bounded joint Borel
  test. Deterministic square-budget
  rows in the completed domain
  follow by truncation, using (1)
  and Vertices on the tail with
  its norm restored by homogeneity.
  This is convergence on the stated
  domain of Schedule. No limit of
  arbitrary moving unit vectors is
  being postulated.

Apply Measurements (2) and Several
(1) on the same full output, with
bounded tensor factors. The limit
of the measured product in total
variation at fixed period is
$\mathfrak m\otimes T$ with the
following substitutions on positive
profile derivatives:
$$
 \begin{array}{c|c}
        F&0\\
        A_2&J\\
        F-A_2&-J\\
        Z_N b_i&-\ell^iJ^\flat\\
        B&-J^\flat
 \end{array}                                                       \tag{7}
$$
Here the graph sign is the one
for the indicated grouping. The
projection to the physical integral
and subsequent selected local limit
use the same convention. The sum
of the $\ell^i$ is one by Rows.
The passage from central to ordinary
differences is by the $O(a^2)$
bound on fixed smooth test balls
in Rows §3.

This proves equality in the limit
on the common domain with Measured
(4)–(7) and with the first theorem of
[Coefficients](../overlap_adjoint_20261205/overlap_breaking_measured_coefficients_dec29.md)
from [#1577](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1577).
Indeed those products tend to this
same tensor. The limit of the norm
of the difference is zero by the
triangle inequality, with their
resolutions removed in their stated
order. This step involves signed
summation. Our discrete (1) is a
further statement about Test (2).
It is not deduced by reversing this
triangle argument or by decomposing
the total variation of a sum. In
particular it does not require the
older product to equal Test (2)
at finite cutoff.

For (7) there is no physical pair
event. The only $q$ in the elementary
incidences can be sent to infinity
sufficiently slowly, or kept fixed
throughout the cutoff limit since
it has disappeared from the comparison.
For a common sequence include the
fixed resolutions, words, graph
projections, finitely many variations
and coefficient norms in the successive
thresholds of Schedule §2 and Local
Corollary 4. Use fixed rational
boxes and higher test norms with
their finite nets for the smooth
tests. Keep the total variation
bounds before choosing Borel tests,
and the original stabilization and
selection for the graphs. On the
local period reads take the subsequent
limit only after the cutoff limit.
This does not assert a common rate
in the period or a volume-first
estimate.

## 4. Other choices and restrictions

The cutoff identity of Test (4)
uses the original physical
$\Lambda_N$ at each occurrence.
A further prescribed finite change
of ordinary products as in
[Null, Proposition 1](../overlap_adjoint_20261205/overlap_schedule_null_operators_dec26.md)
can be applied on that same series
by its finite substitution and
scalar. Use every term of this
substitution on the original test
including the incidences. Each
transformed field and number has
the required smooth bounds by the
chain rule. At a consumed point all
attached factors retain their
measurement gaps. This is the
composition argument of
[Transport §3](transport.md), without
using its limiting Ward identity.
It proves the simultaneous comparison
for these changes, with the corresponding
changed physical product. In (3)
a direction changed on one side must
be changed on the other side as well.
Use only the stipulated allocation of
the original list, or transport the
full source identity, including any
contact of the current insertion, as
in [Schemes (1)](../overlap_e12_physical_draw_actions_20261229/schemes.md).

For the old individual split of
WardLimits, apply the explicit
cutoff change of Transport instead
of identifying the separate rows
of (7). The unmeasured product
in (1) before any comparison of
these changed labels is then the
changed product as specified there.
The Ward identity invoked in the
last step of Transport applies after
the physical evaluation. It gives
the separate $-J,0$ in the physical
limit, with unchanged last three
lines of (7). See [Force §4](force.md)
for its use in the curvature
comparison.
