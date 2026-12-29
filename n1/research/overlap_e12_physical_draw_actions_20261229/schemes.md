# Transport of both actions under changes of products

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e32dbea65a30f50886f46bf3072b7adeb596136d).

## 1. Conjugate the full relation

Use [Action](action.md) with its hypotheses. First keep
the physical variation profile independent and linear.
Recall the convention of
[Null (3)–(7), (12)](../overlap_adjoint_20261205/overlap_schedule_null_operators_dec26.md).
For the physical operation with positive derivative
write $\xi$ for the constant current insertion,
$X$ for its contact vector field, $b$ for its numbers,
and $v=\xi-X$. Then
$$
       \mathfrak D=\partial_v-b,\qquad \mathfrak D Z=0.
$$
The fields and the numbers are those in the physical
term $P_J$ of Action (1), with the same sign. Give
the charge its left odd parameter to make all operators
even. Use the allowed triangular local substitution
$\Phi=\mathrm{id}+Y$ and scalar $r$ in Null, with
$\deg Y\ge2$ and $\deg r\ge1$ and their stated weights.
These are changes of the physical sources. Put
$F=e^r\Phi^*$ and $Z'=F Z$. Every inverse exists
degree by degree. For $\eta$ the new source and the
same independent current label, the new relation is
$$
 \begin{aligned}
 v'(\eta)&=(D\Phi(\eta))^{-1}v(\Phi(\eta)),&
 X'&=\xi-v',\\
 b'(\eta)&=b(\Phi(\eta))+\partial_{v'}r(\eta),&
 F\mathfrak D F^{-1}&=\partial_\xi-\partial_{X'}-b'.              \tag{1}
 \end{aligned}
$$
Indeed the chain rule gives $D\Phi\,v'=v\circ\Phi$.
Differentiating $e^{-r}$ gives the negative of the
second number term, accounting for the plus in $b'$.
Here $D\Phi$ is the full linearization including
derivatives of the input. Its inverse is the finite
geometric series at each required order. The degree
and weight conditions give the same power bounds on
the incident sets by Null. The formula can equally
be checked by applying both sides to $F H$ for an
arbitrary formal input $H$. In particular omitting
the $D\Phi$ or the scalar derivative would in general
change a marked contact.

Use this calculation on each of the two full
physical identities at $U_*,V_J$ before taking
the combinations of [Marks (1)](marks.md).
It is linear in the constant insertion and its
two contacts. For example for an arbitrary retained
profile and chosen independent $U_*$ use its
constant insertion $\xi_*$ throughout (1).
The pure input coefficients are scalars independent
of the sources, including on the restricted lists.
Conjugation therefore gives the corresponding
combinations of the changed identities. The cutoff
comparisons use only finitely many coefficients at
any fixed degree on changed tests, by
[Bounds §§2–3](bounds.md). They do not require an
identity for bare products at infinite degree.
In the limit the pure physical constant insertions
in these combinations are $0,-\xi$, respectively,
and their contact terms are $0,-(\partial_{X'}+b')$.
Equivalently for the second use $v\mapsto-v$ and
$b\mapsto-b$ in (1). These statements refer to the
prescription of [Conditional](conditional.md).
The sign of a positive derivative sends the latter
back to $+\partial_{X'}+b'$.

## 2. Preserve the marked inputs

Polarize every original physical argument with its
own parameter. Form the change (1) first, then on
its contact coefficients keep the difference
between evaluation at $\eta+\zeta$ and $\eta$,
where $\zeta$ contains the marked positions. This
difference acts on the **contact vector and number**.
The remaining source product is still evaluated at
all positions. In particular a derivative acting
on a spectator in the original identity does not
turn a mark of that spectator into a mark of the
contact coefficient.

To see the rule at a fixed degree, expand $Y,r$
and every inverse into their disjoint input sets,
keeping the input sets of differentiated rows too.
A position differentiated as a formal variable is
replaced with the inputs of its direction. The set
of the composite term is the union of the surviving
input sets. Both evaluations retain a term with
no marked input, and only the first retains a term
with any marked input. Thus taking the difference
retains its whole coefficient **once**, also if
many transformed slots carry an original mark.
A mixed term of $\Phi(\eta+\zeta)-\Phi(\eta)$
cannot be discarded. Use the same argument on
$\partial_{v'} r$ and on the terms of the inverse
substitution. This is precisely the union convention
in [Marked (1), (3)–(5), §5](../overlap_adjoint_20261205/overlap_marked_action_dec29.md).
Equivalently one uses the smaller-list recursion
of Marks on the transformed jets. Their plateau
test in relative coordinates is unchanged. This
proves equality for every restriction and for
exact-incidence extraction. It also explains why
moving a restriction through an arbitrary nonlinear
change without transporting the marked sources
would be incorrect.

For the elementary operations the external source
substitution leaves $D_H,D_Y$ on independent inputs
unchanged. It acts on the **entire** complementary
product including the numerical terms. Each such
product has its original block parity, whence the
permutation signs of Action are unchanged. In
particular the two additions $K_G,-q_NK_G$ transform
together. Each remains the unmarked reading on
the stated substituted elementary list with the
changed physical product. For the graph multiply
the same weak coefficient by the changed physical
section. The joint weak graph action still has
limit zero by the finite expansion and Bounds.
For source-dependent profiles use $\Phi$ on the
profile as well. On joint position tests expand
after the derivatives and diagonal restrictions
with their full product rule. This proves the
individual transport statements on the completed
domain. It includes the null classes of
[Descent §§1,4,5](../overlap_e12_conditional_actions_20261229/descent.md)
for each whole elementary input against all its
permitted complements. Remember the individual
labels when asking for marks within a product.

One concrete change uses the representatives
of [Null directions (5)–(8)](../overlap_adjoint_20261205/overlap_gap_ward_null_dec27.md)
and [Lift (1)–(7)](../overlap_adjoint_20261205/overlap_gap_ward_lift_dec27.md).
After the first substitution read every independent
column $v[j]$ at the base field $v$. For a nonempty
block $A$ of inputs with base weights $\Delta_i$ and
indices $j_i$ use $w_A=4+\sum_{i\in A}(\Delta_i-4)$.
The homogeneous field term of derivative order
$k$ and base output weight $\Delta$ can be placed at
$$
                j=\sum_{i\in A}j_i+(w_A+1/2-\Delta-k)/2.
$$
The integer and lower bound here use Lift (1).
The derivative on this output has the base value
on every test. The difference between this choice
and the conjugated representative has no effect on
the base reading. More explicitly the first change
makes the functional depend only on the sum of the
column sources. For the base calculation take the
base relation on this sum. Expand each base input
multilinearly, carrying its individual position,
and lift the output as above. For each fixed input
tuple the reading with the lifted output equals the
reading with the base output. This applies to each
retained incident tuple, including on sublists. It
does not infer a marked identity just by splitting
an arbitrary vanishing sum. For the second change
take $r=-u$ with $\partial_{v^\circ}u=b^\circ$ in
Lift. The transformed number in (1) vanishes,
with the corresponding signs for both pure rows.
To return to prescribed coincident readings, use
the full inverse including Lift (7).

## 3. Normalization and remaining choices

A source change has derivative identity at zero.
On a separated singleton plateau the additional
bilinear term from $D\Phi$ with one input the
current on the derivative of the profile vanishes.
Its support cannot meet the field in the constant
region. The analogous scalar term with that input
vanishes as well. A change of singleton numbers
on a resulting representative is retained via
$\partial_{v'}r$ in (1). In particular the two
separated shell readings of [Action §2](action.md)
use the same translated physical classes. Each
direction in (1), and therefore each pure physical
row, has this plateau rule. The elementary
normalizations are unaffected by a change on
independent physical sources. Reflection uses the
conjugate change on the opposite half. A local
block cannot join the halves across a strict gap.

For a curl $J_\mu\mapsto J_\mu+\partial_\nu
U_{\nu\mu}$ with $U_{\nu\mu}=-U_{\mu\nu}$, the
additional derivative insertion tests against
$-\partial_\nu\partial_\mu f$. Its contraction
vanishes identically before any restriction. The
absence of an independent polynomial odd improvement
of top $5/2$ and the remaining phase choices use
[Conserved §8](../overlap_adjoint_20261205/overlap_conserved_currents_dec26.md)
and [Line §5](../overlap_adjoint_20261205/overlap_physical_current_line_dec26.md).
This argument does not authorize adding an arbitrary
local divergence contact with nonzero plateau value.

Finally a change of the **allocation** between
pure inputs is distinct from transporting a fixed
prescription. At finite cutoff a change preserving
$-L-q_NG$ has exactly the form
$$
            (\delta G,\delta L)=(\Delta,-q_N\Delta).
$$
For the eligible elementary incidences in
[Compensation §3](../overlap_adjoint_20261205/overlap_equation_compensation_dec29.md)
use the corresponding breaking changes $-e_N^i\Delta$.
As in Conditional (6) the ordered sum is preserved
exactly. A bounded such allocation with separate
limits changes the two individual readings by the
indicated limits. It preserves the physical flux
and cannot provide a separate normalization by
itself. Here the two original directions use the
independent calibration of Conditional §1, the
unchanged elementary shift, the gauge equation
mixing of Observations and the unit-compatible
assignment of Conditional §3. No uniqueness of
an individual bare action among all contact
allocations is claimed.
