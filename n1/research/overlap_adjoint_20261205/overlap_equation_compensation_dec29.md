# An equation term that fixes the individual mixed current contacts

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap E12.2.
Operator Li Botao, author OpenAI Codex GPT-6, 29 December 2026 research packet.
Input [1f570e6060a155ef025de5c1c61821738b899b94](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/1f570e6060a155ef025de5c1c61821738b899b94).


## Result and scope

On fixed positive six-run cells one can **keep the original
gluino shift** and compensate the measured clover variation by
one specified corrected equation row. The coefficient is common
to the six planes. It is forced to leading order within this
one-parameter mixing by the two-position plateau. The construction
includes arbitrary further clover, noiseless ordinary and corrected
equation positions, both spin charges, the common measured graph
and the full retained exterior output. It also describes what
changes if the shift is renormalized differently.

Use the hypothesis, degree, lift, saturation, history, projection,
normalization and limit conventions of
[Match §1](overlap_marked_match_dec29.md).
In particular this is the actual massless adjoint Majorana
half-overlap with the single original vacuum division. The marks
are on specified elementary arguments. Use
[Shift (1)–(6)](overlap_marked_shift_dec29.md) for the cutoff
subtractions on equations and on the velocity. The argument is
conditional on the cited adjoint estimates. It does not require
a spectral gap of the fermion operator.

The two earlier calculations needed to pose the problem are
[Clover (1)–(2), (8)](overlap_marked_clover_dec29.md) for the
**uncompensated** terms without external equation positions, and
[Measured (4)](overlap_gap_ward_measured_dec27.md) with
[CPairs §3](overlap_local_ward_curvature_pairs_dec28.md) for the
completed derivative current. The latter has no additional mixed
term. Neither statement specifies how to divide such a contact
between the two individual operations. We construct a division
and prove its error on the domain above. We do not change the
calibrated physical polynomial operation of
[Marked (8)](overlap_marked_action_dec29.md).

## 1. The row and its sign

Keep $a=a_N$, $y=x_N$, the current multiplier $Z_N$, the
weights $h_N,t_N$, the bare coupling $g$ and the relative
coefficient $q_N\to1$ of
[Current (1)](overlap_marginal_current_dec27.md). Write
$d_N=g\sqrt a Z_N/(h_Nt_N)$. This is positive and bounded
on the selected tail with strictly positive successive limit
as in Clover §5. Use a smooth commuting spin profile $\epsilon$
and put $f(x)=\epsilon(x)^T C$ for charge matrix $C$.
We give the formula on the positive output. For the other
use the reflected formula including its own coefficients
and phase. Set
$$
 B_{\rho\sigma}=\gamma_\rho\gamma_\sigma P_+,\qquad
 T_{\rho\sigma}=B_{\rho\sigma} C^{-1},
 \qquad \rho<\sigma.
$$
Here $P_+$ is the positive spin projector. For a varied $H_i$
of Match (1), with deterministic profile $f_i$, take
$$
 \mathcal D_i(f)=a^{3/2}\sum_{v\in i} f_i(av)\,
        R^i_v f(av) B_{\rho\sigma}(D\lambda)(v).                   \tag{1}
$$
The color and spin actions commute. Use the same actual cell,
corner, path, spin transitions and lifted profile as at $H_i$.
Put the new row into the **combined** equation square with all
other $E_l$, then take its linear coefficient. Do not multiply
an already extracted singleton by a second corrected product.
This distinction removes the spurious equation to equation
terms, including the one between (1) and each spectator equation.

Write $\mathsf K_{ij}$ for the matrix on the two open color slots and
the spin slot of $Y_j$ given by
$$
   a^4\sum_{v\in i\cap j} f_i(av) f_j(av)\, f(av)T_{\rho\sigma}
          \ \otimes\ \mathsf U_{ij}.                               \tag{2}
$$
Use [Table §1](overlap_joint_schedule_table_dec26.md) for the
color connector $\mathsf U_{ij}$ from $j$ to $i$, with its inverse
metric and the given spin transitions in the sum. It is identity
at equal corners, straight on axis $2$ at equal coordinates
$3,1,4$ and zero otherwise. The formula acts **inside** the
same graph integral. There is no additional color divisor.

To form the tensor $\mathsf P_{ij}$ for the whole list, match
every old $E_l$ to a distinct $Y$ other than $j$, using the
ordered mixed form and connector of Table. Match all remaining
$H$'s other than $i$ by CPairs (1), with the actual scalar
means there. Use (2) for the active pair and the original
unmarked output. Sum once over all such matchings, **requiring
no unused $Y$**. If there is no assignment the tensor is zero.
For the original label counts $n_E,n_Y$ this in particular
requires $n_Y=n_E+1$. The empty pairing is one.

Use the following field sign. Move the active $Y_j$ to the
front of the old odd list, keeping the order of the rest.
Then group each passive pair in equation-first order,
with the sign of that permutation. Its field entry is the
**negative** of the corresponding source entry of
[Contacts (1)](overlap_joint_schedule_contacts_dec26.md).
Permuting whole passive pairs has even sign. These signs
are included in $\mathsf P_{ij}$. There is no sign from
moving across clovers.

With the odd derivation sign at position $i$, the insertion
of (1) in field order has value
$$
     -\sum_j \mathsf P_{ij} + O_{\rm inv}(y^{-1/60}).               \tag{3}
$$
Indeed Match rule 3 applied with the enlarged equation stack
pairs this particular row to one of the ordinary positions by
$-C^{-1}$ at a common site, yielding $a^{3/2}a^{5/2}=a^4$.
The derivation sign is $(-1)^s$ for $s$ preceding odd positions.
Moving (1) to the far left contributes the same sign, so they
cancel. Its partner $Y_j$ moves past exactly the old preceding
odd positions of $j$ to reach the second slot. This explains
both the leading minus in (3) and the common sign in the
definition of $\mathsf P_{ij}$. For a direct gluino shift the
left-deletion sign at $j$ is exactly this latter move. For a
gauge variation the velocity is already on the left after the
same cancellation at $i$. All signs are thus fixed before
permuting the passive pairs. A correction at a different $i$
is a separate term, with no factor counting the order of pairs.

## 2. Compensation at the cutoff

Let $\kappa$ be the clover variance of CPairs (6), distinct from
the collar slope. Let $G$ be the dimensionless integral on the
first line of Clover (2), independent of the increasing plane by
hypercubic symmetry. Equivalently with $u_\mu=4\sin^2(q_\mu/2)$,
$U=\sum_\mu u_\mu$, $k=-1+U/2$ and
$\omega^2=1+\frac12\sum_{\mu<\nu}u_\mu u_\nu$, use normalized
zone mean $\langle\cdot\rangle$ and
$W=\cos^2(q_\rho/2)\cos^2(q_\sigma/2)(u_\rho+u_\sigma)$ to write
$$
       G=\langle W/(\omega+k)\rangle,\qquad
       \kappa=\langle W/U\rangle .
$$
One point of zero denominator is immaterial. The exact comparison
[Review §4](marked_clover_review_dec29.md) gives
$1/28\le G\le 2\kappa-9/1792$.

Write $\mathcal G_i^0,\mathcal L_j^0$ for the individual gauge
variation of $H_i$ and gluino shift of $Y_j$ after the explicitly
listed removals of Shift, with normalization $Z_NgQ_\epsilon/(h_Nt_N)$.
Use the bounds in Match rules 1–2. Then in projected variation
$$
 \begin{aligned}
  \mathcal G_i^0 &= d_N G\sum_j\mathsf P_{ij}
                          +O_{t,d}(y^{-1/60}),\\
  \mathcal L_j^0 &=-2d_N\kappa\sum_i\mathsf P_{ij}
                          +O_{t,d}(y^{-1/60}).
 \end{aligned}                                                     \tag{4}
$$
Every other retained action on an individual position vanishes
to the same accuracy. These are comparison tensors at cutoff
$N$, prior to replacing quadratures by integrals.

For $q_N\ne0$, as holds eventually, prescribe
$$
 \boxed{\alpha_N=d_N\left(G-\frac{2\kappa}{q_N}\right),\qquad
   \mathcal G_i=\mathcal G_i^0+\alpha_N\mathcal D_i(f),\qquad
   \mathcal L_j=\mathcal L_j^0.}                                    \tag{5}
$$
Both operations in (5) are taken on marked positions with their
actual signs and the full products of §1. This is a single
equation mixing in the gauge variation. In particular it is
not a new relative weight in the original link variation.
It has a strictly negative limiting coefficient, giving
a positive compensation in the displayed field order.

By (3)–(4) the mixed coefficient of $\mathcal G_i$ is
$2d_N\kappa/q_N$. For a set of marks $L$ the current on the
positive profile derivative therefore has elementary incidence
$$
 2d_N\kappa\sum_{i,j}
     \big(\mathbf 1_{j\in L}-\mathbf 1_{i\in L}\big)\mathsf P_{ij}
                 + O_{t,d}(y^{-1/60}).                              \tag{6}
$$
This uses $-q_N\mathcal G_i$ and $-\mathcal L_j$, respectively.
It gives zero to the indicated accuracy when both or neither
are marked and gives the two opposite **individual** terms
otherwise. For the original relative coefficient, all marked,
the corresponding elementary sum is
$$
  2d_N\kappa(q_N^{-1}-1)\sum_{i,j}\mathsf P_{ij}
                      +O_{t,d}(y^{-1/60}).                          \tag{7}
$$
The sum has bounded norm at fixed $t,d$ by bounded quadratures
and connectors, the clover means and Variation (1) for the
empty list. Hence (7) tends to zero. No rate for $q_N-1$ is
needed. The distinction between (6) and (7) matters before the
limit. On continuous profiles take the actual limiting integrals
over intersecting cells. A positive separation of the two active
supports makes (2) zero. In particular this prescription has
no mixed action on separated slots. Apply the same common phase
and the positive factor in [Line (5)](overlap_physical_current_line_dec26.md)
as in Marked §4. No new normalization is fitted at a contact.

### A rational lower bound on the size of the contact

In fact
$
                    G>1/10,\qquad 2\kappa-G>1/20.                 \tag{8}
$
Here is a finite polynomial proof. Write $P=\sum_{\mu<\nu}u_\mu u_\nu$
in this paragraph only. The denominators for numerators $W$ and
$WP$ are respectively
$
  D_1=\omega-1+U/2,\qquad
  D_2=U(\omega+1)(\omega+k)=U(P/2+U(\omega+1)/2).
$
The second identity uses $\omega^2-1=P/2$. In particular
$2\kappa-G=\langle WP/D_2\rangle$ as in Clover (7).
For $r>0$ put $\Omega_r=(r^2+1+P/2)/(2r)$, so
$\Omega_r-\omega=(r-\omega)^2/(2r)\ge0$. Let $\bar D_i(r)$
replace $\omega$ by $\Omega_r$ in the **last** expression for
each $D_i$ above. For any real polynomial $A$ and nonnegative
numerator $B$, away from the null point,
$
 \frac{B}{D_i}\ \ge\ B(2A-\bar D_i(r) A^2).
$
Indeed the difference is $B(1-D_i A)^2/D_i+
B(\bar D_i(r)-D_i)A^2$. This permits sign changes of $A$.
Constant optimization at $r=4$ already gives $2/23$ for $G$
and $288/11215$ for the difference. For (8), set $z=1-U/8$.
Direct constant coefficients give

| $B$ | $r$ | $A$ | $\langle B(2A-\bar D_i(r)A^2)\rangle$ |
|---|---|---|---|
| $W$ | $3$ | $7/40+z/4$ | $15907/153600$ |
| $WP$ | $11/4$ | $(41+126z+372z^2+729z^3+499z^4)/10000$ | $1850788442656353/36909875200000000$ |

For an explicit way to reproduce the arithmetic, expand in
$u_\mu=2-e^{iq_\mu}-e^{-iq_\mu}$. The one-axis mean of $u_\mu^j$
is $\binom{2j}{j}$ by the binomial theorem. With the cosine-square
weight subtract $\binom{2j+2}{j+1}/4$. Multiply these four
one-axis means, with the weights on $\rho,\sigma$ alone.
For example the means of $W$ times
$1,U,P,UP^2,U^2P,U^2P^2$ are respectively
$1/2,7/2,9,4913/2,728,25231$. The checker below independently
propagates the Laurent coefficients and evaluates both polynomials
in rational arithmetic. Thus (8) is an integral inequality with
no quadrature error. It fixes a nonzero minimum limiting size
of the required compensation in units of $d_N$ on the plateau.

## 3. What the two-slot test fixes

Choose equal nonempty cells and corners, one $H$, one $Y$,
constant graph test, empty output, and a plateau on a smooth
product of nonzero integral. The matrix $T_{\rho\sigma}$ has
rank two. Choose a nonvanishing spin component and equal color
indices. Now (3) tends to a nonzero number, with the original
vacuum equal to one in these units. Consequently **any**
coefficient in place of $\alpha_N$ with the same fixed shift
and vanishing extra all-marked current term differs from (5)
by $o(1)$ on this tail. This follows by subtracting the two
tested answers and dividing by the single nonvanishing tested
number times $q_N$. For error $O(y^{-1/60})$ the same argument
gives that rate in the coefficient. The test does not select
a unique contact scheme among more general changes.

For example, if one changes the *elementary* shift by a bounded
factor $c_N$ on this domain, the compensating coefficient becomes
$d_N(G-2c_N\kappa/q_N)$. In (6)–(7) multiply both leading terms
by $c_N$. This exhibits the ambiguity directly. There is also
a realization that does not rescale an unpaired bare gluino
at all. Write $\Delta$ for a bounded multiple of the sum of the
specified mixed hits of (1) on this list, with their complementary
coefficients in the translated product. These are exact ordered
hits at the cutoff. They differ from the corresponding multiple
of (1) only by output assignments, which vanish by Match (2).
On each such pair give the gauge action its part of $\Delta$
and the gluino action the opposite part times $q_N$. The
assignment is empty when no such pair exists.

In the notation of [Calibration (11)–(12)](overlap_completed_calibration_dec28.md)
the gluino operation represents $Z_N\mathcal E_1$ and the
gauge operation represents $-Z_N\mathcal E_2$. For changes on the
same incident terms let
$$
 V=\mathcal L+\mathcal G,\qquad R=-\mathcal L-q_N\mathcal G,\qquad
                    \sum_i e_N^i=q_N-1 ,
$$
where $e_N^i$ are the six original breaking coefficients on the
gauge equation. The paired change $(\delta\mathcal G,\delta\mathcal L)
=(\Delta,-q_N\Delta)$ has
$$
 \delta R=0,\qquad \delta V=(1-q_N)\Delta,\qquad
 \delta(Z_N b_i)=-e_N^i\Delta .
$$
Thus the sum of breaking changes minus $\delta V$ is exactly
zero, at the cutoff. Each breaking change tends to zero since
$e_N^i\to0$ and $\Delta$ is bounded on the tested tail. The same
algebra for a change $(\Delta,0)$ alone gives
$\delta R=-q_N\Delta=\sum_i\delta(Z_N b_i)-\delta V$.
This is the bookkeeping for (5) relative to the *same* prescription
for all other incidence terms. The raw recovery terms in Shift
must still be included in a comparison to the original integral.

These changes concern incident arguments. On the separated
normalizing tests no mixed pair is present. The common flux
normalization, the relative reflected phase and the primary
physical numbers therefore stay fixed. A field-independent
subtraction of a measured constant would not give (3) for
further external equations. In particular neither the raw
negative sum in Clover nor the vanishing calibrated gluino
operation **on polynomial arguments** in Marked (8) implies
a zero bare elementary gluino contact.

## 4. Verification and remaining scope

[The exact finite check](check_overlap_equation_compensation_dec29.py)
verifies the input blobs, the undivided translation, differentiation
of the shared square, the velocity derivative, the signs for
reordered passive pairs, the coefficient arithmetic and the
zone-moment bound. Run it in this directory with

    python3 -I -B -W error check_overlap_equation_compensation_dec29.py

It does not establish an integrated estimate. The analytic
argument uses the exterior and averaging inputs identified above,
on the actual selected schedule. The separate steps are the
[cutoff identity](overlap_marked_shift_dec29.md) and
[transport and matching estimate](overlap_marked_match_dec29.md).
All source revisions are pinned by the checker.

This is a bounded part of E12.2. It does not give the action on
the conditional draws themselves, shrinking or local measured
columns, the noise law, all mixed lists with additional microscopic
polynomial operations, or the complete physical algebra under
every admissible change of representatives. In particular a
further task is to control the marked transporter with a
shrinking width where the private final stretches used in Match
need not exist. No milestone, accepted grade or score changes here.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
