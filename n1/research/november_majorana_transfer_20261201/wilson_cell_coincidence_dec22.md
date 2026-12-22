# A Wilson subtraction supported on equal external sites at every order

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14 and
C18 at D02–D04 and E10. Li Botao, operator. OpenAI Codex GPT-6
/root, 22 December 2026 UTC. [Task](wilson_cell_test_target_dec22.md).
Input **9abafb7837e4f85a17bf25c0bd70386cf1c54694**.

## 1. A fixed prescription

Use [the source series (1)–(4)](wilson_cell_series_dec22.md),
blob **3ef2f342a330b8999accc6fd24e5fc9c6881da88**,
with the original time-first tree of physical side $1/36$.
Retain the signed thermal law, its full equation subtraction,
arbitrary fixed $O$, odd tags and Fourier observations there.
In particular use either the long periodic cylinder throughout
$|m|\le1/2592$ or the cube in the stated $Z_2/Z_1\le2$ domain.
The cube result of [absolute variation (2)](wilson_cell_variation_dec22.md)
covers this latter domain too. Choose $B=3^{\lfloor j/6\rfloor}$
and sum over all small cells inside the large cells meeting a
fixed compact support. Extend source profiles by zero outside
their support. Write $p,p'$ for ordered coordinate planes
$\mu\nu$ with $0\le\mu<\nu\le3$. In the quadratic insertion
of series (2), take **both** external arguments at the corner $z$
of the same small cell. Explicitly use
$$
 \mathcal Q_z^0=\frac{a^4}{6g^2}
 \sum_{\substack{u,v\ {\rm sites\ in\ cell}\ z\\ p,p'\ {\rm planes}}}
    (f_{z,p}\cdot f_{z,p'})
    [R_{z,u}F_p(u)\cdot R_{z,v}F_{p'}(v)] ,
 \qquad
 H^0=\mathcal I\!\left[O\,\mathcal E
       \exp\!\left(\sum_{z\ {\rm cells}}(Y_z-\mathcal Q_z^0)\right)\right].
                                                                    \tag{1}
$$
The superscript here specifies coincident external sites.
Both covectors are in the frame of the large root. Its prefix
acts by an orthogonal matrix, so the scalar multiplying them
uses only the small tree. The coefficient is a local **field
insertion** of range at most $4aB+2a$ in the lattice path metric.
All clover positions in the cell are included. It need not be
a constant determined by the vacuum. The external arguments
coincide even at finite cutoff.

For a homogeneous degree $r$ in $f$, apply a joint test $\Phi$
to the $r$ positions and their color and plane labels. Concretely,
replace each monomial by its test value on that list, averaging
over permutations. Equivalently pair the ordered coefficient
tensor with the symmetric test and divide by $r!$. Call this
operation $[r,\Phi]$. At $r=0$ use $\Phi=1$. Retain the
absolute coefficient norm on the two ordered odd lists, with
weight $R>0$ per occurrence and the full gauge norm $\mathcal A_s$.
Call it $\|\cdot\|_{\rm odd}$. The scalar
$\langle O\rangle$ denotes the original reading with the
observations integrated, embedded as a constant density.
Keep $E$ of series (3) with its sign and coefficient $-a^4$.

For $0<\alpha\le1$ take $\|\Phi\|_\infty\le1$ and Hölder
constant at most one in the maximum of the physical site
distances, at each fixed list of components. Define $\epsilon$
as the right side of series (4), second line, with fixed radii
large enough for the color sums below. For each fixed $r$,
$$
 \boxed{\displaystyle
 \sup_\Phi\left\|[r,\Phi](H^0-E\langle O\rangle)\right\|_{\rm odd}
 \le C_{r,R}\,\beta^{5\lfloor r/2\rfloor}
                              [\epsilon+(4aB)^\alpha] .}            \tag{2}
$$
At $\alpha=1$ these are ordinary Lipschitz tests. For every
$\alpha>0$ the right side tends to zero since
$\epsilon\le C a^{1/2}\beta^D$ and $aB\le C a^{5/6}$.
The estimate includes arbitrary jointly smooth profiles with
the corresponding supremum and first-derivative costs.
For the unmodified reading use $\mathcal I_{\rm raw}
=\mathcal I[O\,\mathcal E\exp(\sum_{z\ {\rm cells}}Y_z)]$
from [raw comparison (1)](wilson_cell_contact_dec22.md).
For these tests vanishing whenever **any two curvature arguments
coincide**, (2) holds with $H^0$ replaced by $\mathcal I_{\rm raw}$,
since every term containing a $\mathcal Q_z^0$ then vanishes identically.

There is also a larger class of tests for the unmodified reading.
At fixed odd $r$ the unit supremum bound alone suffices.
For positive even $r$, keep the unit supremum and Hölder bounds
and require vanishing only on the union of the complete pairing
diagonals of the $r$ curvature arguments.
Indeed in [raw comparison (1)](wilson_cell_contact_dec22.md)
each comparison pair is inside a small cell. Moving every pair
to its cell corner changes the test by at most $(4aB)^\alpha$
and the resulting value is zero. The comparison series at this
degree has absolute norm at most $C_R\beta^{5r/2}$, by series
(4) and the factor $E$. This proves the same estimate on that
subspace without imposing any restrictions on the partial
diagonals. At fixed $r$ one may replace the Hölder power here
and in (2) by any common modulus of continuity at $4aB$.

## 2. An estimate summable in the curvature degree

For disjoint pairs of label positions, let $\Delta_i$ on pair
$i$ be evaluation at two points minus evaluation with both
points moved to their common chosen point, keeping both
component labels unchanged. Let $\delta_i$ be the larger
of the two physical moves in the Euclidean metric. The
operators for different pairs commute. Consider tests of
supremum at most one such that, for **every** collection
of disjoint pairs, all fixed other labels, initial points
and new points,
$$
             \left|\prod_{i\ {\rm pairs}}\Delta_i\Phi\right|
                         \le\prod_{i\ {\rm pairs}}\delta_i^\alpha .
                                                                    \tag{3}
$$
The left hand side means the iterated difference of the
single test. We denote this set of tests at degree $r$ by
$\mathcal H_{r,\alpha}$. The same bound with $C$ per pair
is sufficient after increasing the radius in the proof.
It applies, for instance, to the symmetrized tensor product
of functions bounded by one with individual Hölder constants
at most $1/2$, by telescoping each pair of factors. We do
not infer (3) for arbitrarily many differences from one
ordinary Hölder bound.

For any fixed $R>0$, increasing fixed constants in $\epsilon$,
$$
 \boxed{\displaystyle
 \sum_{\substack{r\ge0\\{\rm curvature\ degrees}}} R^r
 \sup_{\Phi\in\mathcal H_{r,\alpha}}
       \|[r,\Phi](H^0-E\langle O\rangle)\|_{\rm odd}
             \le C_R[\epsilon+\beta^5(4aB)^\alpha].}                \tag{4}
$$
In particular there is no shrinking radius on products of
bounded Hölder profiles. The coefficient norm over **independent
fine-site curvature tags** has no such bound by variation §4.
This distinction persists after (1), since its correction is
supported on equal external arguments.

## 3. Proof by keeping both evaluations in each pair

Use the all-order count of
[occupied cells §§1–3](wilson_cell_count_dec22.md) and
[rotations §§1–4](wilson_cell_rotation_dec22.md) at the input.
The exact equation assignment in series §3 is unchanged because
both curvature insertions commute with the Grassmann fields.
Write the integrand of (1) as that at $t_z=0$ in series (3)
times the exponential of
$$
                 \sum_{z\ {\rm cells}}(\mathcal Q_z-\mathcal Q_z^0).
                                                                    \tag{5}
$$
For each factor from (5), keep its internal positions $u,v$
and the two component labels at their original positions in
the expansion. Testing its external labels now gives exactly
one $\Delta_i$ at physical points $au,av$ with new point $az$.
Products of factors from (5) give the iterated difference
because their labels occupy distinct slots even when the sites
coincide. The prescribed symmetrization is an average over
these assignments. Nothing changes in the internal transport,
Haar projections, Fourier terms or marked-cell geometry in
taking the difference. In particular use the two internal sites
to mark the cell in both evaluations.

First assign a formal nonnegative price $v$ to each such pair,
in addition to the usual radii on the two curvature slots.
In applying the count to this marked expansion, sum absolute
values **after** the local cancellations of $Y_z^2/2-\mathcal Q_z$
on the isolated one-cell pair from the $t_z=0$ integrand.
This cancellation holds separately for each internal placement
after symmetrizing, since the rotation is the Haar average
in series §1 and the test value is independent of that rotation.
The conclusion remains valid in a product of such isolated pairs
with the other marked pairs. There are no differences on the
canceled slots. At degree $p$ on a cell, recording which pairs
come from (5) costs at most $2^p$, already allowed by enlarging
the fixed coefficient radius. Thus the proof of the count
applies with $t_z\mathcal Q_z$ replaced by the marked pairs at
price $v$.

At $v=\beta^{-5}$ the sum of these absolute majorants is bounded
by $C_R$. For (2), the terms without a marked pair give the
original $t_z=0$ estimate, hence at most $\epsilon$ with the
fixed radii. For $k\ge1$ marked pairs keep one difference on
the test and expand the other $k-1$ into their two evaluations.
This costs at most $2^{k-1}(4aB)^\alpha$. Remove their weights
at cost $\beta^{5k}$ and use $k\le\lfloor r/2\rfloor$. This
proves (2).

For (4) pay $v=(4aB)^\alpha$ by (3). This is below
$\beta^{-5}$ eventually. Every collection with a marked pair
therefore gains at least $\beta^5(4aB)^\alpha$ relative to the
bounded majorant. The remaining terms have the same price
$\epsilon$ as above. The estimates are sums of majorants by
degree independent of the individual test, so taking the
supremum separately in each degree is permitted. This proves
(4), including all assignments to $O$ and the mixed contact.

Both results are local distribution estimates on the indicated
sources and domains. They use neither a bound on the smooth
unsubtracted scalar moments nor a fitted value for them.
They do not identify the physical composite renormalizations,
control every current collision or construct the interacting
massless trajectory.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
