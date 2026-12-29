# The two original antiperiodic Ward tests on the positive sequence

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e66fb8616ac367260cff3679c71cb8546f0efd82).

## 1. Conclusion and quantifiers

Use the prescribed antiperiodic local condition
[Spin §5](../../milestones/overlap_spin_1_12.md) and
[Ward (1)–(4)](../overlap_adjoint_20261205/overlap_antiperiodic_ward_dec25.md)
at the **actual** bare coupling of [Start](start.md).
One can fix a single rational $r=\rho_0$ as there and
a single smooth nonnegative weight $\varphi$, positive on
the interior of $K_r$, such that at every sufficiently
large selected fixed period $d$, both for $f=\varphi$
and for $f(y)=\varphi(y/d)$, the following hold.

Use the normalizations
$$
  \bar c_i=a^{-7} c_i,\qquad
  \bar s_i=a^{-8}s_i,\qquad
  \bar\tau_i=a^{-8}\tau_i,\qquad
  \bar\delta=a^{-15}\delta,\qquad \bar P=a^{-16}P.
$$
Write $E_N$ for a cost bounded on a fixed terminal
plateau by $C_{\epsilon,d}\exp(C_{\epsilon,d}N^\epsilon)$
for every $\epsilon>0$. Fixed sums and products can
change the cost. For all sufficiently late cutoffs on
the selection below and $0\le m\le a\rho$,
$$
 \begin{split}
  |\bar\delta(m)|^{-1}&\le E_N,\\
  \left|\mathfrak m(m)/a\right|
    &=|\bar P(m)/\bar\delta(m)|\le E_N\,m/a,\\
  \left|\mu_0(m)/a_0^1\right|&\le C_d(1+n)m/a .                    \tag{1}
 \end{split}
$$
Here $n$ is original depth as in [Transport](transport.md).
The middle expression uses the two fitted rows with
the original central differences and **full** defect.
The last is the signed scalar of the full original
local logarithm, measured in its physical units.
In particular both vanish in the limit on Start (1).
The cutoff can be taken far enough in each terminal
plateau that the products on the right with $\rho$
are as small as prescribed, since $\epsilon<\theta/2$
is available on that plateau. Details on selecting
these cutoffs with fixed tests are in §6.

This is a residual argument of the type in
[B08 §§3–4](../../milestones/B08_refinement_1_1.md).
The original massless solution with all three exact
fits remains the reference. On the positive sequence
we keep its coupling and the deterministic calibration
of all measurement kernels. We do not assert exact
massive C16 equalities. We prove agreement at zero
in the limit on this shrinking neighborhood. The
bounds do not give a uniform inverse for the Ward
map on a fixed mass interval.

## 2. Upper bounds and a common physical test

Use [Scalar (1)–(4)](../overlap_adjoint_20261205/overlap_charged_scalar_dec25.md),
[Log §§2–3](../overlap_adjoint_20261205/overlap_window_log_dec25.md)
and [Ball §§1–4](../overlap_adjoint_20261205/overlap_charged_ball_dec25.md)
in the original prescription with the spin specialization of
[Criterion §§2–3](../overlap_adjoint_20261205/overlap_spin_criterion_dec25.md).
The mass unit is
$$
 b_n=a_0^1 l^{-4n}c_{n,0}\asymp a/(1+n),\qquad
 U=m/b_n .
$$
Indeed $l^{3n}/c_{n,0}$ is comparable with
$\beta_n/\beta_0$ by Log. Ball (5) gives
$|U|/2\le|\mu_0(m)/a_0^1|\le 3|U|/2$ on a fixed
smaller disk. This uses the actual projected logarithm
after all induced terms, with the full line division
of [Action (4)](../overlap_adjoint_20261205/overlap_charged_action_dec25.md).
It proves the last assertion in (1). All fixed kinetic
and line tests on a weak chart at a fixed level also
have changes tending to zero after removal of the
field-independent vacuum scalar. For example on a
fixed output the absolutely convergent increments of
Ball (1)–(2) and their regular derivatives have size
$O_d(|U|)$ by the zero constant term in the difference.
Bounds here are for fixed charts and the derivative
orders in those estimates.

We detail how to use the fixed-profile bounds for
Ward (1), whose probe is at **one** site. For the
uncut microscopic law, average a simultaneous lattice
translation of the two entries with any fixed smooth
probe weight $w(y)$ of integral one supported in
a sufficiently small ball around zero. Use
$a^4 w(y)/\sum_{y'}a^4w(y')$ so this step is exact
at finite $a$. In physical coordinates the resulting
two-profile kernel is
$$
           w(y) f(x-y)/\sum_{y'}a^4w(y') .                          \tag{2}
$$
Both points use a consistent lift. This equality
uses translation of the **bare** law after integrating
the probability kernels. Passing a seam gives the
usual spin transition on the corresponding argument.
For the barred divergences sum by parts first, so
$f$ in (2) is replaced by the negative centered
difference quotient of $f$ in direction $\mu$ in
physical units. This converges to $-\partial_\mu f$
with error $O_d(a^2)$ in every fixed smooth norm.
Both supports stay separated, including the few
lattice steps of the clovers and the difference.
One may fix $w$ for each of the two distances.

Such smooth kernels have absolutely convergent
separated tensor expansions with the sum of products
of any fixed finite smooth norms bounded by a higher
smooth norm. For example multiply by disjoint-support
cutoffs in the two variables identically one on the
respective projections and expand on larger rectangles
in the eight variables. Integration by parts gives
summability with all the indicated fixed powers.
Finite partitions allow several disjoint rectangle
pairs. This also proves passage to limits for (2)
with its varying difference quotient by the fixed
bounds for separated products.

Use $a^{-7/2}F_p\lambda_\alpha$ on each leg. For
the original centered fields its coordinate map at
reference is precisely $B_n$ of Transport (1), by
[Matching (1)–(2)](../overlap_adjoint_20261205/overlap_current_comparison_matching_dec26.md).
At nonzero mass retain the same profiles and matrices.
There is no cross unit contact on these supports,
and the two physical legs contribute a common
$1-m$ relative to the centered insertion by Action (3).
On the disk in $U$ of Ball (4), at fixed period the
two reference insertions with any number of mass
labels have a uniform normalized bound for the
complete analytic sum on a smaller disk. Indeed
the pure mass scalar cancels. A single odd current
with any number of mass labels has no scalar, and
any local jet involving both currents evaluates to
zero since their supports are separated. This includes
the possible mixed scalar jet of Ball §3. Any microscopic
preimage local in both profile arguments is zero
for the same reason. Thus restoration of contacts
leaves exactly the unsubtracted separated integral.
The bounds for unit-norm profiles give the product
of their norms by multilinearity. These observations
apply on (2) as well.

Write $R$ for any of the six barred readings. By
Cauchy's estimate on this disk, Transport (1) and
the bound on $a/b_n$,
$$
           |R(0)|\le E_N,\qquad
           |R(m)-R(0)|\le E_N m/a .                                \tag{3}
$$
These are upper estimates. Isolated finite-regulator
zeros in the bare gauge coupling alone would not
suffice for the lower bound in (1).

## 3. The two scalar factors at zero mass

Let $\chi_\eta=P_\eta\gamma(F)X$, $\eta=\pm$.
In the original reference coordinates the map $B_n$
on these two Weyl spinors is scalar separately,
say $b_+,b_-$. We use $b_\eta$ only for these field
factors, distinct from the mass unit $b_n$.
To check the assertion, charge modulo four fixes
the incoming Weyl space. Its endomorphisms consist
of the scalar and the three spin matrices of the
corresponding duality of two-forms. The diagonal
even sign flips separate the three complementary
plane pairs, and have no invariant plane. Within
one complementary pair the proper exchange of
the planes selects just the indicated duality.
Proper signed permutations relate all three pairs.
Thus the space of equivariant Clifford contractions
has dimension one, generated by $\gamma(F)$.
This argument applies to both signs, using the
equivariance of the original placements of
[Hierarchy §4](../overlap_adjoint_20261205/overlap_antiperiodic_hierarchy_dec25.md).
It applies as well to changes to any one fixed
finer reference level. By Transport,
$|b_\eta|+|b_\eta|^{-1}\le E_N$.

At mass zero only opposite input chiralities pair.
Consequently
$$
       \bar c_2(0)=b_+ b_-\,C^{d,n}(f),                             \tag{4}
$$
where $C^{d,n}$ uses the original reference spinors
in (2) with the same $\ell_2$. Define $D_\eta^{d,n}(f)$
with the same reference spinors, using instead the
$\ell_1$ trace of the physical centered divergence of
$\gamma_\mu\chi_\eta$ against $\chi_{-\eta}$.
For these definitions the physical difference acts
also on the tensor kernel by summation by parts.
At fixed $d$ the three functionals converge on smooth
tests under the selected massless hierarchy. They
have the corresponding four-space limits for fixed
local profiles. Denote these limits by $C^d,D_\eta^d$
and $C^\infty,D_\eta^\infty$. The needed uniform
bounds and translation rule are those of
[States §§1–3](../overlap_adjoint_20261205/overlap_antiperiodic_states_dec25.md)
and Matching §3. In particular the choice of normalized
$w$ drops out.

We need the factor multiplying $D_\eta$, because
$T_\mu$ itself is not $\gamma_\mu\chi/2$. Use the
**bare** vector $\hat u$ in
[Conservation (11)–(17)](../overlap_adjoint_20261205/overlap_supercurrent_separated_dec25.md)
for each chirality of the input letter. Take the
original ratio $l$ sufficiently large. Dividing by
$\hat u_1$ there gives
$$
  S_\mu^\eta+\alpha_\eta T_\mu^\eta,\qquad
   |\alpha_\eta|\le1/4,\qquad
  S_\mu^\eta=\gamma_\mu\chi_\eta-2T_\mu^\eta ,
$$
where the superscript on $S,T$ specifies the chirality
of $X$ before the odd Clifford multiplication. Indeed
$|k_1|\ge1/2$, $\hat u_1=k_1+O(1/l)+o(1)$ and
$\hat u_2=O(1/l)+o(1)$ there. The coefficients are
independent of the tests.

For clarity the divergence of this vector with a
probe in our normalization has error at most
$E_N\exp(-c n)$ at fixed $d$. In reference units
the vector has length at most $C\|B_n\|$, and its
direction is exactly the normalized current in
Conservation (12), up to phase. This follows also
by multiplying out the factors in (14)–(16) there,
since only a common scalar is removed. The probe
costs at most $C\|B_n\|$. Use (12) on the separated
tests of (2) and include the $O(a^2)$ difference
error of §2. The exponential estimate extends to
(2) because the constants in that proof are
bounded by a product of fixed smooth norms on
fixed separated supports. Equivalently, on the two
Fréchet spaces of smooth profiles supported on
those fixed compacta the rescaled bilinear forms
in (12) are pointwise bounded. Uniform boundedness
in the second argument and then Baire in the first
give one common seminorm estimate. Explicitly the
closed sets of first arguments for which the bound
in the second is $k\|\cdot\|_{C^k}$ for all indices
cover the first space. One has interior. Subtracting
two points of that set and scaling gives the product
estimate. Apply this to the finitely many reference
probes. No estimate uniform in growing period is used.

Take the fixed-period cutoff subsequences also for
$h_\eta^{d,n}=(2-\alpha_\eta)^{-1}$. These numbers
stay in the disk $|h-1/2|\le1/14$ and converge
to $h_\eta^d$. Combining the last two displays gives
$$
 \frac{\bar\tau_1(0)}{b_+b_-}
       =\sum_{\eta=\pm}h_\eta^{d,n}D_\eta^{d,n}(f)
                      +O_d(E_N e^{-c n}).                          \tag{5}
$$
Here and below $c$ can decrease. The same product
$b_+b_-$ occurs in **both** terms. Charge and the two
trace maps give $\bar c_1(0)=\bar s_2(0)=\bar\tau_2(0)=0$
by Ward (4). No assumption that $b_+=b_-$ is needed.

## 4. Why the limiting tests are nonzero

Let $H^d=\sum_\eta h_\eta^d D_\eta^d$. We first obtain
a *pair of separated smearing profiles* near the time axis
at a small fixed scale on which $C^d$ and $H^d$ are nonzero
for every sufficiently large selected $d$. This uses no
estimate at separations of order $d$.

Use [Distances (2)–(5)](../overlap_adjoint_20261205/overlap_short_distance_dec25.md)
in the original four-space selection, with the field-order
conversion of [Phase §1](../overlap_adjoint_20261205/overlap_current_phase_dec25.md).
Choose smooth nonnegative profiles in two sufficiently small
balls around $\pm e_4/4$. Use $\chi$ at the two ends,
and for each divergence take the negative derivatives of
the first profile. At the free level the $C$ trace is a
nonzero multiple of $y_4 |y|^{-8}$ at relative position
$y$. The two divergence traces are **equal** nonzero
multiples of $|y|^{-8}$ with the same sign. Indeed Ward
(6)–(7) gives the two-point matrix proportional to
$\slashed y C^{-1}|y|^{-8}$ with a nonzero coefficient.
The two chiral projections give half the vector trace
each, since the trace with $\gamma_5$ and two gamma
matrices vanishes. Now
$\sum_\mu\partial_\mu(y_\mu |y|^{-8})=-4|y|^{-8}$.
A common nonzero field normalization or order sign
does not affect these conclusions.

Place the profiles at a sufficiently high fixed original
level $q$ as in Distances. Multiply the physical derivatives
by $a_q^1$ when applying (5) there. The errors tend to zero
as $q$ increases, so the first test and every combination
of the two latter tests with $|h_\eta-1/2|\le1/14$
are bounded away from zero in those units. The change
back to the original reference multiplies all three
tests by a common nonzero scalar, since the two chiral
changes are scalar and their product occurs each time.
The extra conversion of the physical derivative is
also fixed and nonzero. Take $q$ large enough that
the entire relative support has spatial radius less
than $r/40$ and its time separation is less than
$r/10$, with a positive time gap. The two profiles
can be taken in balls of radius less than a tenth
of their time separation. Keep this $q$ and these
profiles. By convergence to the selected four-space
functional the nonvanishing persists at every
sufficiently large selected period, uniformly over
the indicated compact disk of coefficients at this
one pair of profiles.

Here is the continuation needed at a **fixed period**.
We include the argument because a statement about
conservation in infinite volume does not give a lower
bound for a test in the middle of a growing side.
Use the massless limiting reflection positivity at that
period, with both parities, of
[Current (4)](../overlap_adjoint_20261205/overlap_gram_current_dec25.md)
and Hierarchy §1 item 4. Use the plane there as origin
of time. There are no auxiliary tests. This gives the
required inequality for the original reference single
currents a fixed positive physical distance from both
boundaries. Continuous
simultaneous translation for the separated singles
follows from the exact bare translation and the
uniform separated bounds by approximating real
shifts by mesh shifts. The two-point forms are smooth
in translations of smooth profiles by the same
bounds, with derivatives acting on the profiles.

Put finitely many spinor tests $F_i$ in a time strip
$|t|<e$. We can use as the first member of a desired
ordered pair the reflection of a test since reflection
is an invertible antilinear operation on these fields.
Let $T_s$ be time translation, $\Theta$ time reflection
and define on $2e<t<d-2e$
$$
 K_{ik}(t)=
 \omega_d\!\left((\Theta T_{t/2} F_i)(T_{t/2} F_k)\right).
$$
By translation the kernel on times $s,t$ in
$(e,d/2-e)$ has entries $K_{ik}(s+t)$ and is
positive semidefinite. Every scalar quadratic form
$k$ in $K$ has $k^{(2j)}\ge0$ for all $j$. In fact
apply the kernel inequality to the forward difference
of order $j$ on both arguments at equal times and
divide by the step to power $2j$ before taking its
limit. The same argument with orders $j,j+1$
gives
$$
    |k^{(2j+1)}|^2\le k^{(2j)} k^{(2j+2)} .
$$
On a compact subinterval with room for shifts
$\pm b$, Taylor expansion through order $2j+1$
at $t$ has nonnegative remainders at both endpoints
because $k^{(2j+2)}\ge0$. Adding yields
$$
  0\le k^{(2j)}(t)\le
    (2j)!\,b^{-2j}\{k(t+b)+k(t-b)\}/2 .
$$
These estimates give local factorial bounds on all
derivatives and hence real analyticity by Taylor's
theorem. Polarization gives it on every entry. No
finite-cutoff positivity, pointwise field or spectral
gap is involved.

Apply this to the two tests just found. On a separated
pair of profiles $p(x),q'(y)$ the relative weight
for the undifferentiated reading is
$\int p(y+z)q'(y)\,dy$ at $z$. Translation invariance
gives this formula also for the divergence reading
with the derivative on the weight. One can see it
before the limit by a mesh sum in $y$, using the
smooth kernel bounds of §2. Thus shifting the two
times oppositely gives precisely the corresponding
translation of this relative weight. Include the
derivatives among the $F_i$. The value of either
functional on these translates is analytic while
the two strips fit in the two halves. This interval
contains the original separation and all times close
to $r$ and $rd$. Choose $e$ between the radius of
the small profiles and half the original separation.
The shifted relative supports at times near $r$ and
$rd$ lie strictly inside the corresponding balls.
Since the initial value is nonzero, the function
cannot vanish on any of those open intervals.

In particular each of
$$
  C^d(\varphi),\quad H^d(\varphi),\quad
  C^d(\varphi(\cdot/d)),\quad H^d(\varphi(\cdot/d))                 \tag{7}
$$
is a nonzero continuous linear functional on the
real smooth tests in the interior of $K_r$. This
remains true on tests supported off any specified
finite set. To see the latter, choose a smaller
target time interval avoiding the finite time
coordinates, first multiplying them by $d$ for the
scaled reading. Partition each initial small profile
in time into arbitrarily short pieces. At least one
pair of pieces gives a nonzero initial value for
the functional in question, by bilinearity, also
with the derivative on the partitioned profile.
Translate this pair so its full relative time support
fits inside the smaller interval. Analyticity gives
a nonzero value for some such shift. The spatial
radius is unchanged and the spread in relative
time can be made arbitrarily small. For the scaled
case rescale the resulting test back to $K_r$.

## 5. One common weight

Choose the small rational $r$ before the minimum
side and the massless target, with the strict
inequalities of Ward §§3–4. Increase the minimum
side so there are interior mesh points at both
distances. In the massless target selection make
the countable exclusions of Ward §4 for **all**
nonnegative rational mesh weights with nonempty
support in this ball, including both distances
and all specified regulators. This works because
each admitted finite choice satisfies Ward (9).
We use the fixed-period tail at which the preceding
sections apply.

For precision one can require the single smooth
weight to have rational values at every rational
mesh point. Start with a smooth bump positive on
the interior of the ball and zero outside. Enumerate
the functionals (7) over the countable selected
periods and enumerate the rational interior points.
At step $j$ first arrange nonvanishing of the next
functional by a real smooth perturbation supported
in the interior away from the finitely many already
fixed points. This is possible with arbitrarily
small coefficient by §4. Then set the value at the
next point to a sufficiently close positive rational
using a bump avoiding the earlier points. Protect
the finite nonvanishing conditions in this step.
Make the total change at step $j\ge1$ at most
$2^{-j-2}$ times the original bump pointwise,
and at most $2^{-j}$ in $C^j$. Each perturbation
has compact support in the interior so both bounds
are possible. For each earlier functional $i<j$
also make the change of its value at most $2^{i-j-1}$
times the modulus achieved at its own step. All
requirements at a step are finite. The smooth limit
has all the required strict properties. On boundary
points the value is zero. In particular the normalized
values on the separate comparison family of
[Calibration §1](../overlap_adjoint_20261205/overlap_antiperiodic_calibration_dec25.md)
are rational as well. This construction is existential.
It provides no computable table of lower bounds.

## 6. Division and the choice of cutoffs

Only the **original massless** subsequences are needed
to choose these tests. For clarity, fixed-period positivity
there can be taken from
[Hierarchy §1](../overlap_adjoint_20261205/overlap_antiperiodic_hierarchy_dec25.md)
and [Volume §4](../overlap_adjoint_20261205/overlap_antiperiodic_volume_dec25.md)
on the separated original fields. The test in §4
uses the fixed-order physical currents throughout. Take the countable
subselections for the original fields, the fixed $q$
transports of Distances and the two coefficients in (5)
before carrying out the remaining plateau choices of
Common. All further selections preserve the limits.
In particular the weight is fixed once, independently
of the eventual candidate cutoffs in each plateau.
For each retained $d$ use both distances. By (4)–(7)
there is $c_d>0$ such that eventually
$$
  |\bar c_2(0)|,\ |\bar\tau_1(0)|\ge c_d |b_+b_-|.
$$
The error in (5) tends to zero by Transport. This
implies $|\bar\delta(0)|^{-1}\le E_N$ and $\bar P(0)=0$.
Equation (3) gives changes of at most $E_N m/a$ in
both polynomials. Take the onset so that even
$E_N\rho$ times the inverse initial margin is below
$1/2$. Division proves (1). In particular the full
local mass and the Ward mass both approach zero
along the same sequence, with the bound on the latter
also at most $C_d E_N|\mu_0(m)/a_0^1|/(1+n)$ by
Ball (5). No Taylor expansion of the quotient at a
putative interacting zero with a presumed uniform
slope is used.

Include these onsets and the desired residual
tolerances for finitely many periods at a time in
[Selection](selection.md). No volume uniformity of
the analytic radius in §2, nonzero tests in §4 or
constants $c_d$ is needed. The result uses a single
admissible smooth weight. It makes no assertion
for every weight in Spin §5 or for a distance sent
to zero with the mesh.
