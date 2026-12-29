# One measured coefficient with the same massive sea

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3440473a3b3fde16615456e17d7ae9a1840252b9).

Use [Test §§1–3](../overlap_e08_same_source_coincidences_20261229/test.md) and
[Measurements §§1–2](../overlap_e08_same_source_coincidences_20261229/measurements.md), with (1)
of [Mixing](mixing.md) and [Products](products.md)
at the physical positions. In particular use the
same **full** list, nested square budgets, shared
births and incidence factors. This section is at
a fixed stop $t$, incidence scale $q$, physical
period $d$ and fixed orders. Put $x_l^*=a_0/a_l$,
$M=x_N^*$, $H_l=M/x_l^*$ and $y=x_N$ in the
notation of Test. Here $x_N$ is the scheduled
inverse coupling. On a terminal plateau $y$ and
$N$ are comparable.

Use the real masses
$m_\sigma=a\rho u_\sigma$, $1/2\le u_\sigma\le3/2$,
with the notation of Mixing §1. Only
$u_+=u_-=1$ is used in the trajectory. By a fixed
enlargement of constants the estimates of
[Analytic](../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md) and Products apply on
$|u_\sigma|\le4$. The extra room follows by
starting their positive-majorant inductions at
$8\rho$ instead of $2\rho$. The estimates
$P_N\rho\to0$ permit this at every fixed order.

Let $U_{\lambda,m}(L)$, $V_m(L)$ and $\mu_{\lambda,m}$
be the signed assignment, the unmeasured output,
and the Haar coefficient of Measurements, respectively.
The letter $L$ here denotes the physical list.
Use the true unmarked means at these masses
in $\mu_{\lambda,m}$ and in every centered difference,
also for the two columns at one site. With the
original constants allowed to depend on the
fixed data, we have
$$
 \sum_\lambda\|U_{\lambda,m}(L)
               -\mu_{\lambda,m}\otimes V_m(L)\|_{\rm TV}
                         \le C e^{-c y^{1/40}} .                   \tag{1}
$$
The sum is **outside** the norm of an assignment.
One does not split raw powers which are to cancel
inside its physical coefficient. The test within
an assignment is a joint bounded Borel test on
the measured and retained arguments. We include
below the estimate on a chiral derivative of (1).

## 1. Elementary incidences

Use [Paths §2](../mass_gap_d01_vanishing_sea_mass_20261229/paths.md). Replace $D_m$ by $D_A$ of
Mixing for the auxiliary real parameters. The
exponential subtracting the square on the whole
equation list uses $F D_A C^{-1}F^T$, where $F$
is the measured row **before** applying the
equation. Thus the corrected self-pair is zero
and every mixed incident entry is original,
including $F C^{-1}B_t^T$ on the output.
No birth is placed on an equation. More explicitly
use [Contacts (1),(2)](../overlap_adjoint_20261205/overlap_breaking_multiple_contacts_dec28.md)
with original physical polarizations $\theta$.
The last factor in (2) becomes
$$
         \Phi(U_A\Psi;S(\theta+r+z)).
$$
The other displayed exponentials are unchanged.
Indeed apply the unit contact rule of Mixing §1
to the remaining ordinary sources after the
equation shift. This argument is on the polynomial
before division. For positions specified in
unscaled centered units take the corresponding
polarizations with $S^{-1}$, including in their
incidences. Contract internal original slots once
as in Mixing (1). The two conventions agree under
that change of variables. This deals in particular
with collisions of the added local terms in
Mixing §5. Raw products follow by the same
triangular inversion of Test.

The wave columns preserve the spin projections.
On the retained exterior coordinates the final
$S$ is a bounded output map, and differs from
identity by $O_{t,d}(a\rho)$. An exterior
multiplication on the output before moving that
map past it has the inverse factor on that
letter. The coefficients of any fixed number
of such changes are bounded also on the indicated
complex disks. None changes the spatial decay
of the corresponding columns.

## 2. Estimates on histories used in the proof

We detail which charge bounds are actually needed.
For $u_\sigma$ real in the stated box
[Source (5)–(6)](../mass_gap_d01_vanishing_sea_mass_20261229/source.md) holds with weights
$\prod_{\ell\in S'} m_{\sigma_\ell}$ on each
appended set $S'$ of lines. This follows from
exactly the same coefficient of the **square**
of each line strength followed by Cauchy–Schwarz
in nonnegative weights. It applies to any
specified rows of the composed columns, including
those inserted at other levels on the same
history. At fixed appended set the vacuum used
in the proof of the norm identity is still the
original filled state with those lines occupied.
The final division is by the one integrated
massive vacuum. In estimates of the integrated
positive readings the unmarked numerical
exponent of Analytic §3 cancels exactly.
Gauge rotations preserve the appended mass.
This proves the needed positivity estimates
without assuming an identity equating the
massive vector norm to its complete-line reading.

Here are three consequences.

* **Long bonds.** Use [Links (1)–(2), §2](../mass_gap_d01_vanishing_sea_mass_20261229/links.md)
  in [Passage §§2–4](../overlap_adjoint_20261205/overlap_microscopic_marks_passage_dec26.md)
  with [the shorter choice (3)](../overlap_adjoint_20261205/overlap_coincident_marks_source_dec26.md),
  namely stretch $\lceil y^6\rceil$,
  group distance $\lceil y^4\rceil$. The length
  cap in Links is $y$ and the separated derivative
  test only needs $y^{1/32}$. The hit from the
  remote groups is still at most
  $C y^{2+\alpha}(c y^4)^{-\lambda}$ in the
  notation of Links, and the crossing tail
  $e^{-c y^4}$ pays the group losses through
  $y^2$ groups. The count in Passage (4) and
  eight reserve lists cost $O_P(y^5)$ in length.
  For unequal masses a differentiated matrix is
  sandwiched by $S$, costing a fixed factor per
  differentiated part. The perturbation of the
  free inverse identity has row sum at most
  $C a\rho y^{1/32}$ from $D_A-D$. The free
  trace still vanishes since its color generator
  is traceless. Long tails and equations between
  boxes have the same localization. The new
  single-pair scalar is paid by Links (1), also
  for a single signed component, using the two
  directions of Products (1). These bounds give
  the price $y^{-1/16}$ per good derivative.
  The independent conditional laws in Passage
  are still gauge laws. Thus the replacement
  error on a private stretch with a fixed number
  of original coordinates and the entire output
  is $O_P(M^{-P})$ in variation for **every** $P$.
  As there, the marginal of all unreplaced
  arguments is exact. For a repeated traversal
  the same Haar matrix is used each time.

* **Actions and inspections.** In
  [Actions (1)](../overlap_e08_same_source_coincidences_20261229/actions.md) the selection of
  charged blocks in [Cuts §2](../overlap_adjoint_20261205/overlap_breaking_multiple_cuts_dec28.md)
  is **empty**. Use just the estimate preceding
  “Removing connected terms” there. On each
  doubled factor include the pure mass
  increments from Products (1) at every step.
  The new one-step hit is at most
  $P_N\rho/x_l^*$. It is smaller than any
  fixed inverse power of $y$. In particular it
  fits the $y^{-4}$ allowance and the geometric
  hit sum, with the same inspections, the zero
  lengths on the extra fixed sites and the same
  $y^{-C}$ radii divided by Cuts (2). Raw mass
  factors at the top belong to the one ordered
  list before absolute majorization. For a
  repeated coordinate use the exterior rule on
  that list. Multiple incident faces use
  [Startup §2](../overlap_adjoint_20261205/overlap_breaking_multiple_start_dec28.md).
  First-order constants and the fixed powers in
  the radii can be enlarged. The bounded number
  of added levels and the powers of $y$ are as
  in Cuts. At a required failure use
  [Mixed §1](../overlap_adjoint_20261205/overlap_reconstruction_windows_dec27.md)
  on both readings. Adding the tiny hit to
  its scaled sum preserves the slack and
  $e^{-2\mathcal S}$ in Actions (1). No
  survival of charge after multiplying by
  a mass insertion is needed. The subsequent
  ordering, deletions, displacements and output
  multiplications in Actions §1 are operator
  identities with the same row sums. In
  particular the price $M^{(-5/2+\epsilon)j}$
  for prescribed fine adjoints comes from
  the columns, not from chiral cancellation.

* **A small gauge average.** We need
  [Gauge (2)](../overlap_adjoint_20261205/overlap_reconstruction_gauge_dec27.md)
  including the auxiliary list there. In Gauge
  §2 use Links (1),(2) for the fine probes until
  the auxiliary level. Here the separation is
  $\lceil\sqrt y\rceil$ and **only**
  $C_*y^{1/5}$ groups are used, with length
  cap $R=\lceil y^{1/32}\rceil$.
  The large-scale hit is at most
  $C y^{1/5}R^\alpha(c\sqrt y)^{-\lambda}$
  before the fixed logarithmic losses. The
  single scalar still costs at most the
  polynomial in Links (1) times $\rho$.
  The remaining norm through the level $s$
  of Gauge §2 is
  $C(n+q)R^\alpha H_s^{-\lambda}\le M^{-1}$
  in those units, since $H_s\ge\sqrt M$.
  Put the added pairs at $s$ at radius $y^{-8}$
  as there. The same additional mass hit fits
  the $y^{-4}$ bound. This proves Gauge (3),(4).
  Use its derivative computation with the
  perturbation just verified for the long
  bonds. The crossing loss at this group count
  has logarithm $o(\sqrt y)$ and the $M^{-6/5}$
  estimate there on a hit of a column is
  unchanged. This gives Gauge (5), hence
  the Haar error of Gauge (1) on stretches
  $\ge y^{4/3}$.

  For a shorter stencil use the held-list
  calculation of Gauge §4. The first cover
  exponent $y^{-2/5}$ on $O(1+y^{4/3}/b_N)$
  balls still costs $M^{o(1)}$. The steps to
  full exponent use the same rooted estimates
  with the smaller exponent on this gauge
  occurrence, paying mass hits from their
  ordinary spare cover. On the rest of the
  interval the linear total-root multiplier is
  $C_j L^{-3}$ plus at most $P_N\rho/x_l^*$,
  by rooting at that one occurrence. The latter
  is absorbed into the pre-ratio constant,
  with its factor $L^3$ allowed on the plateau.
  Thus the single residual on reaching
  $M^{1/5}\le H_r\le M^{1/4}$ costs
  $C M^{-1/2}$, **also** for the accumulated
  scalar minus the true mean by evaluating
  its remaining linear increments. For
  separated sites in Gauge §4 the same cover
  connects both representatives, even with
  intervening mass hits. This gives the same
  $e^{-y^2}$ error at the two small radii,
  then Gauge (7) by the restoration with
  radii $M^{1/4}$. The near-pair count and
  Cauchy–Schwarz on the whole centered square
  in Gauge §5 are now unchanged. This proves
  Gauge (2) and [Averages (3)](../overlap_adjoint_20261205/overlap_breaking_multiple_averages_dec28.md)
  with the true means. The argument includes
  the connected walks there.

## 3. Releasing a single physical group

At a common successful cut $s$ use [Common (2)](../overlap_e08_same_source_coincidences_20261229/common.md)
for the pure exponent of every nonempty physical sublist.
Sum its massive coefficients, with the actual lower
subtractions, **before** taking variation. By Products
(2)–(3) every new subtracted scalar above $s$ is summable.
Below $s$ the finite changes to the jets cost at most
a fixed power of $x_s^*$, since the positive mass
degrees with a jet are bounded in number. The same is
true for the change of the translation correction
by Products §4. Together with (4) of Mixing and
its final substitution this proves
$$
   |S_s(B)|+\sum_o\|G_s^o(B)\|_{\rm reg,pack}
                        \le C (x_s^*)^{A_0}                        \tag{2}
$$
for **every** physical sublist $B$, with the test
partitions, derivative costs and final reserve of
Common §§2–3. Here $E_N\rho$ is bounded, even
when it has to be multiplied by any fixed polynomial
in $N$. At the top the entire bare expansion of
the physical terms, excluding the sea, costs at
most $M^C$ in absolute value with the truncations
of Common §4. For the added local terms this follows
from (2) of Products, the fixed number of nonempty
projections, (3)–(5),(7) of Mixing and the raw
lifts. The higher scalar terms only occur after
the stated extraction. The largest powers need
not be uniform in the list.

When an inspection succeeds, cut the physical
positions as **one** group. All mass occurrences
are on the background side until joined to a
marked term. In particular there is no requirement
that a mass position avoid the other windows.
Here are details of the comparison in Common §4.

1. Take the same radii $\exp(-y^P)$ for a bounded
   number of physical and held-list labels. On
   a term with at least one of these labels the
   per-hit cost of a further pure background
   companion is at most $P_N\rho/x_l^*$.
   This follows before any scalar is used in
   a subsequent step, by Products (1). Sum
   such companions by Analytic (1), keeping
   the unused cover for the held variables.
   Thus the tiny-radius estimates and their
   required slack hold at each step. The pure
   numerical exponent on the whole volume
   has already canceled in the normalized
   coefficient. It is **not** estimated at
   the small external radii.
2. Keep the original positions on both ends
   of every term involving the physical group
   and a window. Its connecting cover is still
   at least $c x_l^*/b_l$ in the notation of
   Common, regardless of intermediate mass
   vertices. A numerical term is tested for
   this condition when extracted. In particular
   a mass-dependent bare field subtraction is
   localized in the external profiles. The
   lifted jets use their original positions
   or the retained shifts. This gives the same
   long-cover error of Common, including the
   costs of undoing the tiny radii. Retain the
   true finite powers of the collar for all
   repeated forces, and the truncations only in
   the absolute errors.
3. On a successful short cover insert the
   regular physical action with (2), leaving
   the same full background **with** mass on
   the remaining history. The equality follows
   by coefficient extraction from the full
   logarithm, pure massive action times the
   exponential of the increments carrying the
   physical variables. The corresponding
   projected action uses the unaltered
   reference charts, frames and slots.
   Indeed the additional unmarked increments
   are operators on the very same profile of
   the unmarked state. One can first use
   finitely many mass names, partition the
   connected terms by whether they carry a
   physical variable, then evaluate their
   ordinary series by Products §3. The regular
   order and the chronological substitutions
   are those of Common. No integration is
   performed with a second density after
   restoring the windows.
4. Use the action estimate of §2, including
   the earlier failures. [Actions (2)–(3)](../overlap_e08_same_source_coincidences_20261229/actions.md)
   sums the tuples with (2), giving (1) of
   Common, for arbitrarily small positive
   $\delta,\epsilon$ there. For a remaining
   centered small gauge average use the last
   bound of §2 in the proof of Actions (4).
   When the degree is at most $y^{1/20}$ and
   $x_s^*\le\exp(y^{1/20})$ the expansion
   cost $\exp(Cy^{1/10})$ is absorbed into
   the gauge error. For larger degree retain
   the unused $2^{-\sum k_i}$ and for larger
   $s$ spend the second failure reserve on
   one extra ratio per level. The first
   inspection exponent $1/100$ in that proof
   again gives $C e^{-c y^{1/40}}$ in the
   **summed** centered estimate.

There is an extra issue with local unpaired
columns or a centered scalar at a prescribed
site. Use [Sites (1)–(4)](../overlap_e08_same_source_coincidences_20261229/sites.md). Before
inspection the odd increments have no scalar
by parity. The even covariance need not have
any exact zero except after centering. The
single-site multiplier in the sum over all
anchors of one distinguished site is at most
$$
 C_j L^{-7/2}+P_N\rho/x_l^* \quad\text{or}\quad
 C_j L^{-3}+P_N\rho/x_l^*
$$
for an odd or even entry, respectively. There
is **no child sum** in this norm. In the
nonlinear terms all other inputs are pure
background hits. At the first push take the
powers of Sites §2 with the same held Borel
column, increasing the first step cost. This
retains the exponents $17/5,14/5$ with strict
slack after delay. In the even case evaluate
the remaining one-site increment all the way
to the empty coordinate. The scalar already
extracted minus its true massive mean is
exactly the negative of this evaluation.
Its norm is bounded by the same geometric
sum on the remaining interval and fixed
terminal evaluation, since the added linear
hit is summable there. This proves (3),(4)
of Sites in their original units. At several
cuts use (2) on the physical group and these
bounds on the isolated sites with the same
inspection balls. A mixed term connecting
different surviving groups pays the displacement
cover until their prescribed release, as in
item 2. Actions uses no charge loss on the
combined list. Thus Sites (2) holds, including
its separate minimum for each output adjoint,
with the same fixed centers. There is no
center at each mass site.

## 4. Applying the estimates

Use the order of Measurements §§2.1–2.3.
The first assertion of §2 here applies also
to the added terms of (1) of Mixing. In the
error only, expand the physical insertions
to the truncated powers in (2) above. Exclude
their fixed number of windows and the slot
positions when choosing the bonds. With
[the forest reduction §§2–3](../overlap_e10_measured_gauge_incidence_20261229/trees.md)
this costs $O(M^{-P})$ for every $P$ after
all absolute weights. The number of applications
can grow as a fixed power of $M$. No new window
is needed for the sea, which was included in
the bond estimate. The unpaired-site mask kills
a direct hit on any short physical letter,
including a letter of a new subtraction, with
all its necessary derivatives. A direct hit in
a tail is included in the errors. None of the
mass terms used in calculating a pure physical
coefficient is an extra external argument in
this rule.

On the original marginal of every unreplaced
argument, rotations and the path tests in
Measurements use only covariance, the occurrence
counts and the unchanged masks. This applies also
to the four-run, six-run and ray reductions.
The scalar branches keep the same site factor
on both sides of a difference. After the free
vertices have been eliminated, §3 gives the
common estimate on the polynomial windows and
[Sites and Count](../overlap_e08_same_source_coincidences_20261229/count.md) in the local site
sums. Consequently the absolute unpaired and
mismatched estimates $C a^{1/4},C a^{1/10}$
of Measurements still hold. Every remaining
ordinary fine half pair has its extra factor $a$.
The independent site classes, repeated traversals
and output adjoints have the counts of the
same proof. This step does not take an absolute
integral of an individual physical divergent
term. The remaining small gauge fluctuation
uses item 4 of §3 after the near-site cost
$M^{-3}(1+y)^C$ of Measurements §2.3. This
proves (1). On deletion of the small gauge
averages the power $M^{-1/20}$ there suffices.

The leading coefficient satisfies
[Vertices (1)–(2)](../overlap_e08_same_source_coincidences_20261229/vertices.md).
Its only new vacuum data are the means just
specified. For the contraction of local columns
the full signed matrix and the absolute envelopes
are bounded as in [Local (5)](../mass_gap_d01_vanishing_sea_mass_20261229/local.md) and
[Table §4](../overlap_adjoint_20261205/overlap_joint_schedule_table_dec26.md), also for
unequal positive masses by Products (1) on
the two signed components. For instance before
averaging the same invariant stencil at translated
sites its unmarked mean is independent of the
site in the root frame. One can apply the
average bound to that mean. The regularity of
a polar choice is never used. The masks on
differences do not occur on a leading mean.
This gives the same limiting local matrix.
The leading gauge averages use the calculation
of [Selection §2](../mass_gap_d01_vanishing_sea_mass_20261229/selection.md).

## 5. A differentiated estimate without a positive complex law

In (1) the derivative of the **difference**
with respect to either $u_\sigma$ at $(1,1)$
also satisfies (1), with possibly smaller $c$.
For the means in its leading term the derivatives
tend to zero faster than every inverse power
of $y$. We give the argument because a bound on
an unmarked mass derivative inside an absolute
microscopic integral could lose a power of $M$.

**Polynomial windows.** First reduce the long
stretches in §4 with the same choices on the
positive real box. The error $O_P(M^{-P})$ in
this step holds also for a derivative. In fact
expand at this step only into the bounded
number of fine slots, truncated force and
chain windows and scalar coefficients of §4.
Differentiation of the ket adds the one
signed pair $a\rho\sum_o Z_\sigma(o)$.
Use it as **two** further specified fine
coordinates in the arbitrary-power estimate
in §2. The extra sum costs at most $C M^4$.
One can choose the free portions avoiding
these additional sites in each error. The
retained marginal in that comparison is
independent of the choice of those portions,
since the unobserved bonds are not read in it.
Differentiation of the vacuum division costs
at most a fixed power of $M$ by the same
two-site estimate without a stretch, using
zero lengths in Links (2). Derivatives of the
finite bare physical coefficients also cost
at most a fixed power by Products and Cauchy's
inequality on the enlarged disks. The same
argument applies to the tails of the force
and chain truncations, with their $e^{-c y^2}$
gains. Hence all these costs fit by first
requesting a larger power. The literal
derivative of the reduced expression can
therefore be used. The rotational identities
used to integrate out free vertices are exact
also to first order.

After these reductions every remaining term,
at fixed sites, depends on the original fine
links only through polynomially many windows
besides the physical insertions, elementary
slots and actual substitutions. This is the
geometry of Measurements §2.1, including the
turn reduction before the count. An arbitrary
number of replaced matrices with their Haar
measure contribute only a norm-one averaging
operator on a test. For an unpaired direction
with a hit, the mask and the sign assignment
are deterministic as before. The paths which
have been canceled or integrated out are not
opened up again. The comparison of pure Haar
terms needs no window bound.

Here is a crude analytic bound sufficient
after that reduction. On $|u_\pm|\le 2$ the
sum of the variation norms of the resulting
**signed integrated** expressions is bounded
by $\exp(C y^B)$ for some fixed $B<\infty$.
This includes the full output at $t$. To
verify it take each bounded external test
at unit norm. Hold the union of polynomially
many fine arguments of the unreplaced windows
in the first push of
[Release §3](../overlap_adjoint_20261205/overlap_reconstruction_release_dec27.md).
Use its outcome norm, or bounded simple
functions on a joint partition of the held
arguments, with no derivative of their Borel
values. Give these marks and the bounded
physical list radii $\exp(-y^P)$ for a
sufficiently large fixed $P$. An initial
cover of a polynomial set, the joint held
marginal and the bounded multiplicities of
the physical stencils cost at most
$\exp(Cy^{P-1})$ on increasing $P$.
One may hold disconnected windows separately,
with one radius per window and polynomially
many inverse radii. No connecting path of
macroscopic length between them is charged
at input. The connected rule for the
ordinary majorant uses the spare hit and
the pure mass companion estimate of §3.
At each of at most $C y$ linear steps even
a fixed power of $1+y$ per step is absorbed
by the original delay $\exp(-y^P)$ before
undoing the radii. For coordinates at the
output and fine adjoints one may instead
expand the finitely many letters back to
fine coordinates in this estimate. Column
entries use the actual substitutions. When
a column is expanded, its fixed fine endpoint
has one ancestral chain of length $O(y)$,
with the alternatives and derivative and
frame windows of the substitution. Those
arguments can also be held at their levels
with the same radii and joint outcome rule.
Equivalently keep the full fine ordered
adjoint until substitution as in Sites §2.
This calculation uses the signed regular
and exceptional expansions through $t$,
without any inspection or the positive
readings at complex parameters. The pure
numerical exponent cancels by Analytic §3
**before** evaluation on the bounded lower
history. The denominator left there is
bounded away from zero in its reference
units. The inverse radii, fixed powers of
$M$ for the assignments, summations and
scalar coefficients, and the finite lower
operations now give the claimed bound.
The estimate for a single true mean follows
by the same argument with an empty physical
list. All these estimates are uniform over
finite outcome partitions, hence give the
stated variation bounds by simple-function
approximation. They also apply to the
analytic difference from the leading
coefficient.

**Real interval.** Freeze one parameter at
1. Test the remaining difference by arbitrary
linear readings of norm one, independently
in every assignment. The resulting scalar
function is analytic for $|u|\le2$. On
$|u-1|\le1/2$ along the real axis its bound
is $C e^{-c y^{1/40}}$ by (1) and the
discarded long errors. On the disk
$|u-1|\le3/4$ use the crude bound above.
Truncate the Taylor series at 1 through
$D=\lceil y^{B+2}\rceil$ with $B\ge1$.
The discarded part on the real interval
costs at most
$3\exp(C y^B)(2/3)^{D+1}$, and its derivative
at the center is zero. The derivative at
the center of the polynomial costs at most
$2D^2$ times its supremum on this interval,
by the polynomial Markov inequality applied
to a real part after phase rotation.
This proves the differentiated version of
(1), by taking the supremum over those
linear readings. The use of an **exponential**
of a polynomial in the crude complex bound
has cost only a polynomial in this argument.

For a short gauge mean with $h\le y^{4/3}$
compare to its value at zero. Through the
level $r$ of Gauge §4 the total-root cost
of the one-site insertion at each step is
at most $M^{o(1)}$ by that calculation.
A term in the new scalar must first meet
a mass hit on this interval, costing
$P_N\rho H_r/M\le P_N M^{-3/4}$.
This includes a hit during the initial
small-cover steps. After the hit the
remaining multipliers are the same
total-root ones. There are $O(y)$ choices.
Thus the change through $r$ is at most
$M^{-3/4+o(1)}$. The evaluations of the
two stopped remainders cost $C M^{-1/2}$
by §2. For larger widths compare both
means to the same Haar mean by Gauge (1).
The real interval argument just given,
applied to these differences, proves the
claim on their derivatives. This also
covers the bounded local stencils multiplied
by their polynomial envelope. The abscissa
zero in this comparison is only a reference
value, and is not used as the center of
the interval estimate.

## 6. Consequences on the measured graph

Insert (4) of Products with Mixing §5 into
(1), and use Vertices on the leading term.
The same arithmetic as
[Agreement (1)–(5)](../overlap_e08_same_source_coincidences_20261229/agreement.md) gives its
conclusions with an additional $C E_N\rho$
in the **unmeasured** error, using the massive
leading coefficient. For example on the
fixed graph the error for the full residual
at one or more specified positions is at most
$$
 C\big(e^{-c y^{1/40}}+|r_N-1|+
                  |1-q_N^{-1}|+H_t^{-1/20}+E_N\rho\big).           \tag{3}
$$
Here $r_N,q_N$ are exactly the reference
coefficients of Agreement. In (3) of that
note first use the zero-mass **stencil**
identity on the new ket. Add (1) of Mixing
and the substitutions of Mixing §5 by
multilinearity, using (4),(5),(7) there.
A factor $c$ on the whole old stencil
differs from one by $O(a\rho)$. If the
product is written in the basis of Rows,
linearity of the prescription is enforced
by making the substitution *before*
applying the product rule. Central
differences act on the whole masked test
as in Agreement (6). The finite conversion
of [Normalization](../overlap_e08_same_source_coincidences_20261229/normalization.md) is
unchanged, including the phase. For the
individual rows use the last comparison
in Agreement §1 with the same extra
$C E_N\rho$. Vanishing here holds on
every sublist. For a growing observed
vertex set retain $R^{m'/2}$ on each
unmeasured remainder as there, $m'$ the
nested count. There is no bound asserted
uniformly over unbounded graph complexity
without paying that factor.

Finally, on the fixed graph the logarithmic
mass derivatives of the normalized coefficients
are $o(1)$, with bound
$$
              C E_N\rho+C_A y^{-A}\qquad(A>0).                    \tag{4}
$$
Indeed (1) has the differentiated estimate
of §5. The derivative of the unmeasured
factor is bounded by Products §4 and Mixing.
A derivative of a leading mean uses §5
with the polynomial absolute assignment
envelope of Measurements, increasing $A$.
All estimates also hold on each fixed
physical test ball, before summing a joint
smooth test by the tensor expansion of Test.
We address the force and failed-face
splits in [Incidences](incidences.md).
