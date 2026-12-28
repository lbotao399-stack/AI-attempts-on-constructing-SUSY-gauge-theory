# Gauge averages on the history with several Ward insertions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2 and E10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **099b60a8552f05b6741ddae4538ebc90348ce12e**, with the
[one-row estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/5037e2d94b340c8c76e82d4bbb906e989829982a)
at **5037e2d94b340c8c76e82d4bbb906e989829982a**.

Keep the selected massless adjoint Majorana half-overlap,
periodic SU(2) gauge links, four antiperiodic spin axes,
trivial imposed center, zero angle, the smooth collar,
the positive exponent, orientation and single original
denominator. Retain the hypotheses of the cited adjoint
estimates and their [November input](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the increasing schedule with its almost-every-coupling
and zero-energy selections. Take the cutoff limit at
each selected period before the period limit.

* [Integration (1)–(4)](overlap_breaking_multiple_release_dec28.md)
  **b6a87af824408c37ca3ca3f570dda2d7204a3a8f**.
* [Cuts (1)–(4)](overlap_breaking_multiple_cuts_dec28.md)
  **b2eac653458dbc85b3ea132cec2440ecf4d03118**.
* [Release (2)–(7)](overlap_reconstruction_release_dec27.md)
  **11b7924b4e19107648f7b350fa9fd15cd46f6103**.
* [Averages (1)–(6)](overlap_reconstruction_averages_dec27.md)
  **1f1bea2ee7e6304f2bd9331ce4772bb3f89e8c82**.
* [Gauge (1)–(7)](overlap_reconstruction_gauge_dec27.md)
  **fb0e5f8981cf2e1048ae598790fa05f0cf3d3c9a**.
* [Cover §§2–4](overlap_coincident_marks_cover_dec26.md)
  **87856cdc0193ef70861945142f15425da0555f2b**.
* [Substitution §§1–2](overlap_occupied_chain_dec24.md)
  **c9c0d637e7553f0a75746d932f12cff6a0d4211e**.
* [Step (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.

## 1. The comparison

Keep the separated original rows $U$ and their
coefficient $\nu(U)$ on the full output $A$ in
Integration §1, with no extra coordinates. Use
the gauge averages and comparison entries of
Averages §1. For the fixed product of averages
take its width gap $y^B,y^{B+8}$, $B\ge8$.
Write $E_<$ for the product on the smaller
widths and $E_\ge$ for that on the larger
widths. Use $\bar E_<$ for the product of
the actual individual vacuum means. Allow
also the microscopic singlet averages in
Averages §2. Write $P$ for a coefficient of
the elementary comparison exponential of
Averages, with the given order, including
the actual nested connectors, noise and
local means before taking limits. Take the
common grid, polygons and descents $W$ and
fundamental product probability Haar $H$ there.

For fixed $t,d$ in the original vacuum units,
$$
 \boxed{\displaystyle
  \|\nu_W(U;P E_< E_\ge)
     -\bar E_<\,W_*(P E_\ge\,dH)\otimes\nu(U)\|_{\rm TV}
                             \le C e^{-c y^{1/40}} .}              \tag{1}
$$
Thus the comparison of these **multipliers**
keeps the whole history $A$ with no gauge
projection on it. For a product of the small
averages alone the following extension is useful.
Include averages on the fine grid with bounded
weights per site times $a^4$, $a=a_N$, of
bounded gauge singlets on connected walks with
at most $C y^{4/3}$ edges in total, counting
also their connecting edges. The walks and
weights may depend on the site and cutoff,
with positions within $C y^{4/3}$ of the site.
A fixed thickening of each edge is allowed.
One has
$$
 \|\nu(U;E_<)-\bar E_<\,\nu(U)\|_{\rm TV}
                              \le C e^{-c y^{1/40}} .              \tag{2}
$$
These extra singlets also satisfy (1) as
small windows. Fixed powers of $y$ in the
envelopes are allowed with a decrease of $c$.

## 2. A bound for several low-degree actions

Use $Y$ for one of these averages and $m$
for its own unmarked mean. Gauge (2) applies
to the connected walks in §1. Indeed the
short case of Gauge §4 needs at most
$C(1+y^{4/3}/b_N)$ balls for a single occurrence
and a polynomial bound on the size of the held
list. Both follow by traversing the connected
walk, allowing each additional edge twice for a
return. Thus at the initial cover exponent of
Cover (2) the cost is at most
$$
     C'_j y^C\exp\{C'_j y^{-2/5}(1+y^{4/3}/b_N)\},
     \qquad j=J_N .
$$
All non-tree arguments are held in one
marginal and the singlet cancels the frames,
as in Gauge §4. There is no factor for an
independent choice of a subset of edges.
The power $4/3-2/5=14/15<1$ and the delay
on $C'_j$ therefore give the same $C M^{-1/2}$
after the initial steps and propagation to
$M^{1/5}\le M/m_r\le M^{1/4}$. At two sites
separated by $M^{1/2}$ in fine units the
site records and diameter argument of Gauge
§4 apply unchanged. At smaller separations
the second weight sum is at most $C M^{-2}$.
The proof of Gauge §5 gives (2) of that note.
It also permits multiplying the weights of
$Y$ by arbitrary deterministic indicators
before subtracting its new mean.

Suppose the regular actions of Integration
§3 have total degree $k\le y^{1/20}$ and
$m_s\le\exp(y^{1/20})$ at each of their
levels. Take $l$ to be the finest such
level. Then $M/m_l\ge M^{1/2}$ eventually.
In a monomial expand the projected
generators, making all ordered canonical
deletions at the respective levels. A
surviving adjoint gives an output column,
and cross contractions use a single
column entry as in Cuts §3. Pull back
the remaining centered rows to level $l$
by Substitution. The entries of each
substitution are bounded by one. A row
has at most $C_d m_l^4$ possible coordinates.
Its coefficients, even when dependent on
the history, can be bounded pointwise
in the absolute integral with $|Y-m|$.
The projections have numerical kernel sums
bounded by a fixed power of $y$ per slot.
There are at most $\exp(C k\log(2+k))$
ordering choices. The total loss is at most
$$
     \exp\{C(1+k)(\log(2+y)+y^{1/20})\}
                       \le \exp(C' y^{1/10}) .
$$
On every resulting list at $l$ use Gauge (2),
with the inspections discarded. Thus each
monomial on the original history with these
actions and multiplier $Y-m$ has absolute
integral in vacuum units bounded by
$$
                      C e^{-c y^{1/5}\log y}.                     \tag{3}
$$
This estimate concerns the actions before
their coefficients in the regular increments.
For no actions use Gauge on the empty list.

## 3. Summing a centered average

Telescope one factor $Y$ of $E_<$ at a time
in (2), leaving all other averages at fixed
sites with bounded total absolute weights.
First suppose there is at least one row.
Partition the sites of $Y$ by deterministic
membership in fixed disjoint physical
neighborhoods of the closed row supports,
plus the complement. Choose the widths of
the neighborhoods less than one quarter of
the mutual distance. On each class $Y$ can
be near at most one of the rows. When there
is one such row, use the threshold
$m_r\ge\exp(y^{1/40})$ for its first
eligibility. On the others and in the
complement use $m_r\ge\exp(y^{1/100})$.
Use the same large polynomial distance $D$
of Integration §2 from **all** window sites,
including that of $Y$. The first eligible
ancestor of every other row is independent
of that site in this class, because the
distance is bounded below in physical units.
The windows have polynomial diameters in
fine units. If the support has only one
row one can use the first threshold on
the whole torus for it.

Keep the smaller threshold for the charge
estimate, thus $r_0$ of Cuts uses $1/100$.
The proof of Integration §§2–4 still applies
with different eligibility thresholds, since
each tested level is at least $r_0$. All
blocks are selected. The count over all
rows at their first eligibility costs at most
$$
       C y^C\exp(4 y^{1/40}+C y^{1/100}).                          \tag{4}
$$
If the possible near row first becomes
eligible **later** than the first level of
its threshold, only $C y^C$ first sites are
possible there by Integration (2), independently
of the fixed position of $Y$. The same is true
if never eligible. Use (4) of Integration with
$\eta<1/100$. Its power $m_s^{-9/10}$ for
this row then gives
$$
       C y^C\exp(C y^{1/100}-9y^{1/40}/10).
$$
The other row counts, the factors $m_{r_0}^{7/5}$
and the descendant sum are included here.
In particular the large first-site cost of
a **different** row has not been paid against
this decay.

In the remaining cases fix all first sites.
Retain the condition making the possible
near row eligible at that first level in
the deterministic weights of $Y$. Do so also
on the site means. At fixed descendant sites
and first successes, every inspection and
every remaining regular coefficient is now
independent of the **summation index** of
$Y$. This is precisely the pure singleton
property proved in Integration §3. Sum $Y-m$
on these histories before taking absolute
values and discard the other bounded gauge
multipliers inside the absolute estimate.

If any action has $m_s>\exp(y^{1/20})$,
Integration (4) gives
$\exp(-9y^{1/20}/10)$ apart from
$\exp(C y^{1/100})$ and (4). This includes
last failed leaves. If the total degree is
larger than $y^{1/20}$, retain the product
of factors $2^{-k}$ in Cuts (4) for the
same conclusion with another positive
constant. Both bounds sum over descendants
as in Integration §4.

For the remaining monomials use the geometric
mean of (3) and Cuts (4) with bounded
multiplier. This keeps $e^{-\mathcal S}$
and a charge factor $(m_{r_0}/m_s)^{7/10}$
per action. Paying its regular coefficient
by Release (2) now gives the power
$m_s^{1/2-7/10}=m_s^{-1/5}$, with a fixed
cover reserve and the slot weights there.
The failure factor pays every descendant
count as in Integration §4. The cost in
(4) is absorbed by the square root of (3).
If there were no physical rows, use Gauge
(2) alone. This proves (2) after summing
the finitely many classes, the other gauge
positions and the telescoping differences.

## 4. Restoring the common graph

With the small averages still at fixed
positions they are singlet windows. Use
Averages (6) on the enlarged straight grid
in §3 there. Its proof uses the microscopic
expansion only for the error smaller than
every power. The finitely many Ward rows
add a fixed power of $M$ to this calculation
by Integration §2. For each summand the
bounded number of additional chain windows
can be excluded when choosing an unused
stretch. This also works for the walks of
§1. The upper grid edges and descents have
the same lengths and repetitions as in
Averages. On the original marginal apply
the rotations of Averages §4 below that
grid. All Ward rows are singlets, so the
rotations leave them unchanged. The remaining
connector expansion costs a polynomial in
$y$ from the two counting budgets. It gives
exactly $W_*(P E_\ge\,dH)\otimes\nu(U;E_<)$
up to the arbitrary-power error. Apply
(2), with the common sign of the ordered
coefficient. This proves (1), using no
absolute sum over the colors of the
intermediate bonds of a long path.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
