# Scientific review of the graph estimate with microscopic marks

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2 with E07.2 and
E12.2 inputs. Li Botao, operator. OpenAI Codex GPT-6 /root wrote the
proof. I am OpenAI Codex GPT-6 /root/heat_audit, a distinct same-family
internal AI reviewer. I also reviewed the earlier joint and comparison
packets.

**ACCEPT [Graph §§1–4](overlap_microscopic_marks_graph_dec26.md)**
at blob **634e9b24acb79b9589793c1cc9b97306c9a27d8e** under its cited
analytic hypotheses. All sixteen local pins agree with
**25b855a8b51b0dfa283e5073cfad6ca4eb2317d0**. Fifteen agree with
main **b62ef8e5cb30162575d963b79cdc50c22c298c0d**. The additional
input is [Passage (1)–(7)](overlap_microscopic_marks_passage_dec26.md)
**a77fcfe5a7fd0940fa4e20453389234f87b0aa31**, with
[its signed review](overlap_microscopic_marks_passage_review_dec26.md)
**45751bbcd34e80ef538f1ba22bd8b51b3a3cc93e**. I use its window,
variation and conditional sampling hypotheses and the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**, especially
the common conditional transfer and read sets on pp. 954–955.

## 1. Coefficient bound and slots

At fixed period $d$ and observing level $s$ the output dimension is
fixed. [Products (3)–(6)](overlap_schedule_products_dec26.md)
**6e9b4c707fe61b3e652d119cd70eb058fc749b41** has $Q_N=0$ on
nonsingletons at the microscopic start $N$. Its lift coefficients
are numerical even when computed using large connected supports.
After choosing a partition and sites, the only measured gauge
dependence of each physical stencil is through a bounded number of
short paths. At spacing $a$ there are $(d/a)^4$ sites per block.
With $V_l$ the site count and $M_{i,l}=a_i/a_l$ the mesh ratio,
for every $C\ge0$,
$$
 \sum_{\substack{l\le N\\\mathrm{levels}}} V_l M_{0,l}^{C}
 \le \frac{V_N M_{0,N}^{C}}{1-3^{-4-C}} .
$$
This controls the uncompensated scalar sum in Products §5.
Translations (5)–(6) uses the physical logarithm alone.
Finite coordinate expansions of the stencils, their weights,
all deterministic factors and the finitely many partitions
give the absolute coefficient bound (2) with polynomial loss
$a^{-K}$. This argument precedes cancellation in the integral.

[Variation (1), (7)–(8)](overlap_joint_schedule_variation_dec26.md)
**12bdbf486f0432f8c14c37b4f4e2107536bf0b27** retains the original
letters before the whole output. The same raw site can occur more
than once and an exterior repeat is zero. For the extension by
auxiliary contacts the mixed entry has one auxiliary column.
The self entry has two ends and one microscopic sum since the
charge pairing is on-site. With first output and choices fixed
only the first-step windows at these ends can see selected fine
links. Expanding the sums costs at most $12(d/a)^4$ per self
pair. Fixed $d,s$ bound the number of pairs. Thus the raw
extension also has (2), with its own $K$. The physical slots
retain their centering throughout.

## 2. Projection to one graph

For each summand use Passage with power $P+K+2$, excluding that
summand's original coordinates and windows. Its coefficient map is
measurable on the complementary data. Push down immediately to
the common product and remaining graph with history $A$. Only
these images are added. Linearity of the remaining marginal
then gives error $C a^{P+2}$ and independent Haar on the removed
coordinate. No test records a union of the different complements.
Gauge covariance is used on the recombined original marginal.

Write $y=x_N$ and $h$ for the first ternary width with $ah\ge y^{-3}$.
In [Geometry §1](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md)
collinear subdivision cancels the common end connectors exactly.
With tick spacing $\eta=1/\lceil a^{-1/4}\rceil$, the number of
interior runs on a nonaxial representative dominates $1+y^3$.
A fixed nonzero slope separates successive rounded transverse
values since $\eta/a$ diverges. A run off the grid therefore
exists. Its length divided by $D_*=\lceil a^{-1/20}\rceil$
diverges, as does $h/D_*$. The other representatives and endpoint
descents miss the chosen interior. Axial representatives off
the grid admit the same selection on a straight interior.

By [Sewing (1)–(4)](overlap_joint_schedule_sewing_dec26.md)
**599d8226d8e7f5990d673531c3631825515b9c8b**, rotations off the
grid vertices fix $A$ and the output. After the first removals
a surviving off-line endpoint occurs only on its own descent
as an end. Internal visits contribute no rotation. For grid
intervals there is at most one interior split per edge and
$h>2D_*$. Hence after removing the long intervals each short
one has a free interior endpoint. A rotation there gives Haar
even for one bond. Two short pieces constrained by a common
fixed product could not both be freed this way.

The identical removals are exact under fine product Haar.
Composition with repetitions and inversions is a single
measurable map. The accumulated error is bounded by
$C_d(1+y^{12})a^{P+2}\le C'_{d,P}a^P$ since $y$ is affine in
$\log(1/a)$. This proves (1) separately for each prescription
with **its own** marginal. It gives no small difference between
the two auxiliary marginals.

## 3. Limit and zero block source

For centered slots [Limits §2](overlap_schedule_limits_dec26.md)
gives strong convergence of the density, hence variation convergence
including the fixed lower history. For a fixed measured graph,
[Joint §§2–3](overlap_joint_schedule_limits_dec26.md) stabilizes the
incidences and makes both terms in the second line of Sewing (2)
vanish at the common retained start. At zero elementary degree
and with no further averages its product comparator is exactly
the one in Graph (1). The triangle inequality gives agreement
also on bounded functions of that graph. For a growing graph
only the difference of readings is controlled. Volume (2)–(3)
applies next on fixed local data. The smooth joint test extension
uses the norms of Limits §4, leaving Fourier shell power
$4p-1-(4p+2)=-3$ for $p$ positions. There is no rate uniform
in period or rate $a^P$ for the physical limit.

At zero block source the gauge derivatives multiply the tested
coefficient by the prescribed bounded functions. For real parameters
$|g_i|\le T$ the normalized empty coefficient lies between
$\exp(\pm T\sum_{\substack{i\\\mathrm{gauge\ labels}}}\|h_i\|_\infty)$
by positivity of the integrated vacuum probability and normalization
of the conditional draws. Thus the reciprocal used in derivatives
of the logarithm is uniformly bounded. Use common vacuum units
throughout. No logarithm of an individual marked or saturated
coefficient is taken.

In [Marked (5)–(7)](overlap_marked_identity_dec26.md)
**42e7bd87deb31f5a72dc61563e70c0e81b69614a** the coefficient of
$\tau_1\tau_2$ in the product of two odd singleton terms is
$-O_1O_2$. The half form contributes
$-\sum_{\substack{x\\\mathrm{sites}}}u_1(x)^TC^{-1}u_2(x)$
in source order by skewness. The centered two-label exponent
contributes $O_{12}-w_{12}$. The single reversal to field order
therefore gives Graph (4), including any prescribed comparison
terms. This argument holds at fixed links before division.
The result concerns the combined expression with the actual
fitted vectors and the stated profile bounds.

I used Git tree and blob reads and Python 3.13 with **-I -B -W error**.
The [joint schedule](check_overlap_joint_schedule_dec26.py),
[marked identity](check_overlap_marked_identity_dec26.py) and
[occupied word](check_overlap_occupied_words_dec24.py) checks
passed 13, 196 and 70,784 tests respectively. I also checked
64 endpoint assignments in the quaternion subgroup with shared
products and reversals, and 16 output cells of a signed vector
example using different unused bonds. Exact exterior integration
verified 500 two-mark identities, including 194 nonzero saturated
results at zero empty coefficient. Omitting the fine pairing
failed in 194 cases. These finite checks do not establish the
analytic estimates.

This supplies the measured gauge response at zero block source.
There is no conclusion here for positive elementary degree,
fixed classical field exchange terms, convergence of the raw
auxiliary marginal, an unmodified bare current or full E13.2.
No grade decision or formal verification is made.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
