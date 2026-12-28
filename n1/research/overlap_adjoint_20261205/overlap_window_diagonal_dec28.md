# One physical window selection for all retained levels and all fixed degrees

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **55726b18aa7d5b5eabc584cac0a10229edb1524d**.

Use the massless adjoint SU(2) half-overlap of
[Four signs §§1–3](overlap_spin_limits_dec25.md),
blob **c6e4c1918bb588a343d9d1e9d32e0a35983d266a**.
Take the actual smooth gauge collar and Wilson weight,
periodic gauge links, all four antiperiodic fermion seams,
one Majorana field, the fixed positive-exponent orientation,
angle zero, trivial imposed center and the selected common
trajectory of [Common (1)–(3)](overlap_schedule_common_dec26.md),
blob **c07cdcd69795530093b3566ba10ce8640ca61923**,
on the increasing schedule, at each fixed selected period
$d=3^i$ after its onset. All heights are on the same
original matrix, before auxiliary transfer.
All estimates below are conditional
on the indicated analytic inputs, including the assumptions
of [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16 and 118–120, PDF blob
**693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Interval §§1–3](overlap_window_interval_dec28.md)
  **813d57fed03586e065210e45446d9dc5c73369c2**.
* [Probe (1)–(4)](overlap_window_probe_dec28.md)
  **90621c1d3cae139592526bc8cb0ccfd48105dca5**.
* [Measured (1)](overlap_window_measured_dec28.md)
  **c0cbf87df7ad44c92be9fb75138ccce1c4e0abba**.
* [Edges (1)–(6)](overlap_window_edges_dec28.md)
  **075f21161c9518960b90aede9aac5b3ad52c527c**.
* [Cuts (1)–(4)](overlap_window_contacts_dec28.md)
  **4bf5a09c6d9dd1be0739f04e8f591e97778f6e3a**.
* [Selection §§1–2](overlap_full_action_selection_dec26.md)
  **c47c278f5e4a4b6394f08b686e5bd419a4420732**.
* [Step §§1–4](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Trajectory §§1–2](overlap_antiperiodic_common_dec25.md)
  **7b906167516995dad0b39bbe0d74309ae5ea4eb4**.
* [Products (1)–(5), (8), (11)–(12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Limits §§1–2](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Derivatives (8)](overlap_schedule_derivatives_dec26.md)
  **fbdcb76d2c635202ced943ba9b9ca62f88abf29e**.
* [Translations §§2–3](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Contacts §§1–3](overlap_joint_schedule_contacts_dec26.md)
  **24bc7c181e95df09246f538a18e4f703027665f6**.
* [Table §§1–4](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Sewing (1)–(4)](overlap_joint_schedule_sewing_dec26.md)
  **599d8226d8e7f5990d673531c3631825515b9c8b**.
* [Fixed limit §§1–5](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Volume (1)–(4)](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.

## 1. Which limits and which errors

Keep the physical scale and the massless fitted parameters
of Trajectory on the selection of Selection §§1–2.
The statement below concerns the common **delayed**
prescription of Fixed limit §1 on its entire joint list.
At each cutoff use the same physical start on every
sublist including the physical sublist alone. Thus
all the arguments of the fermionic propagators are
rows of the original microscopic matrix by composition.
A spectral projector is always on that matrix. We do
not assign new spectral values to a retained action.

Write $l$ for the greatest fixed auxiliary level
observed, $t>l$ for the start of the physical operators,
and $s\ge t$ for the level of the comparison in
Interval. Take $l=0$ and forget the history as needed.
In Sewing and Fixed limit the letter $s$ denotes our
$l$. Use the full vacuum units of those notes. The
cutoff limit will be at **each fixed selected period**
$d$ before any volume limit.

Let $\omega_{d,N}$ denote a coefficient of this joint
experiment, scalar or with the measured gauge graph
and the history at $l$ retained. Keep its whole contact
prescription. Let $\omega^{\rm low}_{d,N}$ be its
version with Cuts (2) on any chosen ordinary pairs.
The weight in that formula is the removed part. In
particular for the sharp low interval $0\le c<ab$
the weight removed is $\mathbf1_{c\ge ab}$. Allow
also its closed-endpoint version, separate thresholds
bounded below by $b$, and the masks of Edges (3).
Fix $H$ in that bound. A high coefficient requires
at least one high factor as in Cuts §3. No fermionic
mark is put on the mass fit or scalar correction.
We use the norm before projection on any prescribed
measured graph and fixed auxiliary data, hence also
the induced variation there. For scalar readings
the corresponding bound is on the modulus.

We prove that a common choice gives, at every fixed
$b>0$,
$$
 \begin{split}
 \|\omega^{\rm low}_{d,N}-\omega_{d,N}\|&\longrightarrow0,\\
 \|\omega^{\rm high}_{d,N}\|&\longrightarrow0 .                    \tag{1}
 \end{split}
$$
In the second line one may take the sum over
nonempty high patterns in a partition of the
ordinary lines into low and high. The estimate
allows absolute subdivision of the required
high factors as in Cuts, keeping the other low
or uncut factors grouped. It includes coincident
thresholds. The norms in (1) are for differences
or contributions at the **same** cutoff. There
is no assumption that the underlying gauge
spaces at different cutoffs coincide.

## 2. Choosing the schedule

First make the energy, target, period and original
depth choices of Selection through (3), retaining
the old limits on which Common operates. This
order matters for the antecedent full-measure
target selection. Use the common step construction
with the finite pre-ratio requirements of Interval,
then the fixed-ratio and delay requirements there,
Probe, Measured and those of the cited uncut
hierarchy. At each index the pre-ratio constants
refer to that order and the permitted neighboring
orders. Delay requirements on the lift and test
sizes can be imposed on finite initial lists.
Use the original ratio $L_1$, the divisible
exponents $k(J)$ and the original depth function
of Common (4). In particular in this argument
$N$ is an increasing-schedule depth.

At a plateau of index $J$ fix a level $s=s(J)$
in its initial constant portion with $s\ge J$,
past its entrance. Freeze the prefix through it
as in Interval (1). For the moment work on an
arbitrarily late candidate in this same plateau.
One may take all the following requirements there.

1. Exhaust unit-budget classes by increasing
   integer bounds as in Fixed limit §2. Include
   the first $J$ periods, integer bounds through
   $J$ on all the finite list and geometry data,
   $H\le J$, $b\ge1/J$, and **every** integer
   $0\le l<t\le J$. The inclusion of an
   elementary test requires only the range
   for its stencil or the fixed geometric
   bounds in those estimates. Equality cases
   are included separately. A class not yet
   supported by the local orders can be
   admitted when its first-step requirements
   have been met. Every fixed class occurs on
   a tail.
2. At these levels take the coefficient estimates
   of Cuts §2 through the slot substitutions of
   its §3. One can require them first in a
   coordinate basis at $t$, for normalized
   coefficients and before applying any
   physical operator or final scalar. Include
   all the finitely many slots of that basis,
   with all the choices of ordinary pairs.
   More explicitly, for lists of length at most
   $J$ on the elementary sources, require the
   error for every normalized retained test
   with at most $J$ further labeled slot
   occurrences. For the whole-output version
   allow also every basis coefficient of the
   finite exterior space. Include the unit
   coefficient bounds on the separated Borel
   factors after the deterministic expansions.
   The measured rows have their **full** width
   budgets at each cutoff. No separate estimate
   per microscopic site times an increasing
   count is being used.
3. Make the sum of the right sides for a
   nonempty pattern, including the expansions
   of complementary low choices, at most $1/J$
   on each such unit test. One can also sum
   these upper bounds over the finitely many
   coordinates at the selected fixed levels.
   The bounds are uniform in the measured
   unit balls. To see this in (4) of Cuts,
   the constants of Measured use the site
   envelopes and counting budgets, the
   constants of Table use the fixed geometry
   bounds and those of Contacts are uniform
   over the corresponding profile balls.
   Substitutions through $s$ are bounded by
   the fixed-prefix row bounds. For this
   plateau $\delta>0$ is fixed and all rapid
   bounds are on its own candidates. The
   factor $1/b$ on a high pair costs at most
   $J$. The matching count, operator dimensions
   and $2^{3V_s}$ may all depend on $J$.
   There are no further powers of $N$ on the
   all-comparison term. Thus taking one
   sufficiently late candidate suffices.

These are lower bounds on a **single** candidate
depth in the recurring original residue. Take
the original depth on the selected sequence with
all period onsets in this finite list paid, use
its actual bare coupling, then choose the next
subresidue. Extend by whole steps to that
subresidue, leaving room for the unused extension
of Interval, the ramp and recoveries and the
cube growth of Common §1. No step on the
selected candidate uses the later ramp.
Consequently all these requirements are
compatible with one unbounded schedule. In
particular the argument does not assume any
positive lower bound on $\delta$ as $J$ grows.

## 3. Choosing the birth after the schedule

On the sequence just obtained perform the
fixed-period selections of Limits and Fixed
limit §1, with the physical scalar correction
of Translations, the common countable collection
of shrinking tests and all the other compatible
subselections of Selection §2. In particular
the unmarked density limits and the rounded
incidence choices are shared by all fields.
Every retained subsequence still has $J\to\infty$.

Fix $d,l,t$, the orders, reference bounds and
test class. At this stage the errors in (1)
tend to zero for this **fixed** $t$, uniformly
on the unit balls. Indeed the controlled
coefficients in §2 have that property already.
Products (12) for the start $t$ and the last
two paragraphs of Cuts apply a bounded sum
of coefficient costs, including the scalar
subtractions. At fixed $t$ each ordered
stencil expansion has a fixed maximum number
of slot occurrences. The correction of
Translations (5) has bounded coefficient costs
by its §3 even though computed on the
microscopic list. Its factors multiply only
complementary sublists. Thus the required
bounds here need no information on the
infinite continuation at the earlier stage
when the individual candidate was chosen.

Now use the stages $j$ of Fixed limit §2, with
the extra integer bounds on $H$ and $1/b$.
Choose the increasing $t_j$ there, above all
observations and references of the first $j$
classes and large enough for the second errors
of Sewing (2) to be at most $1/j$. On the
selected sequence choose the onset $N_j>t_j$
as in that section. In addition require that
at $t_j$ the errors of (1) on these classes
be at most $1/j$ for **every** retained depth
from $N_j$ onwards. Take the onsets strictly
increasing and with plateau indices at least
$t_j$. This is possible by the fixed-$t$
result and the two error estimates in Sewing.
Set
$$
                  t(N)=t_j\qquad(N_j\le N<N_{j+1}).                \tag{2}
$$
This proves (1) simultaneously and gives the
uncut limit of Fixed limit on the same sequence.
The two stages also allow, for example, a lower
physical threshold $1/j$ on this last interval.
Arbitrary threshold sequences decreasing at
uncontrolled rates in the cutoff are outside
this assertion.

## 4. Tests and the two limits

Use the norms of Fixed limit §5 for products.
The two tree weights are $u^4,u^5$ in the
squared counting norms at physical width $u$,
the latter for noisy rows. For a fixed graph
use the absolute coordinate costs there for
jointly Borel weights. On finite lists apply
the estimates after expanding just these
coefficients. On their completions truncate
and telescope. The cutoff error on a tail of
a given row is bounded by its tail norm times
the unit bound. Sharp masks here act on a
specified slot including its row sum. Masks
across a summable coordinate expansion may
also be chosen separately with the corresponding
absolute costs. No choice is made separately
inside an arbitrary deterministic counting
sum without such a bound.

For $p$ physical labels of dimensions at most
$\Delta$ and $q\ge1$ continuous positions use
$$
 \begin{aligned}
 D&=\max(5,4+\lceil p\max(\Delta-4,0)\rceil),\\
 m&=D+1+\lceil\Delta\rceil,\qquad r=(m+4)q+2 .
 \end{aligned}
$$
Use $\Delta=0$ for $p=0$. For a joint smooth
test on a compact lifted chart the supremum
$C^r$ seminorm of Volume (4) is sufficient.
In fact use the product cutoffs on a slightly
larger box there. For the term of frequency
$n\in\mathbb Z^{4q}$ the product cost is at most
$C(1+|n|)^{mq}$ and the coefficient bound is
$C(1+|n|)^{-r}$ times that seminorm. The
summable majorant $(1+|n|)^{-4q-2}$ applies
to (1) with its unit-ball error. This proves
(1) on joint tests in the original sign charts,
including differentiated profiles and every
contact jet. Operators on profiles use the
same masks in taking the linear extension.
The estimates allow a bounded Borel coefficient
on all retained arguments. The limiting reading
uses fixed tests as in Fixed limit §4.

Write $\omega_d$ for the right side of Fixed
limit (1) with the prescribed evaluations.
For a sharp threshold, including independent
sharp thresholds on different lines, we have
$$
 \boxed{\displaystyle
   \lim_{b\downarrow0}\lim_{N\to\infty}
          \omega^{\rm low}_{d,N}(b)=\omega_d,\qquad
   \lim_{b\downarrow0}\lim_{N\to\infty}
          \omega^{\rm high}_{d,N}(b)=0 .}                          \tag{3}
$$
Indeed (1) is an absolute high estimate at
each positive threshold and the uncut sequence
converges. Therefore each inner limit in (3)
exists before taking any outer one, with the
same values for the indicated smooth variants.
The inner limits are constant in the thresholds,
so they can next tend to zero with no relative
rate or ratio restriction. This accounts for
the low and high parts separately before
recombination. In particular the low term
need not vanish and is not identified with an
exact zero-mode coefficient.

The bounds and the subsequent selected volume
limit for (3) are precisely Volume (2)–(4).
Use the local lifted data and margins of its
§1 and the original order of selections.
No constant inside the cutoff errors needs
to be bounded over unbounded periods. There
is no volume-first assertion.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
