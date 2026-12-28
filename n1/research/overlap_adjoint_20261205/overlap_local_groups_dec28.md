# The odd-group power with unrestricted local summation sites

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2, E10.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **520461cc515b1f19e80e5ae788994bfef009235a**.

Keep the fitted massless SU(2) adjoint Majorana half-overlap, four
antiperiodic spin axes, periodic gauge links, fixed smooth collar and
orientation, zero angle, trivial imposed center, positive exponent,
all saturations and one original signed vacuum division. Use the
almost-every-coupling and zero-energy selections of the increasing
schedule. Take the cutoff limit at fixed selected period before the
period limit. Assume the hypotheses of the cited adjoint results,
including [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and
118–120, in particular Proposition 118.6 and Lemma 118.7, pp. 954–955.

* [Graph (1)–(5) and §6](overlap_local_pair_graph_dec28.md)
  **d4a822ddc90f02618319e2c82b346e1d887d2099**.
* [Pairs §§1–3](overlap_local_pairs_dec28.md)
  **5ef2d39173643b9b93c1ed3a5336e2309d5cf2f3**.
* [Cuts (1)–(4)](overlap_breaking_multiple_cuts_dec28.md)
  **b2eac653458dbc85b3ea132cec2440ecf4d03118**.
* [Parity (1)–(4)](overlap_unmasked_parity_dec28.md)
  **48f4f2d75e485cc761621879b077489eaf8fb23c**.
* [Count §1](overlap_cubic_count_dec28.md)
  **754ab821fb82ba63845a55dbcbf29566f809fd5d**.
* [Output §5](overlap_local_output_dec28.md)
  **ea9c8694dc398bed5c51e71ee6aa00da617b714b**.
* [Mixed (1)–(4)](overlap_reconstruction_windows_dec27.md)
  **fa426851e80e9e05ddf72b0c772392007ab00435**.
* [Flags (1)–(6)](overlap_reconstruction_flags_dec27.md)
  **20425d033cd506c5ce9755a855d68beb6de9c5d3**.
* [Rows (1)–(4)](overlap_breaking_multiple_release_dec28.md)
  **b6a87af824408c37ca3ca3f570dda2d7204a3a8f**.
* [Retained (1)–(7)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Step (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.

## 1. Separated groups in the joint coefficient

Use the signed polynomial $Y$ of Graph §1 with the scalar
polynomials $P,B$ of Pairs. Thus $P$ contains the vacuum
numbers on one physical row and one local label, $B$ those
on one local equation and one local ordinary column.
Preserve every placement of their complementary coefficients.
Keep the same separated physical supports, all sixteen local
columns with their Borel stencils, all observations, $J$
prescribed additional exterior multiplications and the fixed
list of extra centered fine coordinates. Use $b$ for the number
of physical supports near that list, $j$ for the number of
local ordinary labels of the coefficient on $I$. Put
$a=a_N$, $M=a_0/a$, $m_s=a_0/a_s$ and $y=x_N$.
Fix the observing level $t$ and the selected period $d$ as there.

Choose $p$ disjoint groups of the extra centered coordinates.
Each has odd cardinality and a fixed positive physical distance
from each other group, the rest of those coordinates and all
the physical supports. The sites in a group can be arbitrarily
far apart or equal. There is **no** exclusion on the local
summation sites. For every $\epsilon>0$,

$$
 \boxed{\displaystyle
  \big\|[e^{-P-B}Y]_I\big\|_{\rm TV}
       \le C_\epsilon M^{b/2-5J/2-\lceil j/2\rceil-3p/2+\epsilon}.} \tag{1}
$$

For $e^{-P}Y$ one may omit the ordinary power after restoring
$e^B$ at the original pair budgets. On smooth profiles one may
use the diagonal subtractions in Pairs §5 in (1).

## 2. Choose the last level of each separated estimate

Apply Graph §§2–5 without change. In particular the additional
centered sites are windows from the start. They are unrelated
to which labels are removed in the numerical exponential.
Keep the tuple of first successful sites, the terminal sites
and all its inspections. Work on one term in the product of
increments, numerical exponents and terminal inputs in Graph §6.
An elementary block below means a **nonscalar** entry with
only local labels. This includes a degree-zero entry left in
the packing. It can be a terminal input at $N$. Use the
actual level $s$ of its action on that term.

Use the short displacements and cover truncations of Cuts §3
and Graph §6. The omitted displacements cost less than every
inverse power of $M$ as there, including all missing gains in
(1). Every block, including its enlarged cover and ancestral
positions, has diameter tending to zero in physical units down
to the level $r_0$ of Graph §2. Indeed all radii are bounded
by fixed powers of $y$ and $m_{r_0}\ge\exp(y^{1/100})$.
A block containing a physical label is at vanishing distance
from that support. Any numerical coefficient outside the
actions requires no distance.

Take the testing distance positive and less than a tenth
of every fixed margin in §1 and between physical supports.
Use this distance also for the elementary blocks near
physical singletons in Graph §6, decreasing it if necessary
for the choice of $b$. A block near a group is near no
other group or physical support for sufficiently large $N$.
Here proximity can be tested at the assigned site, then the
same statements with half margins apply on the enlarged covers.

For each group with at least one near elementary block choose
one of **largest** level $s$. Stop its isolated evolution upon
arrival at $s$, before inserting the new blocks at $s$. A
terminal block gives $s=N$, with no isolated evolution.
In the absence of a near block take $s=r_0$. At every step
strictly above this stop the foreign blocks already inserted
are far from the group. No assertion about their distances
**below** the stop is needed. These choices are made in
the estimate of each materialized list on the absolute integral,
after the signed replacements. They do not restrict any
descendant sum in Graph.

## 3. Parity at several stopping levels

Use the complementary complete-line readings of Cuts §2.
On a microscopic list the assigned adjoints are at the extreme
left as in Pairs §2. They leave as columns with their actual
order. Repeated centered coordinates on that list vanish,
including across two sources after expanding the fixed spin
matrices. There is no contraction moving a terminal adjoint
through the centered sublist. At an intermediate action the
short displacements cannot contract across to a prescribed
coordinate, by Graph §6 and the window margin. Overlapping
actions within one released component have precisely the
ordered reductions there. In particular none of these reductions
can shorten a surviving group of the extra probes.

In each reading retain the individual labels on each group
as in Parity §2. Above the stop for that group delete only
connected meetings of the group with a foreign coordinate or
block, including at extraction of a number. Use the same
deletion for every selected physical singleton down to $r_0$.
If one of two groups is still active, this rule still forbids
their connected meeting. The ancestor distance in an offending
term is at least $c m_r$ at level $r$, since both inputs must
already be present. The spare cover in Cuts (3) therefore
pays for every deletion and the later fixed powers of $M$,
retaining the failure costs. No term made by multiplying
separate numbers or increments is deleted. In particular a
neutral inspection shared as a test between separate increments
uses its original idempotent weight.

To check the gain, fix a group of odd pair count in this
reading. Until its stop $s$ a surviving increment containing
an odd number of its pairs has charge two modulo four.
It cannot be a numerical extraction. Sum its total cost
by distinguishing an odd input of this group, using the
small marked norms of all the other inputs. This is Parity
(3) with the improved step estimate of Count §1. For a step
$r\to r-1$ with ratio $L_r=m_r/m_{r-1}$ and schedule index
$J_r$ the factor at an ordinary step is at most
$(2C_{J_r}+1)L_r^{-3}$. The pre-ratio product on any
subinterval is bounded by $C_\eta M^\eta$ for each $\eta>0$.
The finitely many new block steps cost at most a fixed power
of $y$ by Step. At the stop the total odd cost at the original
scaled radii is thus bounded by
$C_\eta y^C M^\eta(m_s/M)^3$ times the starting allowance.

At this point give each increment of this odd parity the
additional weight

$$
             \max\{1,C_\eta^{-1}y^{-C'}M^{-\eta}(M/m_s)^3\}.       \tag{2}
$$

Take $C'$ and the constant sufficiently large for the small
marked allowance, as in Parity (4). A number extracted earlier
has even parity in this group. Fix this weight for the rest
of the evolution, also at insertions at the stop. A new block
has no label of this group. Parities in products add modulo
two and (2) is at least one. Hence the product of all weights
already assigned is submultiplicative, including on newly
extracted numbers. No active group can carry a nontrivial
earlier weight on a surviving connected term by the deletion
rule. The same holds for a selected physical singleton.
Consequently the estimates for the still active groups and
the small marked estimates of Flags continue to apply.
This proves the assertion successively at each stop,
including ties. For $s=N$ one can take weight one from the
beginning. Deletion errors can also be estimated at uninflated
radii throughout and charged every final power by Cuts (3).

Each group has odd pair count in exactly one reading.
Extracting the whole coefficient and taking the two square
roots therefore gives, for this group, the factor

$$
                     (m_s/M)^{3/2}                                \tag{3}
$$

with an arbitrarily small power loss. Keep all selected
physical singleton gains of Graph §6. This argument needs
neither a near-block separation at the stopped level nor
a common stop for nearby blocks in different groups.

## 4. Payment for the stopped groups

For a stop with no near block the missing $m_{r_0}^{3/2}$
costs at most $C_\epsilon M^\epsilon$. At any other stop
use the chosen elementary block at $s$. Let $n\ge1$ be
its total number of local labels and $j'$ its number of
ordinary labels. By Graph (2) the product of its cost
and (3), before arbitrarily small losses, is

$$
 \begin{aligned}
   M^{-n-j'}m_s^{-n/2}(m_s/M)^{3/2}
    &= M^{-3/2-j'}(m_s/M)
          (M^{-1}m_s^{-1/2})^{n-1}\\
    &\le M^{-3/2-j'} .
 \end{aligned}                                                      \tag{4}
$$

This holds also at $s=N$. No elementary block pays twice.
In particular the singleton charges of Graph §6 paid by other
elementary blocks still work. A block with a physical label
never pays (4). A coefficient removed numerically, including
an ordinary pair in the scalar exponent or a pair crossing
between two components, never enters this choice.

All other estimates are Graph §6 with the same radii,
descendant counts and restoration of the measured tests.
The failure cost $e^{-2\mathcal S}$ still pays Graph (4),
with $\mathcal S$ the sum of the inspection prices at the
failure levels. Only ordinary pairs in the numerical exponent
use one inverse power for two labels. This proves (1).
The smooth pair replacements have error $C_\eta M^{-1+\eta}$
per replaced pair by Pairs §5. The extra centered groups are
untouched, and a complementary coefficient can have only
fewer nearby physical supports. Multiplying the finite
exponentials after the searches gives the stated extensions.

This proves a fixed-period estimate with the original signed
division. Freely summed transported labels and the limits of
the single-hit coefficients require further arguments. No
score change.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
