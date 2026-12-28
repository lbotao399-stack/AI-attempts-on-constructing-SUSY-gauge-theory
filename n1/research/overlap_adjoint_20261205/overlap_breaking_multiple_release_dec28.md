# Integrating several microscopic Ward rows beside specified fine probes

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

* [Cuts (1)–(4)](overlap_breaking_multiple_cuts_dec28.md)
  **b2eac653458dbc85b3ea132cec2440ecf4d03118**.
* [Startup (1)–(5)](overlap_breaking_multiple_start_dec28.md)
  **331309faac151c79ba11f209c61ef911813e6c78**.
* [Release (1)–(7)](overlap_reconstruction_release_dec27.md)
  **11b7924b4e19107648f7b350fa9fd15cd46f6103**.
* [Networks (1)–(4)](overlap_measured_networks_dec27.md)
  **87fce4392b9473174e14d323c690590e144650d0**.
* [Flags (1)–(6)](overlap_reconstruction_flags_dec27.md)
  **20425d033cd506c5ce9755a855d68beb6de9c5d3**.
* [Force §§1–2](overlap_equation_probes_dec27.md)
  **2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**.
* [Block (1)–(6)](overlap_reconstruction_tied_dec27.md)
  **044669d66363ac6297c56219124327b2c4d32600**.
* [Step (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Local §2](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Integrand (1)](overlap_occupied_integrand_dec24.md)
  **2d7533f6e81eb64d8a9b608248764072445d4367**.
* [Source §2](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.

## 1. Estimate

Take a fixed number of the rows $U$ of Release §1,
in particular the original two equations and the six
parts in current units, on bounded smooth profiles
at pairwise positive periodic physical distance.
Allow both spins, the two charges, or their sum.
Allow the common masks of Release on its stated rows.
Multiply in centered order, with no common
normalization change. Use the period $d$, cutoff
ratio $M=m_N$, inverse coupling $y=x_N$ and output
level $t$ of Cuts. Write $A$ for the whole history
from $t$ through zero and keep the whole exterior
vector at $t$. We give two versions of a bound on
the coefficient $\nu$, in the original vacuum units.

**Windows.** Keep the singlet windows of Networks
§2, of count and maximal radius bounded by any fixed
polynomial in $y$, with a bounded total number of
fine coordinates. Allow their arrays of outcomes
with pointwise sum norm at most one. Include $j$
specified multiplications by output columns of
Networks §1. The fine coordinates for these have
the assigned adjoint order there. Distinguish
the remaining centered fine coordinates. Let $b$
count row supports within a small fixed physical
distance of any such remaining coordinate. Use
a distance less than one tenth the mutual margin
of the supports, independent of $N$. Without
remaining coordinates take $b=0$. In total
variation on $A$ and the outcomes,
$$
 \boxed{\displaystyle
       \|\nu\|_{\rm TV}\le
       C_{\delta,\epsilon}\exp(C_{\delta,\epsilon}y^\delta)
          M^{b/2+(-5/2+\epsilon)j}.}                              \tag{1}
$$
Here $\delta,\epsilon>0$ are arbitrary. An
enlargement of the tested coordinate lists
by polynomially many fine sites can be replaced
by taking a slightly larger fixed distance in
this definition. Only a bounded number of slots
is used, even on windows reading many gauge links.

**Graph.** With $D'$ the simultaneous products
and individual links of Networks §1, prescribed
fine coordinates and output columns as there,
(1) holds on $(D',A)$ in $\|\cdot\|_{\rm inv}$.
This is variation after the joint gauge projection
on the retained output and history, with $D'$
held fixed. The original gauge-invariant physical
readings at fixed $t$ use exactly this projection.
In particular if all remaining coordinates are
a positive physical distance from the row list,
take the testing distance smaller and hence $b=0$.

## 2. Preparing the groups

For error bounds and the final failed leaves
use the two truncations of Force §2 through
$\lceil y^2\rceil$ blocks and at face logarithm
$-y^2$. Their total error is at most $C e^{-c y^2}$
here. For a chain tail reserve one exponential
in the length. For several faces use Startup
(1)–(2) with the common weight. At a discarded
face one may bound the marked product there by
$$
        C e^{-y^2/4}\sqrt w\,{\bf1}_{\{0<w\le e^{-y^2}\}}
$$
by first taking the exponent of $w$ at least
$3/4$ in Startup §2. All other affected faces
can have their weights bounded by $C\sqrt w$.
On their regular sets one can instead retain
$w$ with a bounded force multiplier. On their
failed sets use the bounded replacement in the
same supplying group as Force (3) with one
startup price per distinct failed site. This
extends that proof with a fixed number of
marked faces. Specifically expand the fixed
coordinate list, move assigned adjoints through
it in order, use the two complete-line readings
of Block (2) at the fine end and insert these
modified positive faces as a fixed number of
even marks. If grouping is necessary use their
joint hard values on the union of affected
plaquettes. The first push costs at most a
fixed power of $M$ by Force §2 and Startup §3.
On subsequent steps there are finitely many
marked joinings and the total-root bounds of
Local §2. This proves the required polynomial
bound also for intersections. The windows can
be discarded at this stage by the pointwise
sum norm. Expanding every physical position
and all fixed letter lists costs only another
fixed power of $M$. These absolute estimates
justify the truncations in the measured images
and also on the last failed terms below.
For a **regular success** we use the singleton
of Release (2) for the actual row. Use the
untruncated first push on the grouped
terms, with Startup and the held-face rule of
Release §3. The polynomially localized
assumption on coordinates concerns the other
list only.

Take $\tau<\min(\delta,1)$, $T,r_0$ as in Cuts.
At level $r\ge r_0$ a site is eligible if its
distance from every window ancestor exceeds
$D$, a sufficiently large **fixed power** of
$y$. Include prescribed individual coordinates
among the windows. Use the smallest such ancestor
for each microscopic root, searching from coarse
to fine. Eligibility persists to every child
by the centered block inequality of Release §3.
The first counts are at most
$$
 C_d m_{r_0}^4\quad\text{at }r_0,\qquad
 C y^C(1+D)^4 L_r^4\quad\text{later},\qquad
 C y^C(1+D)^4\quad\text{for never eligible leaves}.                \tag{2}
$$
At all levels $m_r\ge T$ the active sites of
distinct physical rows are at least $c m_r$
apart by their original supports.

Choose the radius power $P$ in $\exp(-y^P)$
of Networks §2, large enough for the window
bounds and the fixed number of row groups.
Use its inspection ball radius $R=\lceil y^K\rceil$
with $K>P+5$ plus the power for the count of
windows. Enlarge $D$ last, as specified in §3.
On descendants of each first eligible site expand
the product over the rows of the first-clean
identity Release (5). That is, for a first level
$r$ and level $l$ on this ancestry, $F_l$ tests
the occurrence of at least one assigned flag
in the corresponding ball. Use
$$
 1=\sum_{\substack{r\le s<N\\\mathrm{first\ success}}}
       (1-F_s)\prod_{\substack{r\le l<s\\\mathrm{earlier\ failures}}}F_l
    +\prod_{\substack{r\le l<N\\\mathrm{failures}}}F_l.             \tag{3}
$$
Fix the outcomes of this expansion, meaning
the chosen sites and levels, retaining the
indicators themselves in the integral. At a
success sum every descendant of that site
with its original profile **before** taking
bounds. Thus that group is exactly the
singleton at its chosen ancestor when the
other marks and inspections are suppressed.

## 3. All successes on the same history

For each success at $(s,o)$ replace its group
by the projected regular action $E_P$ of
$G_s(o)$ of Release §2 at that level. Here
the subscript $P$ is the actual independent
projection, unrelated to the radius exponent.
Keep covers of at most $R$ balls in this
action. The replacements together cost at
most $C e^{-y^2}$ in variation **after**
integration to $t$ per tuple in (3).

To see this order the cuts from fine to coarse.
Use one variable for each group of descendants,
one per remaining microscopic row at a failed
leaf, and one per window. At the initial radii
the first-push total is below $y^{-6}$ by
Networks §2, Startup §4 and the truncation or
held-face estimates above. Supremum of the
sum over outcomes is taken at a common argument
on each union of held links. Give inspections
of different balls different idempotents. At
most a fixed number occur per level. For this
comparison only, one may also expand their
product by inclusion and exclusion into clean
tests on unions, one per level. This costs
at most $2^{p N}$, with $p$ the fixed row count,
a fixed power of $M$. A prescribed clean test
at a release is always retained. Each other
ball in a union can be marked separately for
the separation argument: multiply a packing
entry by the product of Flags (3) for its
assigned hits. At radius one this costs at
most $2^p$ in place of two. The proof of
Flags (5) without radius increases still
contracts, by taking the late ratios there
above this fixed factor. Equivalently keep
one variable for the union, separating its
contributing terms according to the actual
assigned hits. The bound for new inspection
terms uses the union size in Flags (4).
Only radius one for inspections is needed
in this comparison.

At the current cut any connected contribution
involving the group and a window, another
physical group or a previously inserted
inspection has cover at least $c D/b_N$
at every possible extraction. Indeed windows
are excluded by eligibility, and all other
groups have fixed positive physical separation.
The same holds for the earlier inspections
because all inspections of this particular
group are **coarser** than its success.
An earlier marked flag has an assigned site
in the ball of a different group. A previously
released action likewise has its group's
anchor. Ancestors of those sites and covers
preserve separation at the present cut, since
$R$ and $D$ are polynomial while $m_s\ge T$.
Retain the support of a number at its step
of extraction. Already extracted disjoint
numbers multiply outside the exponential.
No deletion applies to those products.

Spend spare cover as in Release §3. Remove
these mixed increments and mixed numbers
and the pure long regular terms. In the
remaining exceptional entries of the group
a flag in the ball is forbidden by the clean
test. An assigned flag outside it requires
cover at least $cR/b_s$. These terms can
also be removed. In the small-radius sum
the two errors are bounded by
$$
          C y^C\big(e^{-cD/b_N}+e^{-cR/b_N}\big).
$$
Flags (2) gives the same bound after continuing
on the unchanged integration. The power $K$
was chosen to beat the cost of restoring **all**
radii $\exp((p+C y^C)y^P)$, the inspection
choices and every fixed power of $M$. In this
cost the power on $y$ in the count is the
original window count exponent. The choice of
$D$ affects the tuple count only, without
enlarging the window or the inspection ball.

The remaining regular entry is precisely the
pure singleton, since setting all other source
variables to zero leaves its original transport
and an odd singleton has no scalar. Remove
its coefficient from the exponential and act
by it on the conditional ket without this
group. This identity uses Integrand (1)
on the projected excitations. It includes
all disjoint products with the packing and
the scalar factors. At fixed arguments of
this cut the action commutes with the earlier
conditional integrations by linearity.
For the next cut keep this very entry as
a regular marked input here, with its own
small radius, anchor and ordinary cover
reserve. Its bound is Release (2) and thus
its cost with the radius is below $y^{-6}$.
This provides the inductive estimate as
well as the identity on histories. More
explicitly, at each replacement compare the
two **exact** histories with just the earlier
replacements already made. Every future
group remains a microscopic mark at this
comparison. Thus a Lipschitz bound on a
discarded array is never passed through a
nonlinear decision to release a further
group. Equal-level actions obey the same
argument in source order. Summing the
fixed number of comparisons gives the claim.

The cover restriction bounds the degree of
a remaining monomial by $C R b_N^4$, using
the finite exterior dimension per site and
distinct formal coordinates. Its support
lies in a ball of radius $C R b_N$ about
the anchor. Choose the power in $D$ larger
than the power required for these degrees,
covers and displacements in Cuts §3, and
larger than the window radius exponent.
This order of choices closes the comparison.

## 4. Restoring the measured coefficient

Reassemble the original window functions on the
resulting histories. At fixed coordinates and
positions their outcome sums can now be
bounded pointwise before the absolute integral.
A bounded slot count with choices in polynomially
large windows costs at most a fixed power of
$y$. Retain $\chi$ of Cuts for one required
failure per level with a failure, omitting all
success levels. The other indicators are at
most one. Apply Cuts (4) on the fixed monomials.
The separated rows not counted in $b$ are
selected blocks. This also applies at $N$
to any corresponding last failed or never
eligible leaf whose centered letters are in
a polynomial neighborhood of its root after the
chain truncation. The assigned output
adjoints have no contact with a released
action on the short displacements by $D$.
At the fine end they already multiply the
output externally.

Use Release (2) at the regular successes
with the indicated cover exponent, absorbing
the $e^{C_0 n}h_s^k$ per monomial before the
sum. At a last leaf use the fixed-site
bound $C_\eta M^{1/2}e^{C_\eta y^\eta}$
of Release §4, with $\eta>0$ arbitrary.
Up to $C_\eta y^C e^{C_\eta y^\eta}$ and the
assigned column factor, the price for a tuple
of sites is at most
$$
 e^{-2\mathcal S}
 \prod_{\mathrm{selected\ rows}}
                   m_{r_0}^{7/5}m_s^{-9/10}
 \prod_{\mathrm{other\ rows}}m_s^{1/2}.                            \tag{4}
$$
One could replace $m_{r_0}$ in the gains by
the first level of fixed physical separation
in Cuts. Here all original supports have a
fixed margin, so the displayed common level
suffices.

For the descendant counts on any one level
with a failure there are at most $L_{l+1}^{4p}$
choices in all. This times $e^{-\mathstrut S_l^{3/2}}$
is at most one eventually by Step (3) with
$x_l\ge c y^\tau$. At the omitted success
levels the same counts without the exponential
cost a fixed power of $y$ in total. The choices
of levels cost $(1+N)^p$. Bound the first product
of (4) by $m_{r_0}^{p/2}$ and the second by
$M^{b/2}$. Since $m_{r_0}\le T L_{r_0}$, summing
(2) and using $\eta,\tau<\delta$ proves (1).
All replacement errors can alternatively be
summed over at most $(C_d M^4(1+N))^p$ tuples.

## 5. The graph projection

In Networks §4 expand every row at its fine
root only for the superpolynomial error of
Source §2. This costs a fixed power of $M$
by §2. Only a fixed number of extra windows of
radius $C(1+y)^2$ need exclusion in each
term for a single unused stretch. All other
subdivisions, reversals, straight connectors
and long pieces of $D'$ use the same procedure.
In the original marginal on the short pieces,
average the cell indicators of finite outcome
partitions with their coordinate tensors under
the independent rotations of each connected
component, exactly as in Networks §4. The
whole row list is invariant. Each component
now gives a singlet window with the original
slot positions and total outcome bound at
most a fixed factor per slot. Use (1), then
the rectangle argument there. Restore the
independent Haar factors on the long pieces
and the common measurable composition. This
gives the asserted projected estimate. It
does not assert projection to be harmless
for an arbitrary nongauge-invariant test
on $A$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
