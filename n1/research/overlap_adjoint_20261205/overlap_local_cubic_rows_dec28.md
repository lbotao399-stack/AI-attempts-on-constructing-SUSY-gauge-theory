# Local columns in simultaneous direct cubic contacts of the separated microscopic rows

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2, E10.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **e1309d2b0045ed88bf508cf3765179c6a3af6fb3**, including main
**2d93be5745249b536d976bcd826da33a5e233106**.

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

* [Local triples (1)–(3), §5](overlap_local_triples_dec28.md)
  **f614de4fa1322d8fe9cbab3db4d566ae9cb9e1ae**.
* [Contacts §§1–3](overlap_cubic_contacts_dec28.md)
  **40131377a7273332bb1858c04c5c6b6e4044d1d0**.
* [Raw (1)–(4), §3](overlap_breaking_multiple_contacts_dec28.md)
  **0fc03bbe0142dbaa54a6c0993bfe3b3cc686099c**.
* [Rays §3](overlap_breaking_rays_contacts_dec28.md)
  **f49dbe7b9e69e638c3c9f44890d7ba02c853df76**.
* [Paths §§1–5](overlap_unmasked_paths_dec28.md)
  **98f06b5d4b49ec73924d374882fc102e2e5a05f1**.
* [Count (1)–(5)](overlap_cubic_count_dec28.md)
  **754ab821fb82ba63845a55dbcbf29566f809fd5d**.
* [Projection §§1–6](overlap_cubic_projection_dec28.md)
  **4c37fdd332e5340d13ac04b75fa64ee323406e7e**.
* [Short (1)–(4), §5](overlap_cubic_short_dec28.md)
  **e44c2132bbd31df088fb26b9d04b30f0141cb7b9**.
* [Passage (1)–(7)](overlap_cubic_passage_dec28.md)
  **af52ab3b401a56e53af33e5457dde214489bd8ca**.
* [Orbit (1)–(3)](overlap_cubic_orbit_dec28.md)
  **b17b16feab336ea2023bc5fdf9f78f0fa0f3100e**.
* [Table (1), §4](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Moments (2)](overlap_spectrum_moments_dec25.md)
  **3ba214df5fb8784b392252b6ff4ea6bbcd7d7dc8**.
* [Averages (1)–(2)](overlap_breaking_multiple_averages_dec28.md)
  **36f952f57394c70196c4a27ee3ffef969b4c123a**.
* [Products §5](overlap_breaking_multiple_products_dec28.md)
  **e601c272cdd860351a63a6103559cb2939bde2b9**.
* [Triple (2)–(5)](overlap_ward_contact_triple_dec28.md)
  **dda31d028e02d17063eff537620e3fdbbe68ce2a**.
* [Hits §§2–4](overlap_equation_hits_dec27.md)
  **aaa6602a288cf37a07038f4ee8e9718a9e2f71b0**.
* [Cover (2)–(7)](overlap_coincident_marks_cover_dec26.md)
  **87856cdc0193ef70861945142f15425da0555f2b**.
* [Local §§2, 5](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Tests §§1–3](overlap_ward_physical_tests_dec28.md)
  **0eda90cd6b46283f7976103df5f25e05dc4898c9**.

## 1. Which terms are estimated

Use the full original polynomial Raw (1)–(2), without Raw (3).
Take the separated physical list $U$, prescribed widths of the
transported rows, smooth support margins and observations of
Contacts §1. In particular each transported row has its actual
$Ca^2$ site bound before the half powers, for spacing $a=a_N$.
Keep the actual common births and the joint equation correction.
Adjoin any fixed list of the sixteen local columns of Table §1,
with the original rank conventions and bounded deterministic
profiles. Each entry before the half powers is $a^2 h_{i,v}$
times the prescribed spin and profile factors at fine site $v$.
Use $M=a_0/a$, $y=x_N$, the top inverse coupling $\beta_N$ and
fixed selected period $d$ and observing level $t$.

Expand first by labeled ordered positions. A direct hit means
the term from $\theta^T C^{-1}(F^T\xi+r)$ in Raw (2), for the
physical placeholder $\theta$, charge matrix $C$, equation column
$F^T\xi$ or ordinary column $r$. Record the hits from **both**
types before classifying any cubic. Keep exactly the summands
in which every local label occurs in one of the following ways.

1. It belongs to a pair of Raw (1), including the ordinary
   fine half form.
2. It is a direct hit at a physical occurrence with at least
   two direct hits.

Use $\nu$ here for this partial sum, including its original
signs in the full output and the observations $(W,A)$ of Contacts.
There is no restriction on the other labels. In particular a
cubic with two local hits may be completed by a third path hit.
Each term uses a unique set of multiply hit occurrences and a
unique assignment of labels to their hit slots. Equal geometric
sites do not identify exterior labels.

For one such assignment let $r$ now count the multiply hit
occurrences, $p$ the number of doubles, $r_0$ the number of
triples with three local labels, and $j$ the number of ordinary
hits at these $r$ occurrences. For $r\ge1$ the variation of
this part, summed over the other choices, satisfies
$$
 \boxed{\displaystyle
  \|\nu_{\rm assignment}\|_{\rm TV}
    \le C a^j\left(e^{-c y^{1/20}}+
       {\bf1}_{p=0}\,\beta_N^{-(r-r_0)/2} y^{-r_0/30}\right).}       \tag{1}
$$
Use $\mathfrak m_N$ of Raw (4) with Rays (1) and the **individual
actual** local pair means. Write $\nu(U)$ for the unmeasured
marginal, $\operatorname{sgn}$ for the permutation of the grouped
to the given order. With no multiple hit,
$$
 \left\|\nu_{r=0}-\operatorname{sgn}\,
               \mathfrak m_N\otimes\nu(U)\right\|_{\rm TV}
       \le C e^{-c y^{1/40}}.                                       \tag{2}
$$
Consequently the whole designated sum differs from the same
comparison by at most $C y^{-1/30}$. On replacing the actual
local means by the joint numerical entries $G_{ij}$ of Table,
the resulting error is at most $C y^{-1/60}$.

## 2. Site prices and the other unpaired paths

Only the cubic in the gauge equation and its opposite in the
sixth part enter (1). Use the two actual derivative placements
and the common physical test in Triple §2. At each hit an ordinary
shift has precisely one extra factor $a$ relative to an equation
shift with the same column. Factor out $a^j$ on all distinguished
slots in the estimates. Each local $h_{i,v}$ is equivariant, has
a fixed Borel stencil and costs at most $C(1+\sqrt y)$ in absolute
value. Keep that factor inside its kernel, with the physical slot
it replaces. It produces no exposed color or end of a walk.
Thus, apart from these value envelopes, the fixed-root prices in
Count (2) with summable grouped kernel bounds are
$$
 a^{-1/2}(a^{3/2})^2=a^{5/2},\qquad
 \beta_N^{-1/2}a^{-1/2}(a^{3/2})^3=\beta_N^{-1/2}a^4 .
$$
The second uses Triple (3). Summing each physical root once
costs at most $C M^{3/2}$ or $C\beta_N^{-1/2}$ respectively.
For errors with a spacing power or stretched exponential we
can pay any fixed polynomial in $1+y$. This allowance will
not be used for the leading term in (1).

Truncate chains through $\lceil y^2\rceil$ blocks as in Count.
Fix scalar and gauge positions. Include the actual hit paths
as fixed targets in Paths §2. The new fixed stencils can be
avoided when choosing the working bonds for a stretch, just
as for the physical kernel windows. They supply no witnesses.
In the graph of Count §2 the remaining unpaired paths can
still point at any of the distinguished paths. A distinguished
local position requires no arrow. Include its root among the
physical supports for the distance partition even when all
the hits there are local.

At a component with no multiple hit use Paths §§3–4, with at
most one direct hit on its physical occurrence. At a component
with a multiple hit, no remaining path hits that occurrence.
Each remaining path has at least $5/2$ in spacing powers
before counting. The estimates of Count §3 give $9/4$ for
a leaf or a macroscopic cycle vertex, $(9s-15)/4$ for a
small cycle of length $s\ge3$, and $3/4$ for a small two-cycle,
with the extra $3/2$ for an output multiplication. In the
only borderline double components there are $k=0,1,2$ ordinary
two-cycles and no other remaining terminals. Their number of
prescribed centered slots is $1+2k$, since a third direct hit
would have classified the occurrence as a triple. Count (1)
gives the odd gain $M^{-3/2+\epsilon}$ against the root price.
Use that estimate on all required groups at once. For any
further unpaired path the total thus costs at most $C a^{1/5}$
after the small losses, also for $r=0$ by Paths. The same
reasoning with $k=0$ and no remaining paths gives Count (5)
on every exceptional fraction, with an arbitrarily small
power loss. For $r=0$ use Count (1) with no prescribed slots
or nearby supports. Fixed scalar sites and gauge stencils
in this application are bounded multipliers.

## 3. Scalar pairs and projections

The fine ordinary half form costs a further $a$ after its site
sum. For a mixed local and transported pair use Raw §3 and
Rays §3 with the distinguished walks fixed. To give the count,
the only exposed root of a grid against a local column must
be among the fixed ends. A terminal without a short rotation
or unused stretch must be in a polynomial neighborhood of
such an end or another walk end, as in Paths §2. There are
at most $C(1+y)^C(1+\lceil a^{-1/4}\rceil)$ of these ends
from the other walks. For a short path back to its own root
that root was already exposed. The exceptional terminal fraction
is at most $C(1+y)^C a^{15/4}$. The ray case costs at most
$C(1+y)^C a^{9/4}$ by Rays §3. Each weight has the two
$a^2$ factors, up to polynomial costs. A surviving local
against local entry has weight $a^4$ times a deterministic
multiplier and the actual singlet contraction. Include it in
the smaller gauge averages of Averages (2).

For the other pairs use Projection §3, with the births, on
the same lifts. All these discarded fractions and the fine
half form fit the $C a^{1/5}$ error by §2. With $r=0$ this
leaves precisely the comparison of Averages (1), proving (2).
With $r\ge1$ use the exclusions of Projection §2 also for
the additional small windows. Their cost in fraction per
hit root is at most $C(1+y)^C M^{-1/3}$ by Projection (1).
Every surviving hit root is at least $M^{2/3}$ bonds from
the smaller windows.

At each distinguished occurrence count the paths, omitting
the already covariant local factors.

* With no paths the insertion together with its possible slot
  is a singlet already.
* With one path, apply the rotation at its root. This includes
  zero length, since the rest of the insertion transforms at
  the terminal site. If the root is exposed it lies outside
  the $20M^{2/3}$ exclusion ball. The path crosses the annulus
  between $M^{2/3}$ and $2M^{2/3}$, which misses the fixed walks
  and the kernel. The monotone runs number at most
  $C(1+y)^C(1+\lceil a^{-1/4}\rceil)$. One part within this
  annulus has length at least $c M^{2/3}a^{1/4}/(1+y)^C$.
  This exceeds the required $\lceil y^6\rceil$. Its single
  adjoint has zero Haar mean, with the arbitrary-power error
  of Projection §2.
* With two or three paths use Projection §§3–5 for that
  actual number of paths. The maximal change of a terminal
  position from its root of incidence is still $C(1+y)^2$.
  The exclusions include both time faces of every intermediate
  ternary subcell in Projection §4. The added local stencils
  lie inside the kernel neighborhood and change none of the
  residues or free lines. The common projection uses the
  two metrics divided by three or the two oriented volume
  tensors divided by six.

Apply Projection §6 on all groups at once. Retain one common
fundamental Haar law for the connectors, larger averages and
graph test. The interior of each remaining group is a singlet
with one or zero slots according as it was double or triple.

## 4. The signed integral and its leading numbers

For chains longer than $\lceil\sqrt y\rceil$ or remaining
tree tails of length at least $\lceil y^{4/3}\rceil$ use
Passage (1). In Passage §2 the extra stencils fit in the
hit windows and impose no restriction on the eligibility
of another physical row. Their suprema cost a polynomial
after fixing the relative offsets. The translated lists
of Orbit still have one coordinate per double and none
per triple. In Passage §4 include the complete stencils
in the excluded balls of radius $C\lceil\sqrt y\rceil$.
No selected derivative acts on them. The common residues
and the number of translated patterns are unchanged.
Thus Passage (4) and (7) retain the full $M^{-3p/2}$,
and the loss against the remaining decay is polynomial.
For groups without a tree only the chain alternative can
require this argument.

On the short part apply Short §§2–4 with the following
first-step check. Each $h_{i,v}$ is evaluated on its entire
choice stencil even on a deficient branch. Include the
stencils in the connected cover of Hits §4 at the true
slot positions. The increase in cover size is bounded,
and there is just one distinguished occurrence in Cover
with the same square-zero label, carrying at most one
slot. As in Local §2 hold the union of the non-tree
stencil arguments in the actual link density of November
(12.6). The Jacobian cancels on returning to the Gaussian
integral. Derivatives on the density through order six
cost moments through degree twelve by (12.7). On the
remaining smooth chain and tails use the derivative bounds
of Hits §4 with those held coordinates fixed. Overlaps
use the same link once in the density. On an exceptional
entry use the value estimate. This adds a first-step
factor $C_\eta M^\eta$ for every $\eta>0$, including the
fixed Borel envelopes, and no derivative of a frame.
The initial cover cost still has exponent $14/15$ in $y$.
After that step Short (3) uses the same total over anchors
and weights $7/2$ and $3$. Extracted numbers may initially
cost a fixed polynomial in $1+y$ by the value envelopes
and Short (4). That polynomial is allowed in every error
of Short (1).

In particular for $p\ge1$ the cost after summing the roots
is at most $C_\epsilon M^{3p/2-7p/4+\epsilon}$.
For $p=0$ the error in using the product of the individual
unmarked means is at most $C_\epsilon M^{-3/2+\epsilon}$.
It remains to estimate the means without a power loss.
Divide out the grouped kernel majorant and retain the
actual site offsets. The transports have norm one. With
zero, one or two local entries the mean is bounded by a
constant, by Cauchy–Schwarz and Table §4 in the original
vacuum, even for coincident sites. For three local entries
at sites $v_1,v_2,v_3$, Hölder and Local triples (2) give
$$
 \beta_N^{-1/2}\mathbb E_0
       |h_{i_1,v_1} h_{i_2,v_2} h_{i_3,v_3}|
 \le
 \prod_{\substack{1\le l\le3\\\mathrm{hit\ slots}}}
 \left(\beta_N^{-1/2}\mathbb E_0|h_{i_l,v_l}|^3\right)^{1/3}
 \le C y^{-1/30}.
$$
Here the absolute product uses the three Euclidean norms.
This estimate uses no separation inside an occurrence.

Restore the exclusions involving the smaller gauge sites on
the numerical expression as in Short §5. This includes the
local pair sites. At fixed such sites the small fractional
cost allows their polynomial envelopes. The restored numbers
and exterior connectors are independent of those indices.
Sum the smaller averages against the remaining physical list
before taking its variation. Averages (2) now costs its
decaying error and the product of the actual means. Each
local pair mean is bounded by Table §4. Products §5 bounds
the marginal on every remaining sublist, including the
empty one. The other scalar weights have bounded absolute
sums at the prescribed widths. This leaves exactly the
second term of (1) after the root sums and restoring $a^j$.
The same uniform bounds and Moments (2) transferred in
Table §4 give the claimed $y^{-1/60}$ by telescoping the
finite product in (2).

These are estimates on the original signed extraction.
In the complementary sum at least one local label is an
isolated direct hit, an ordinary centered insertion or an
output multiplication. No assertion of vanishing is made
for this complement. In particular the unsubtracted single
contacts of Tests require a separate calculation. No new
uniformity in the period or in concentrated moving widths
is asserted.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
