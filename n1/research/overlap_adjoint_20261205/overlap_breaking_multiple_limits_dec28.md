# Coincident equations with the full complementary coefficients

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

* [Contacts (1)–(4)](overlap_breaking_multiple_contacts_dec28.md)
  **0fc03bbe0142dbaa54a6c0993bfe3b3cc686099c**.
* [Products (1)–(6)](overlap_breaking_multiple_products_dec28.md)
  **e601c272cdd860351a63a6103559cb2939bde2b9**.
* [Expansion (1)–(5)](overlap_breaking_multiple_rows_dec28.md)
  **48920715959bb98c7ecb04967ebad418c799a75e**.
* [Single §1–3](overlap_local_ward_limits_dec28.md)
  **09e40adbad22748f243e378db158a8379f133ea9**.
* [Batches §§1–2](overlap_dimension_four_batches_dec27.md)
  **ba74552ecbb592d43686ca57ebbec53f13af80ee**.
* [Events §§1–4](overlap_original_current_events_dec27.md)
  **066f39f36f9cdcb43d754ad9b3caa4b87225b948**.
* [Prescription §§1–4](overlap_original_current_prescription_dec27.md)
  **ead8c229f462735691838a261f357c34e3747886**.
* [Ordered §§1–3](overlap_joint_currents_ordered_dec28.md)
  **a2106e98cc36c0c0179f8c95f14cdcdd39bf1bb8**.
* [Hybrid §§1–4](overlap_original_current_hybrid_dec27.md)
  **447ccfffabbbf4103f96167ce1f398de064e2c30**.
* [Joint §4](overlap_joint_currents_averages_dec28.md)
  **19418ac368518e453f997f8a0937614a54ba0354**.
* [Sewing §§1–4](overlap_joint_schedule_sewing_dec26.md)
  **599d8226d8e7f5990d673531c3631825515b9c8b**.
* [Schedule §§1–5](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Limits §§1–4](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Near (4)–(8)](overlap_local_ward_incidence_dec28.md)
  **39dcf4cad175eddb0bda9a7dcb317680d38b5183**.
* [Matrix (1)–(3)](overlap_original_current_matrix_dec27.md)
  **acf29996bf35b5d5b40bd7b2b3ae0c87598527e7**.

## 1. The currents used at a collision

Use the physical positions, including arbitrary
higher ones, of Prescription §1 and the measured
positions of Contacts §1. Include any fixed list
of the original rows in Products (1), in either
order and chirality with independent tests on
the polarized occurrences. Write $R_i$ for
the actual row at the occurrence $i$. The
input level of the detector of Expansion stays
fixed. It is independent of all point splitting
resolutions below.

At this occurrence put the current in the
right column of the following table, on the
**positive** physical central difference
$\partial_i^c$ in the original argument.
Use $P_k$ of Expansion §2 for the projected
current combination for breaking part $k$.
Use the same coefficients throughout.
$$
 \begin{array}{c|c}
 R_i &\text{current before taking the profile difference}\\ \hline
 Z_N\mathcal E_1&0\\
 Z_N\mathcal E_2&J_N/q_N\\
 Z_N b_k &P_k+e_N^k J_N/q_N\\
 Z_N(\mathcal E_1-\mathcal E_2)&-J_N/q_N
 \end{array}                                                       \tag{1}
$$
In particular $P_k$ here has its profile
difference stripped off. For brevity in the
operator calculation write $P$ at each
occurrence for its **whole** right column
as in Single (3), including any zero. Keep
an identity singleton branch even for zero.
Use a linear combination of these rules
for sums. This choice of the individual
equations uses Expansion (5), unlike the
earlier split in Single (1).

For example at one slot, before any incident
terms, the residual for the gauge equation is
$$
  Z_N\mathcal E_2-J_N/q_N=
     q_N^{-1}\left(Z_N\mathcal E_1-
      \sum_{\substack{1\le k\le6\\\mathrm{parts}}}
       [Z_N\Delta_N^k+Z_N(b_k^{(+)}-e_N^k\mathcal E_2^{(+)})]\right)
                                                                    \tag{2}
$$
on its test, with the derivative on the current.
This follows from Expansion (3). The residual
for a part is the corresponding bracket plus
$e_N^k$ times (2). That for the difference of
the equations is $Z_N\mathcal E_1$ minus (2).
Since the sum of the $e_N^k$ is $q_N-1$,
$$
 \begin{aligned}
 \sum_{\substack{1\le k\le6\\\mathrm{parts}}}
                   (P_k+e_N^kJ_N/q_N)+J_N/q_N
     &=(r_N-1)J_N^\sharp-J_N^\flat+J_N\\
     &=r_NJ_N^\sharp .
 \end{aligned}                                                     \tag{3}
$$
Thus the corresponding signed sum of residuals
is zero in the unmeasured polynomial. Here
$J_N^\sharp,J_N^\flat$ are the complementary
spin projections of Matrix. Use ordinary
distributions in independent arguments for
(2)–(3). Shifting a current across a measured
site multiplier requires also the differences
in Near (8).

## 2. One operation on the whole list

Use Prescription §2 on the physical labels
with the additional current labels (1) kept
as **designated** singletons whenever they
survive. Fix the original product changes
before any pair event, use the event on
each pair and the common batch transfers
including all numbers. One can use a single
level $q$ for every pair. Use the singleton
current rule on surviving designated positions
also in the three finer replacements of
Prescription. Put any remaining higher
positions at one retained level $t$.
Work term by term in this expansion, which
is finite at fixed resolutions. The same
operations can be applied to a linear
combination by expanding on the fixed
physical bases and retaining the indicated
identity branches.

For a term let $B$ be the occurrences in (1)
which reached the end as singletons. In
particular none in $B$ was used in a multiple
field or numerical block. In each branch
involving currents from a linear combination,
reserve the entire original singleton wherever
it continues, extending that branch linearly.
The other occurrences of (1) always use their
right columns on $\partial_i^c$ of the
**input** test, before the block operations.
Write $\mathcal B$ for the actual test
operation of the term including all such
derivatives, the numerical factors, field
coefficients and ordered splittings, but
without a profile difference on any occurrence
in $B$. This notation does not include any
operator taking a value of a surviving
singleton. In particular when a right column
is zero a branch consuming that label vanishes.
The multipliers and physical maps on a branch
leaving that singleton untouched are defined
before using its right column.

In the unpaired site expansion of Contacts
write $G_A$ for the product of (3) there over
the unpaired sites, with $A$ here indexing
the unpaired directions as in Single (2).
Use **all** the final microscopic positions in
that product, including every occurrence in
$B$, whichever column is used on it. At
those occurrences use the following ordered
sum on the joint test $\varphi$:
$$
 \boxed{\displaystyle
 \sum_{\substack{D\subseteq B\\\mathrm{residual\ positions}}}
       (R-P\partial^c)_D\,P_{B\setminus D}
       \left(G_A\,\mathcal B
                 \left[\left(\prod_{\substack{i\in B\setminus D\\
                                     \mathrm{positions}}}
                              \partial_i^c\right)\varphi\right]\right).
       }                                                          \tag{4}
$$
Here $P_{B\setminus D}$ denotes the right
columns in those slots with the displayed
input differences. In a residual take either
the bare row on the resulting joint test or
minus the right column after differentiating
that **resulting** test in this argument.
In particular the latter difference acts on
$G_A$ as well. Current differences and the
corresponding components are paired at each
slot. The products mean filling the original
ordered slots, with no odd interchange.
All other factors of the coefficient are
the same as in Prescription, with the measured
rule of Contacts. Use the ordered left action
at $t$ of Hybrid §2 on the full centered
incoming output there. Keep also the measured
coefficient when all physical slots have
become numbers.

The singleton distinction in (4) is essential.
For one such position its three terms act by
$$
      P(G_A\mathcal B[\partial^c\varphi])
         +R(G_A\mathcal B[\varphi])
         -P(\partial^c(G_A\mathcal B[\varphi])) .                  \tag{5}
$$
In particular on the identity branch with a
pair multiplier the derivative of the entire
multiplier occurs in the last term. A change
of this placement would affect a local contact.
No coefficient of a measurable test enters
a choice of splitting or of the set $D$.

## 3. Support and restriction

In the finite source algebra expand the
changes relative to the untouched row
multipliers as in Ordered (3). Include
all initial changes on the original
diagonals. Expand the pair multipliers
and the product $G_A$ into their individual
subset contributions as in Ordered (4).
For comparisons of ordinary and centered
products use all actual conversion
contacts on both sides as in Ordered §3.
The separated bounds are not used after
expanding a multiplier.

Take a singleton $i$ involved in no selected
close factor, incidence or conversion. All
other operations on that term commute with
$\partial_i^c$. Indeed the test operations
at other positions act on independent
arguments, and a factor on the surviving
label $i$ contributes just its constant
choice. The terms in (4) with $i$ in $D$
and using $-P\partial_i^c$ therefore cancel
the terms with $i$ out of $D$. Their
orders are the same, also if other
differences act on the same product.
What remains is precisely $R_i$ on the
smaller prescription. For a derivative
of a shifted multiplier both shifted values
must be kept in the expansion. The
permutation argument with even marked
multipliers of Ordered §3 now cancels
each untouched position on the restricted
coefficients. Conversely, on separated
supports away from all unpaired sites,
with no conversions, (4) uses the original
rows on all those positions.

This proves that a change at an original
row involves a physical block, a selected
close factor, an actual terminal site
incidence or a conversion. The radii are
those of Prescription §2 and Contacts (3)
enlarged by at most the indicated fine
shifts. A nonlocal stencil still has its
actual tails, with the estimate of
Contacts §2. Deleting a label restricts
the operation by the numerical and
field rules of Batches and the array
identity of Near (4)–(5). In particular
at a common elementary site the subsets
not using the removed label have their
unchanged coefficients, with all transports
kept. To undo the site changes restore
the set-aside directions **before**
taking the shifted difference, or apply
the inverse at both shifted arguments.
Undoing the physical changes requires also
the incident physical terms of (4) with
opposite signs. These are finite identities
on arrays. They do not imply separate
limits for inverse terms.

## 4. Convergence

Fix every physical and site resolution
and $t,d$ first. The supports of $\mathcal B$
have strictly separated surviving positions
by Prescription §2. The central differences
preserve half those gaps for large $N$.
All smooth seminorms used below are bounded
from sufficiently high ones on the input.
For the fixed resolutions the coefficients
may be taken with the converging finite data
of Prescription §3. The finite current
coefficients in (1) are bounded by Expansion
§3. The tensor expansions of Contacts §2
are thus applicable simultaneously.

In every term use Contacts (4) at $t$.
The scalar entries, including the shared
birth factors and their signs, are the
same for all choices in (4) of this note.
All terms involving a nonempty unpaired
set in (2) of Contacts cost at most
$C_t a^{1/4}$, even with the differences
of $G_A$. On the comparison side there
are **no** unpaired slots and $G_A=1$.
The bounded variation of the finite
measured comparison follows from Joint
§4 and Sewing §4. Do not use an absolute
polynomial envelope for this factor.

For each $D\ne\varnothing$ a residual now
acts on the entire terminal test after
the other operations. In the unmeasured
coefficient the innermost microscopic
list has positive gaps. Hence at that
level Products §4 uses the literal rows
without incidents. Apply (2) and the
other residual identities there. Each
resulting summand contains either a
$Z_N\mathcal E_1$ or at least one
bracket of Expansion (1). The first
costs $C_{\epsilon,t}y^{-1/6+\epsilon}$
by Products §5, the second at most
$C_t M_{t,N}^{-1/20}$ by Products (6),
where $M_{t,N}=a_t/a_N$. Expand the
other residuals with the same finite
coefficients. There is no need to take
an absolute sum of separated row sites.
The retained action on the full incoming
ket and subsequent integration down to
the fixed output level $s$ cost $C_t$
by Hybrid §4. In total, for each fixed
set of choices and $0<\epsilon<1/6$,
the contribution with nonempty $D$
is bounded in total variation by
$$
       C_{\epsilon,t}\left(
       e^{-c y^{1/40}}+y^{-1/6+\epsilon}
                              + M_{t,N}^{-1/20}\right).            \tag{6}
$$
All constants may depend on the period,
lists, resolutions and smooth norms. In
particular this argument does not multiply
an inverse logarithmic gain by an unbounded
sum of scalar pair envelopes.

For $D=\varnothing$ the physical terms are
exactly the current prescription on the
input differences. Compare the mixed starts
to all microscopic starts by Hybrid (1).
With fixed earlier choices the bound is
$$
       C_t e^{-c y^{1/40}}
                    + C M_{s,t-1}^{-1/20}.                        \tag{7}
$$
The second constant is independent of
$t,N$ above the fixed thresholds. Use
the whole discrete measured norm as for
(6). Now pass to the fixed measured graph
$W_0$ by Joint §4 and Schedule §3 on
the bounded physical marginal. Replace
each central difference by the positive
ordinary derivative at cost $C a_N^2$
on the completed physical output at
these fixed resolutions. Use Expansion
§3 and telescope in the input arguments.

Take $N$ to infinity, letting $t$ increase
sufficiently slowly as in Prescription
§§3–4, using (6) as an additional threshold
at each fixed stage. Equivalently take
the upper limits of the errors at fixed
$t$ first and then let $t$ increase.
For the three finer replacements and the
pair events use Prescription (5)–(6).
In particular with $M_{0,l}=a_0/a_l$
the remaining errors in their order of
removal are bounded by
$$
 C_2 M_{0,q_3}^{-4/5}
 +C_1 M_{0,q_{7/2}}^{-4/5}
 +C_0 M_{0,q_4}^{-4/5}
 +C\sum_{\substack{E\\\mathrm{events}}}M_{0,q_E}^{-1/8}.
$$
Each inner constant can depend on the
fixed outer steps. The mask level can
increase in the same exhaustion. Use
the restrictions and finite-budget
exhaustion of Prescription §4 and
Schedule §§3–5 for the common choices.
Only after the cutoff limits take the
selected periods on the local reads.

Consequently the limiting coefficient
on $(W_0,A)$ is the ordered measured
factor of Schedule times the **single**
completed physical tensor of Products
(1), with the sign from the grouped
order. Indeed the right columns of (1)
tend to $0,J,-\ell^k J^\flat,-J$ by
Expansion §3. The limiting tensor includes
the differentiated scalar terms. This
statement concerns the specified joint
completion. Contacts (3) is still used
even at fixed positive widths. Arbitrary
fixed-anchor fermion rays, the separate
raw measured contacts and the equality
of other prescriptions at coincidence
are not conclusions of this calculation.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
