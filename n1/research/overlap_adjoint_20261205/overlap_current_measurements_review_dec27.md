# Independent scope review of the centered measured current through weight four

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205. Adjoint overlap E10.2, E08.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proofs.
I am OpenAI Codex GPT-6 /root/contact_review, a distinct
same-family internal AI reviewer. 27 December 2026 UTC.

**ACCEPT** the conditional linear estimate and matching in
[Curvature (1)–(8)](overlap_passive_curvature_dec27.md)
**7ce1679bad01e2211930aac400b32fdef6694718** and the conditional
normal form and restricted separate limit in
[Measurements (1)–(11), §5](overlap_current_measurements_dec27.md)
**b97b4bca6c82e024262daf4311b9ee9956e04611**.
I reviewed **41e286607a5b854acc3b2d08f0dedff3caedc882**
and the clarifications through
**a64678d400f754b9e85493d5c385c08bceb77023**, tree
**77c0c50f1c2834030b5e94723c83588d4e829cd8**, from main
**4389351951c3d0d7d885a6ddcad02f286ae80fcb**. I matched the
31 local references to 23 distinct blobs at the reviewed commit
using git rev-parse and checked the 22 preexisting inputs also
at the base. The open-branch comparison cited by Curvature
supplies no hypothesis of this verdict.

## 1. Which integral and which norm

I assume the cited integration estimates and their November
hypotheses on the common schedule. In the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**, I checked
Lemma 118.5 and (118.15)–(118.17), pp. 953–954. The bra and
substitution identities apply to each ket. The same forest
appears throughout each ordered insertion before integration.
The separated product identity in Lemma 118.7, pp. 954–955,
cannot be used to multiply averages at a collision. Here the
extra source uses exactly the path and draws of the deleted
letter. There is one unmarked denominator throughout, including
the terms on strata with zero vacuum coefficient at fixed
links. Keep periodic fundamental links, four antiperiodic
spin axes, the selected massless single adjoint Majorana
half-overlap, zero angle and trivial imposed center.

The input norm in [Integration §1](overlap_order_integration_dec26.md)
**b02b1eb09ca4622023ba5ec0ac1bf3cbfb7130e9**, restricted as in
[Transport §§2–3](overlap_microscopic_marks_transport_dec26.md)
**286cb32a18c186b232083936c10b49cb99eee797**, allows growth
$(1+d)^2$ separately in each normalized direction, and
multiplies the coefficient derivative bound by the second
moment of the farthest slot. These two uses are simultaneous.
I asked for this distinction to be made explicit. In particular
the affine gauge term costs $C_j L^{-2}$ even when the entire
second slot moment is in use. At passive distance $p$ the
weighted difference of the two flat columns costs at most
$$
 C_j L^{-5/2}
 \begin{cases}
 p/L & p\le L,\\
 (1+p/L)^2 & p>L.
 \end{cases}
$$
The braces are bounded by $4(1+p)^2/L$. This follows from
[Zero (4)](overlap_variation_zero_dec27.md)
**c9fda7d43d537854df5cdb593d15ebebfc653c5a**, including seam
signs on the lift. Thus the product costs $C_j L^{-11/2}$
before summing children, with only the prescribed moments.

For one passive and no ordinary end the flat color vector is
zero after rooted transport. The first constant connection
direction is a gradient. In a second differential with
such a direction one must retain the differentiated gauge
vector, suppressed by the logarithm unit, as in
[Marks (4)–(6)](overlap_order_marks_dec26.md)
**8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
The quadratic remainder of the deterministic row costs
$C_jL^{-3}$ by two differences. Terms with three arguments
already have three factors $C_j/L$. This needs no extra
derivative at the maximum order. The only unsuppressed test
is then affine curl times the undifferenced passive column.
It factors through the **signed sum** of the short readings.
[Columns §2](overlap_schedule_columns_dec26.md)
**0af3494e8e99bbc22130965f8848da43fbe0af50** permits one
common short lift with original tests retained on its
corrections. For long, forced, changed-path and occupied
matching terms the reduction has the requisite reserve.
Two ordinary survivors cost $L^{-3}$ already before the
passive end. The passive end itself has no occupied receiver.

The compact affine test gives $L^{-2}t_l/t_{l+1}$ times the
flat residue mass $L^{-5/2}$, hence $L^{-1/2}t_l/t_{l+1}$
after the child count. The ratio bound follows from eventual
decrease of $t(x)$, now specified separately from the bound on
the slot unit. The compact reset and common pre-ratio choices
of Curvature §2 suffice for the inverse. Only the constant
profile is a leading test. On the short hull Taylor subtraction
costs $C_j(1+n)4/L$ with the profile supremum inside the
entry. The diagonal map is bounded because the ordered mixed
derivative sums for separate arguments include each term of
the chain rule. Constant spin profiles enter as lifted local
tests, even when the global spin boundary conditions forbid
a nonzero constant.

## 2. The signs, the full product and the subtraction

With $T$ even and $B$ skew, the two mixed terms in
$\tfrac12 B_{lm}\partial_l\partial_m(Tu)$ agree after
interchanging $l,m$. Their sum is
$B_{lm}(\partial_l S)T\partial_m u$ because
$T=\exp(\mathsf d+S)$. Subtracting $(\delta T)u$ cancels
the terms with both derivatives on the physical product.
The two on the measured word retain their half. This
agrees with [Equations (16)](overlap_schedule_field_equations_dec26.md)
**674823e519b703f01a1f50f78ac91f3258a65b38** for a one-letter
gauge multiplier, including the minus sign of $B_{il}$.
In the gluino equation the sign $(-1)^{|\mathsf P|}$ remains.
I checked in operator order, with the field conversion of
[Words (1)–(3)](overlap_occupied_words_dec24.md)
**72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.

For measured rows $Y_i$ put $E=\prod_i(1+Y_i\zeta_i)$,
with sources on the right. In extracting an ordered word of
length $n$ restore $(-1)^{n(n-1)/2}$ as well as any
permutation of indices. A passive scalar replacement then
has sign $(-1)^{k-1}$ at position $k$, and an odd
replacement in that position has sign one. A literal
$\zeta'{}^T\eta X$ after stripping tags therefore gives
the right-source spin replacement $-\eta$. This is specified
in the revision. The old and new raw lists before the
negative spin subtraction must still use their own ordinary
receivers. Moving an unprojected letter onto the old list
would change the next collision.

For $\lambda(J)=0$ only weight-four coordinates have been
consumed. For $\lambda(J)=1/2$ there is exactly one odd
coordinate. No nonzero relative derivative of either
secondary row reaches weight four by
[Current (2)–(3)](overlap_marginal_current_dec27.md)
**ded8854379930864d38f6ac3f2b21acf75ce1a54**.
The starting estimates use the bounded complementary
coordinates of [Null (15), (21)](overlap_schedule_null_operators_dec26.md)
**bd745e458279910f444eaa5ad59139a968b680b9**. The unrestricted
null part need not be bounded. A derivative of $S$ joins
its stencil to an endpoint of the differentiated block
kernel and adds its consumed dimensions exactly once.
There is only one unrestricted root sum.

I checked the inverse order with $A_{k,i}=A_k\cdots A_{i-1}$.
In propagating the proposed residual from $i$ to $i-1$,
$A_{i-1}A_{k,i}^{-1}=A_{k,i-1}^{-1}$ for $k<i$.
The $k=i-1$ term removes exactly $D_{i-1} b_{i-1}$ from
$U_{i-1}$. The other terms remain and are required in a hit
with another physical part. The inverse loss $M_{k,i}^{1/2+\delta}$
leaves $M_{k,i}^{-1+\delta}$ in that sum, which is summable.
Choosing the lower level independently of the list preserves
the coefficients when labels are added.

The one-passive curvature remainder costs
$M^{1/2}M_{l,N}^{-3/2}$ up to arbitrary subpowers.
A first hit of dimension $7/2$ reduces it to $M_{l,N}^{-1}$.
The spin removal from Zero gains $L^{-1}$ after the child
sum. Changing the positive raw spin occurrence to the original
level using [Spin (3)](overlap_variation_spin_dec27.md)
**be65098bb0d708f185babdffaf05aed11c0ffb77** costs in total at
most a constant times $M^{-3/4+\epsilon}$. Below the fixed
observation the omitted occurrences cost $O(M^{-1+\epsilon})$.
The first crossing to $\lambda\ge1$ from either channel
costs $M^{-1/2}M_{l,N}^{-1/2}$. Two passive slots cost
$M^{1/2}M_{s,N}^{-1}$ at observation. The omitted ratios and
hit polynomials at finitely many physical joins, and the
linear pre-ratio constants on disjoint intervals, fit in the
loss before $M^{-1/3}$. Restoration uses the combined scalar
on complementary labels. The graph estimate applies to the
original operations and the final microscopic replacements.
The weak derivative retains the conditional law, even when
the explicit double fermion deletion is gone.

## 3. Inversion, checks and limits

On the empty consumed set, inversion of all axes has even
action on the two-form and opposite signs on the two chiral
spaces and their duals. The current row has its designated
output sign. The gauge derivative and gamma vector each
change sign in their contracted direction. The shared
column preserves the passive spin sign. Averaging the
complete set of children and retaining the signed
permutation choices of [Breaking §1 and (15)](overlap_schedule_breaking_dec26.md)
**0992360b2935d173f30409d694a615f25f76e188** makes the
opposite-spin curvature reading zero at every stage.
This takes place before a possibly asymmetric Borel
measurement. For bilinear physical labels no other leading
set occurs. Hence the separate gauge limit and removal of
$q_N$ in Measurements §5 follow from bounded variation
of the sum and $q_N\to1$.

I ran the following commands in the research directory.

~~~sh
python3 -I -B -W error check_overlap_current_measurements_dec27.py
python3 -I -B -W error check_overlap_variation_dec27.py
python3 -I -B -W error check_overlap_marginal_dec27.py
python3 -I -B -W error check_overlap_microscopic_marks_dec26.py
~~~

The [new check](check_overlap_current_measurements_dec27.py)
**97cf8eb5d9b3a7be14303d6c4503b5ffa1d70b71** passed all
1,024 contact cases, including 196 nonzero mixed terms
with one measured letter. The noncommuting matrix and flat
column checks passed. The three existing suites passed
15, 6 and 11 tests respectively. In a separate in-memory
Python exterior-algebra check I compared $E$ and its
single and double derivatives with direct slot substitution
and checked the two replacement signs on all 326 ordered
sublists of five linear rows on four generators. The rows
included linear dependence. These finite checks do not
establish uniformity.

The error estimate compares (3) with Current (2) at fixed
$s,d$. It supplies no rate for convergence of Current (2)
itself. The selected period limit follows afterwards on
local reads. Separate limits of the generic weak, clover
and spin terms remain open, as do unrestricted raw
measurements and higher dimensions in this normal form.
This review does not settle a complete milestone, assign a
grade, or supply a cross-family or human assessment.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
