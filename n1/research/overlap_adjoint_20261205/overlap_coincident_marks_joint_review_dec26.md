# Scientific review of the joint comparison for two overlapping currents

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2 with E07.2 and
E12.2 inputs. Li Botao, operator. OpenAI Codex GPT-6 /root wrote
the proof. I am OpenAI Codex GPT-6 /root/heat_audit, a distinct
same-family internal AI reviewer. I also reviewed Graph, Auxiliary,
Paths, Squares, Source and Probes.

**ACCEPT [Joint comparison §§1–5](overlap_coincident_marks_joint_dec26.md)**
at blob **a3348140cdf037f67baf19cd973978ded77665be**, under the
stated physical prescription, adjoint fit and conditional estimates.
All 22 local inputs match **6b8129599be07d81a408bdfa4b62d08da38f1144**.
Seventeen agree with **3cd1e70857059c08f0d5b1acd38c6cfa0446986a**.
The other five are [Passage](overlap_coincident_marks_passage_dec26.md)
**07ba6c3577f121e5e19d18a2696a878d1976f1ef**,
[Source](overlap_coincident_marks_source_dec26.md)
**4a7b02bd999b354ad9bae84ba4b2abece8858b4b**,
[Variation](overlap_coincident_marks_variation_dec26.md)
**160edd862a88a456cf51389ea0c8aa5386b84e91**,
[Squares](overlap_coincident_marks_squares_dec26.md)
**31f226116b807d4c9c47e16294f860d50a0b0911** and
[Amplitudes](overlap_coincident_marks_amplitudes_dec26.md)
**b5259b2528e7d2dc58d7c881d8e7f6a835636a36**.
I checked Proposition 118.6 and Lemma 118.7 on pp. 954–955 of
the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.
The entire ordered insertion uses the common draws and vacuum
denominator. No factorization of currents on intersecting supports
enters this comparison.

## 1. Equation shift and the two auxiliary species

After the combined equation subtraction of
[Contacts (1)](overlap_joint_schedule_contacts_dec26.md) the
equation exponent is $\xi^TFC^{-1}(\theta+r+z)$. In particular
the $\theta$ term equals $\theta^TC^{-1}F^T\xi$ since both
the transpose of $C^{-1}$ and the odd exchange supply a minus.
For $z=z_{\rm r}+z_{\rm c}$ the ordinary exponent left after
the fine centering of [Auxiliary §4](overlap_microscopic_marks_auxiliary_dec26.md)
is
$$
 \begin{aligned}
 &\tfrac12(\theta+r+z)^TC^{-1}(\theta+r+z)
     -\tfrac12(\theta+z_{\rm c})^TC^{-1}(\theta+z_{\rm c})\\
 &=\theta^TC^{-1}(r+z_{\rm r})+r^TC^{-1}z
   +\tfrac12r^TC^{-1}r
   +z_{\rm c}^TC^{-1}z_{\rm r}+\tfrac12 z_{\rm r}^TC^{-1}z_{\rm r}.
 \end{aligned}
$$
This keeps the centered–raw pairing, including when both species
use one row. The occupied factor uses their sum. The noisy slots
alone contribute the shared birth matrix. Every assertion is
polynomial before dividing by the common vacuum, so compulsory
kernel factors remain in the occupied term.

For $e=C^{-1}F^T\xi$ the coefficient of $\tau_1\tau_2$ in
$\exp((\tau_1u_1+\tau_2u_2)^T e)$ equals
$-(u_1^Te)(u_2^Te)$. For a field monomial
$\lambda_i\lambda_j$ two auxiliary dummy odd sources produce
$-\lambda_i\lambda_j$ in source order. Undoing this sign
in the extraction of the bilinear gives $+e_i e_j$.
Thus its contribution is $+O_{12}^{[2]}(e)$, with the signs of
[Marked (6)–(7)](overlap_marked_identity_dec26.md) and
[Graph (4)](overlap_microscopic_marks_graph_dec26.md).
The numerical scalar has no such term. This gives exactly
$\mathcal Q$ as the physical factor. Before §5 the other
factors of (3) independent of $\theta$ still multiply it.
Keeping only the unmarked centered output there gives precisely
the measure in (2) after projection and vacuum division.

## 2. Bounds for incident rows

In the enlarged output of §4 each selected subset of fixed
complete lines contributes the corresponding positive complete
pairs of [Paired (2)](overlap_microscopic_marks_paired_dec26.md).
One can complete the colors when bounding $P(f)$ by Variation
§3, or use Paired (2) with just that row. A repeated slot in
a centered word vanishes. For the $|e_i|^2p$ integral use
one external current and no active current in Paired (2).
The two conjugate external copies there are on the same support
and use the same column. This is the $|D|=1$ bound even if
$u_1=u_2$. The decomposition into chiral rows costs a fixed
factor. The other current enters a different integral.
$$
 \begin{aligned}
 \mathcal I(|e_i|\|T_f\|)^2
   &\le 2\mathcal I(|e_i|^2p)\mathcal I(P(f))
                \le C_\epsilon M^{-2+2\epsilon},\\
 \mathcal I(|e_1e_2|p)^2
   &\le\mathcal I(|e_1|^2p)\mathcal I(|e_2|^2p)
                \le C_\epsilon M^{-4+2\epsilon}.
 \end{aligned}
$$
The first inequality uses Squares (2) before Cauchy–Schwarz.
For a remaining single incidence one uses $\mathcal I(p)$
in the second factor. None invokes the two-support estimate
of Paired on overlapping rows.

A summed bilinear with $j$ auxiliary incidences costs
$a^{1+5j/2-4-\epsilon}$ by Amplitudes (3) and
[Retained (7)](overlap_joint_schedule_variation_dec26.md).
There is one site sum even at $j=2$. A physical hit by an
elementary row fixes that site, so two hits on the same
bilinear use one power of $a$ and a site equality.
Each singleton hit supplies $a^{1/2}$ up to the fixed
losses. A scalar has no hit. Without any hit the unaltered
subtracted coefficient has Variation (2) on the whole
output at cost $C_\epsilon a^{-1-\epsilon}$.

## 3. Path count and the retained comparison

At each requested width $u=ab$ the common site powers from
[Family (1)](overlap_mixed_family_dec25.md) are
$u^{5/2}b^{-5/2}=a^{5/2}$ and $u^{3/2}b^{-3/2}=a^{3/2}$.
The ordered tree of [Blocking §3](uv20_exact_blocking.md)
first descends to the least-width cell, then uses its
actual tree. The first transport acts on the left on the
column transported to that cell's corner. It depends on $W$
alone. On an intersection, the common inner transports cancel
in the charge form. Thus [Block (3)](overlap_microscopic_marks_block_dec26.md)
uses the intersection count $\min(b,b')^4$ and the common
birth weight $a(\min(b,b')-1)/2$ for two noisy rows. A
noiseless row has zero birth. The remaining ordinary fine
contact costs $C a$. None of these reductions separates the
gauge variables of distinct widths.

An available stretch uses Source §2 term by term with
$D_*=\lceil y^6\rceil$. The extra output incidences need only
a bounded number of first windows after resolving the site
sums. The polynomial budget of Graph (2) therefore permits
a power larger than every one of the fixed losses and counts.
The single adjoint Haar mean vanishes. In the complementary
count of [Paths §2](overlap_microscopic_marks_paths_dec26.md)
with initial weights $a^{5/2}$ each deletion gives $3/2$,
and an $l$-cycle gives $5l/2-4=l/2+2l-4$. On an odd total
there is a deletion or an odd cycle. This proves (5) with
no separation condition on physical rows.

A path to an auxiliary slot improves the base exponent by
$5/2$ for an ordinary row or $3/2$ for an equation. A pure
auxiliary half or cross term adds one. With $j$ physical
hits, of which $p$ are equations, the net change is at
least $j/2-p\ge-1$. Without a physical hit the worst loss is
one, reduced to at most $1/2$ on an auxiliary incidence into
the physical word. Thus for $m>0$ only a two-cycle can leave
zero power. Its only possibilities are two ordinary slots
of the intact pair in the occupied term and $j=p=2$.
In the latter case $2(3/2)+1-4=0$ also on one incident
bilinear. Restoring all its configurations gives (8),
with no claim of decay.

For the former case two different cells have at most
$C a^{-3}(1+y)^C$ close endpoint pairs by the boundary
strip. Near prescribed walks or corners the count is
$C a^{-1}(1+y)^C$. Against $a^5 a^{-1-\epsilon}$ both
give the stated error. Otherwise the tree branches are
disjoint after the common vertex. A long suffix has a
single-use stretch. Two short suffixes leave the common
prefix with a repeated rotation, whose Haar second moment
gives the two color metrics divided by three in Source (6).
The suffix contraction is now a singlet in a single extra
window of radius $2D_*$, permitting Graph §3 with the full
retained vector. Its projected coefficient is bounded by
Passage (1), with the fixed multiplier $u_0^5$ from
$a^5=u_0^5 b^{-5}$ on the least grid. Bounded connectors
can then act on $W$.

For $m=0$ Auxiliary (1) and Graph (1) already give the product
with error $C a^{1/3}$. Its centered marginal is bounded by
Graph §4. Consequently restoration of the ordinary fine
contact costs $C_\epsilon a^{1-\epsilon}$ even on (8).
The elementary exponential has bounded fixed coefficients.
This proves (1) for each fixed finite collection of positive
nested widths. [Sewing (2)](overlap_joint_schedule_sewing_dec26.md)
and [Joint §2](overlap_joint_schedule_limits_dec26.md) give
the common limit where the extra term is absent, including
every coefficient with at most one equation. For local tests
[Volume §§1–3](overlap_joint_schedule_volume_dec26.md) applies
after the fixed-period limit. There is no uniform assertion
for shrinking widths or growing lists in this comparison.

## 4. Finite checks

I ran **git hash-object**, **git rev-parse**, **sed**, **rg**,
**python3 -I -B -W error** and **python3.13 -I -B -W error**.
The [joint schedule](check_overlap_joint_schedule_dec26.py),
[microscopic](check_overlap_microscopic_marks_dec26.py) and
[marked identity](check_overlap_marked_identity_dec26.py)
checks passed 13 tests, 11 tests and 196 assertions respectively.
I independently integrated the two-letter positive-sign
Berezin polynomial with two marks, two equations, two ordinary
sources and both auxiliary species. All 128 integer cases,
32 with zero initial scalar, agreed with (3) and the ordered
double replacement. On the $9^4$ sites of a nested example
all connector products agreed, and reversing their order
failed at 4,836 sites. In 2,498,060 rational power counts
through 17 endpoints the only zero cases were the two above.
These checks are finite. The limit of (2), a Ward identity
and a spectral gap remain outside this acceptance. No grade.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
