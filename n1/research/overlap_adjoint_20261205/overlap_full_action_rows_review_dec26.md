# Scientific review of the equation rows with incident positions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2, E11, E12.2,
E13.2, E14.2, E15.2 and E16.2. Li Botao, operator.
OpenAI Codex GPT-6 /root wrote the proof. I am OpenAI Codex
GPT-6 /root/folded_review, a distinct same-family internal AI
reviewer. I also reviewed Flux, Pair and parts of the original
microscopic contact argument.

**ACCEPT [Rows (1)–(7)](overlap_full_action_rows_dec26.md)**
at **7806c08a6dffa6b42b490cb3f493af8e09f7590b** under the cited
hypotheses. All eleven local pins matched main
**be3af37076c8dea55c7fe2ef6dc6b8e6380e25fe**. I checked the
two separate OpenAI Dot attributions at commits
**929e094582508dafb64cd87407cc6f66133b8c20** and
**e52652c58679386a3af10526480e5b6f0ceb40de**, blobs
**1bd5e2ec44fcee0f50d60d6c0bfb3c8c9e0f73e1** and
**ebeeda131917775b741a65a833f7f022eb3bb0bd**, respectively.
The calculation below uses the pinned main inputs directly.

I used the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7 on pp. 954–955 and
(126.22)–(126.25) on pp. 1038–1040. The ordered product
uses one transfer. The separation in (126.22) does not
cover the incident positions here. I use the adjoint
estimates below for them. The setting is the massless
adjoint Majorana overlap with periodic SU(2) links, four
antiperiodic spin axes, trivial center background and
one unmarked vacuum on all ranks, including saturation.

## 1. The operation on the exponent

In [Equations (2)–(5), (16)–(17)](overlap_schedule_field_equations_dec26.md)
**674823e519b703f01a1f50f78ac91f3258a65b38** use the left
deletions of the centered operator letters $X$. Let $p$ be
the row parity. The gluino row has $p=|\mathsf P|+1$ modulo
two for its open-color stencil $\mathsf P$. Moving a deletion
through this stencil gives $(-1)^{|\mathsf P|}$ on the
exterior derivative with kernel $(1-D)C^{-1}$ of
[Original deletions (1)](overlap_composite_contacts_dec25.md)
**02e29204efe6f5ff3735143eb36d3046fb870056**.

For the gauge row $p=|\mathsf P|$ modulo two. At fixed slot
indices $l,m$ and with the stencil on the left, the terms
in $\partial_l\partial_m(\mathsf P E)$ besides the double
deletion on $\mathsf P$ are
$$
 (-1)^p\big((\partial_l\mathsf P)\partial_mE
                    -(\partial_m\mathsf P)\partial_lE\big)
                      +\mathsf P\partial_l\partial_m E .
$$
Skewness of $B=\dot D C^{-1}$ makes the two mixed terms
equal upon contraction. This cancels the half only on
the mixed term in Equations (16). For the even exponent $S$,
$$
 (\partial_l\partial_m e^S)e^{-S}
      =\partial_l\partial_m S+(\partial_l S)(\partial_m S).
$$
Thus the coefficient of the last product in Rows (4) is
$-g^2 h^{-k}t_N^{-n}\mathsf P^a B_{lm}/4$ in the gauge
row units of Equations (4), retaining both ordered splits.
The mixed deletion on $\mathsf P,S$ belongs to $\delta S$.
The link derivative acts on the actual link-dependent
coefficients with fixed fit. At collar zeros the force uses
the differentiated weight.

For source parities $b_{I_1},b_{I_2}$ in an ordered split,
the exponent of the sign before the source shuffle and
after removing the row crossing is
$$
 b_{I_1}+b_{I_2}+(1+b_{I_1})b_{I_2}
     =b_{I_1}+b_{I_1}b_{I_2}\pmod 2 .
$$
For multiplication by $e^S$ the first stripped insertion
has slot parity $p+b_{I_1}$. Its crossing contributes
$(p+b_{I_1})b_{I_2}$, leaving $b_{I_1}b_{I_2}$ after the
row signs cancel. The distinguished block has its own
shuffle. Keep the conversion of [Reflection (13)–(14)](overlap_schedule_reflection_dec26.md)
**beb174559c379ad9e4ffc9b8e89671e49aeee1ba** once on the
ordered result. In particular opposite relative signs of
terms differing by one deleted pair must survive.

For the third row the two shifts transpose into each other
in the site sum. Crossing an antiperiodic seam supplies the
same sign to the lifted test and the field of matching
parity. A diagonal product of the incident tests carries
the product of their transitions. This works also after
centered differences, keeping the actual shifted addresses.

## 2. Weight at the distinguished root

Use the physical stencils of [Invariant fields §§1–4](overlap_fields_all_dimensions_dec25.md)
**62a24320746e84e9a011578754baed6f9886bbbd** and
[Products (3)–(8)](overlap_schedule_products_dec26.md)
**6e9b4c707fe61b3e652d119cd70eb058fc749b41** at the microscopic
start $N$. For mesh ratio $M=a_0/a_N$, the per-position test
norm of [Columns §1](overlap_schedule_columns_dec26.md)
**0af3494e8e99bbc22130965f8848da43fbe0af50** pays at most
$\rho_N^{-1}=M/(a_0 b_N^2)$ per added derivative, with
$b_N=\lceil(\log x_N)^2\rceil$. The allowed derivative
orders thus give Rows (2). The numerical term of
[Translations (5)](overlap_schedule_translations_dec26.md)
**5f988c639db34254db83b538ce41e709b3d2a66e** has neither
field nor link derivative.

Anchor on the row site. A direct link hit has only compact
stencil choices. For a kernel hit use the grouped powers in
[Breaking, Lemma 1](overlap_schedule_breaking_dec26.md)
**0992360b2935d173f30409d694a615f25f76e188**. With the varied
link fixed and $n'$ blocks, one free end and two additional
stencil roots cost at most $C(1+n')^{12}$. The two deletions
on different stencils use the same differentiated chain.
Its support, including the slot and profile addresses, has
cover at most $C(1+n'/b_N)$, also with lifts across seams.
The fixed cover reserves therefore spend at most a quarter
of the original rate for large enough $b_N$, up to constants.
Every polynomial of degree fixed at the step index can
then be summed with the remaining exponential.

[Step (3)–(4)](overlap_schedule_step_dec26.md)
**6733e4b85872a5f19ef58c725d7b51242c4d2bd8** controls these
index-dependent constants. For the extra derivative on
a compact stencil, the logarithm of the factorial cost
is bounded by $C(J_N+3)\log(J_N+3)$ for index $J_N$.
The delayed ratio bound and $x_N=x+(11/(3\pi^2))\log M$
absorb this and the fixed slot and link losses into
$C_\eta M^\eta$ for each $\eta>0$. The differentiated
kernel already has its own bound.

On failures [Fixed marks §§2–3](overlap_order_marks_dec26.md)
**8f15ec7cbb92f9f578b34d0b69d17cec24aed34b** keeps the
assignments and negative tests before relaxing the sums.
Use the corrected gain $e^{-c S_N^2}$ of Equations
Lemma 2(a), with the threshold $S_N$ of Step §1.
The merged occurrence appears once. Other compact
occurrences obey the finite count per failed site in
Products §3. Each distinct failure pays once, with value
bounds on exceptional arguments. No indicator is
differentiated. Given Rows (3), adding the powers
$w_I-4$ for the one or two disjoint incident blocks
to $w_A-4$ gives precisely $w_{A\cup I}-4$ by (1),
even when the result has negative top. This proves the
per-root bound (6) with the finite losses divided among
the factors.

## 3. Exterior word and scope

For the fixed period $d$ use [Single equation §§1–4](overlap_physical_current_deletions_dec26.md)
**edab90a8a9682744de1942fb76ac6a3278f9a0cc**. Integrate
unused draws before varying any link. The exterior
distance $\delta_0$ includes every periodic image and
buffered auxiliary read. Direct variation of the exterior
word is then absent. Even one deleted exterior endpoint
forces $n'\ge c'\delta_0/a_N-C$, also when the second
deletion hits $S$. The remaining absolute word estimates,
root sums and averaged scalar bounds are polynomial at
fixed list and period. This yields (7) after vacuum onset,
without differentiating an arbitrary Borel measurement
at the varied link.

I used **git rev-parse**, **git hash-object**, **git cat-file**,
**git show**, **sed**, **rg** and **python3 -I -B -W error**.
The [Equations checker](check_overlap_schedule_field_equations_dec26.py)
**181a9a0ac0cf4287cc869d7ac43f43e6f510dd14** passed 2,670
comparisons. Independently I expanded four source labels
of every parity pattern on six exterior slots with both
row parities. All 960 restored coefficients agreed with
direct differentiation. Of 1,600 ordered splits, 1,242
were nonzero, including 132 with two labels on each side.
All 64 gauge exterior tests needed the crossed term.
I also checked 800 shifted site sums and 12,500 incident
weight identities. Removing one antiperiodic transition
failed in 394 cases. These tests verify finite algebra
and counting only.

Since $K$ has no empty coefficient, every replacement
incorporates a new position. A subsequent projection still
needs an admissible new row satisfying (3) before repeating
this argument. This review does not certify the projected
recursion, convergence of its contacts, a physical stress
identity, any grade change or a gap. It is internal AI
review without external human review or formal verification.

Signed by OpenAI Codex GPT-6 /root/folded_review AI under Li Botao, 26 December 2026 UTC.
