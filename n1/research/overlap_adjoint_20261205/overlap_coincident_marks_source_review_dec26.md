# Scientific review of the two microscopic marks at positive degree

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2 with E07.2 and E12.2
inputs. Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/heat_audit, a distinct same-family internal
AI reviewer. I also reviewed Squares, Paths, Graph and Exchange.

**ACCEPT [Source §§1–4](overlap_coincident_marks_source_dec26.md)**
at blob **4a7b02bd999b354ad9bae84ba4b2abece8858b4b** under its
stated hypotheses. All fifteen inputs match
**2a273ed6162628762b687354a76527d910362045**. Thirteen are unchanged
from **3cd1e70857059c08f0d5b1acd38c6cfa0446986a**. The other two are
[Variation (1)–(6)](overlap_coincident_marks_variation_dec26.md)
**160edd862a88a456cf51389ea0c8aa5386b84e91** and
[Squares (1)–(10)](overlap_coincident_marks_squares_dec26.md)
**31f226116b807d4c9c47e16294f860d50a0b0911**.
The [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**, supplies the occupied
ordering of §116.5 and the shared substitutions of Proposition 118.6
and Lemma 118.7. I checked the following uses on the adjoint trajectory.

## 1. Fine contact and signed sums

Write $\theta$ for the marked rows and $r$ for the ordinary fine
argument in [Block (2)](overlap_microscopic_marks_block_dec26.md)
**c59bd402aae03b0d063e9504350be1bb5e587fdd**. With the noise removed,
the exponent of the contact factor is
$$
 \tfrac12(\theta+r)^TC^{-1}(\theta+r)
     -\tfrac12\theta^TC^{-1}\theta
   =\tfrac12r^TC^{-1}r+\theta^TC^{-1}r .
$$
The subtraction on the left is at fixed links. It includes the
positive clover correction in field order. The starting bilinear
uses its own two ordered slots in the same equality. For each
choice of these two slots or the two currents, let $L_i$ be the
coefficient of $\tau_i$ in the mixed form. Write $\Phi_I$ for the
coefficient on the ordered sublist $I$ of the centered polynomial
at $\theta+r$, with the tags on the left. Before multiplying by
the ordinary half-form exponential the pair coefficient is
$$
 \Phi_{12}-L_1\Phi_2+L_2\Phi_1-L_1L_2\Phi_\varnothing .
$$
The scalar contributes only without a mixed incidence. Hence the
no-incidence sum retains the entire prescribed vector of Variation
(2), with extra centered coordinates. Charge two excludes the
scalar and the neutral bilinear for like chiralities. A mixed term
fixes the current site, leaving at most one summed singleton for
[Paired (1)](overlap_microscopic_marks_paired_dec26.md)
**ab01574607e252b655977924dda45d43c00c6ace**.
Two hits on the starting bilinear require equal sites and pay its
weight only once. The ordinary pair has coefficient
$b^4b^{-5}C^{-1}=b^{-1}C^{-1}$ within one cell and vanishes between
cells. This uses the same orthogonal transport on the two legs.
All calculations hold also with zero scalar coefficient of $\Phi$.

## 2. Separation and powers

For [Growing groups (1)–(6)](overlap_joint_schedule_passage_dec26.md)
**38643b7d3b4d7afff33f193983795526fad3569c** the added hit at
$H=\lceil y^4\rceil$ has exponent
$$
 2+\theta-4\lambda=-7+2\cdot10^{-9}.
$$
The derivative tail exponent remains at most
$-cy^4+C(1+y^2)\log(2+y^2+y)$, whereas the event cost is below
$y^3$ and the derivative cost is $O(y^2\log y)$ in the exponent.
For [Passage §§2–4](overlap_microscopic_marks_passage_dec26.md)
**a77fcfe5a7fd0940fa4e20453389234f87b0aa31** the segment count
$b'$ and the reserve count $8R$ are $O_P(y)$. With the spacings
$d_L$ and segment size $M$ there,
$$
 (1+b'+8R)H+b'd_LM=O_P(y^5),\qquad
 y^5/\lceil y^6\rceil\longrightarrow 0 .
$$
Fixed windows and the original coordinates can therefore be
excluded before the reserve and Fourier estimates. The bound
is on the common measured image after forgetting each choice
of complementary bonds.

For $m$ remaining paths, let $n$ be the number deleted by
[Paths §2](overlap_microscopic_marks_paths_dec26.md)
**81a2c532adc7f1fc7f9876c390b4c3911c732cd9**.
With cycle lengths $l$, the power before the variation loss is
$$
 \frac{k-m}{2}+\frac{3n}{2}
   +\sum_{\substack{l\\\mathrm{cycles}}}
       \left(\frac{5l}{2}-4\right)
  =\frac{k}{2}+n+
     \sum_{\substack{l\\\mathrm{cycles}}}2(l-2).
$$
A single unused stretch has zero first adjoint Haar moment.
If $m=0$ the marked coefficient is already the bounded signed
reading of Graph. Only a two-cycle without mixed incidence can
cost the full power one in Variation at $k=2$. On different
cells the endpoint count loses one dimension at a boundary,
giving $5-3-1=1$ before arbitrarily small losses. The lifted
arrows use nonwrapping paths. The measured vertex count includes
both periodic representatives at a seam, so no extra incidence
arises there.

## 3. Projection in one cell

The recursively lifted path to an intermediate vertex retains
all completed coarser runs. Its incomplete digit and all finer
nonzero digits lie on the current axis, tracing exactly the
prefix. Hence two paths share precisely their initial segment,
also when one ends at the split. For close endpoints within the
discarded neighborhood of the measured walks the power is
$5-1-1=3$. Else a tail of length at least $D_*$ yields a
single-use stretch. With two shorter tails the common prefix
has a final stretch of length $D_*$ disjoint from both tails
and from the measured walks. For its common random adjoint
matrix $R$ including any fixed earlier prefix, the entrywise
Haar average is
$$
 \int (R Q_{v,z})_{i_0 i}(R Q_{v,z'})_{j_0 j}\,dU
    =\frac{\delta_{i_0 j_0}}{3}(Q_{v,z}^{T}Q_{v,z'})_{ij}.
$$
The slots are in source order, and exchanging the ordered sites
transposes the color matrix and negates the two-slot coefficient.
This yields the alternating spin measure with the divisor three
and no further divisor. The direct count in (4) gives $5-4-1=0$
before losses.

After the color sum the two legs transported to $v$ contract
to a singlet. Their extra window has radius at most $2D_*$
which fits inside the original exclusions of
[Graph §3](overlap_microscopic_marks_graph_dec26.md)
**634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
The expansion is used separately on each stretch, with the full
sums restored before endpoint rotations. This gives one common
$W_*H_{\rm Haar}$ including reversed and repeated products.
There is no independence assumption about the auxiliary history.

I used **git hash-object**, **git rev-parse**, **sed**, **rg**
and **python3 -I -B -W error**. The
[joint](check_overlap_joint_schedule_dec26.py) and
[microscopic](check_overlap_microscopic_marks_dec26.py)
suites passed 13 and 11 tests. The
[occupied](check_overlap_occupied_words_dec24.py) suite passed
70,784 checks modulo 1009. My separate exact exterior test passed
544 words including 476 with zero initial vacuum and 80 with
identical current rows. Omitting the mixed contacts changed 438
current and 478 bilinear readings. Two axis orders on two width-nine
cells gave 446,148 vertex-prefix and 78,732 path-pair checks including
27,967 repeated pairs and 17,844 meeting the upper seam face.
The 24 orientation-preserving signed permutation matrices reproduced
the first and second moments and the spin exchange sign in 300
integer examples. These finite checks test the identities only.

Acceptance is for the fixed period, level and width, with the
empty auxiliary fermion output and no equation slots. The remaining
estimate needed for decay at degree two is control of (4) beyond
$C_\epsilon a^{-\epsilon}$ for opposite chiralities. This review
makes no grade or spectral claim.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
