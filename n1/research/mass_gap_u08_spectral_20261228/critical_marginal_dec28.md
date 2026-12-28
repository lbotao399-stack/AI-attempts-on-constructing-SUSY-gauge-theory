# Joint marginal laws with the original fine contact restored

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. XuGap U1.U08, U1.U09 and adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **0e9f38562594c3a9f8cc610157f296efaf240a95**.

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

* [Compression §1](critical_compression_dec28.md)
  **6edc10382176e85ec733d771383ed4fd739c6afe**.
* [Defect §1](critical_defect_dec28.md)
  **2f4ac0f231810610220c408b37a45c2804b0dd13**.
* [Signed (1)–(7)](critical_signed_dec28.md)
  **7336348d8b9a35695529a643f3b3550a970b9b70**.
* [Double (1)–(5)](critical_double_dec28.md)
  **9f69f076eff767997116b8c7486899def28d1e33**.
* [Selection §3](critical_selection_dec28.md)
  **3946f1217d03a0267eff39ea9decce8ec69d3b7a**.
* [Choice §§1–4](../mass_gap_d01_original_critical_log_source_and_borel_20261229/D01-common-original-bare-trajectory-all-Holder-height-diagonal-dec28.md)
  **dabe7e1ee8fe6b747bb9f8aa7e4e69a5977d0a20**.
* [Common (1)–(3)](../overlap_adjoint_20261205/overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Diagonal §§2–3](../overlap_adjoint_20261205/overlap_window_diagonal_dec28.md)
  **d8adad42298f4da48c52a905b464f65924775871**.
* [Edges (1), (4)](../overlap_adjoint_20261205/overlap_window_edges_dec28.md)
  **075f21161c9518960b90aede9aac5b3ad52c527c**.
* [Contacts (1)](../overlap_adjoint_20261205/overlap_joint_schedule_contacts_dec26.md)
  **24bc7c181e95df09246f538a18e4f703027665f6**.
* [Words (2)–(3)](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Corrected annihilation convention](../overlap_adjoint_20261205/overlap_occupied_words_erratum_dec28.md)
  **53e2e6e1f8998d8885494506148a3c045ac32ca4**.

## 1. The two marginal laws

On the plateau and original history of Defect §1 take an ordered
word in retained $B$ rows, allowing the bounded pullbacks of
Signed §1. Hold its degree fixed, with no upper bound common to
all families required. Mark either **one named position**, or
**two named positions of the same chirality**. Project just these
positions on $E_c$ or $E_c,E_d$. Every other position stays uncut.
Denote the resulting original coefficient by $Y_{\mathbf c}$,
using either the centered convention, the bare source, or its
field-order phase. Put $h=\max\mathbf c$ and $v(h)=\min(1,h/a)$.

On one strengthened selection as below,
$$
       \left[\sum_{\mathbf c} v(h)^\alpha |Y_{\mathbf c}|\right]
                      \longrightarrow 0\qquad(\alpha>0).           \tag{1}
$$
The sum is over all assignments to the named positions, **including**
zeros, equal heights, and their intersections with arbitrary rank
and gauge restrictions. The weight in (1) is zero at the all-zero
tuple. There is no claim that the coefficient there is zero.

For centered readings with two positions, Double (4)–(5) apply
directly after evaluating the other output rows on the ket,
inserting the sign returning the marked positions to their
original order. Their output coefficient norms are bounded.
For one position, Signed (5), (7) with $b=a$ give the two bounds
$C x^{\eta/2}$ and $C x^{-1+\eta}$ at weights one and $v$.
Hölder gives the bound $C x^{-\alpha+(1+\alpha)\eta/2}$ for
$0<\alpha\le1$. In this one-position conclusion a row may have
both chiralities by splitting them. The other retained positions
may always be split. A single elementary measured ordinary
microscopic row in the marked position has a rapid absolute
unweighted estimate by Signed (4), with only $B$ rows beside it.
This last statement is about its microscopic part alone.

## 2. Restoring the contacts

For these retained rows the exact bare source equals the centered
one multiplied in the exterior algebra by the fine contact
exponential of Contacts (1). Expand into partial matchings with
the prescribed permutation signs. A nonempty matching has at
least one factor of the form $G_c$ of Compression §1 or its sum
over $c$. If both endpoints are projected, the heights must agree,
by $E_c^T C=C E_c$. If one is projected it specifies the height,
and if neither is projected take the entire contact. In all cases
the sum of absolute values over incident assignments costs at
most the product of row norms by orthogonal Cauchy, hence
$qP_N$ per contact pointwise. Include $G_0$.

The remaining centered list has zero, one or two marked positions.
Its unweighted sum of absolute values has polynomial integral by
Signed (2), (5) and Double (4). Each marked position was used
exactly once, so summing absolute values for a matching counts
no additional free height in its complement. Thus all nonempty
matchings together have rapid integral in **unweighted** variation.
The same argument handles the one microscopic elementary position
with its stated norm and the single-row conclusion of Signed (4).
The overall factor $\mathrm i^{\deg}$ converting the source to
the physical field on an ordered list does not affect the bounds.
The kernel term is never changed by a spectral inverse. This
calculation concerns the ordinary contact of the indicated
microscopic slots. Independent births, equation subtractions and
local matching factors in a more general physical insertion
require their full original expansion.

## 3. Selection and interpretation

Use the same procedure as Selection §3, enlarging the finite
unit classes of Diagonal §§2–3 before any candidate is chosen.
On each plateau include the finite named positions, physical
periods past onset, ranks, degrees and bounded retained coefficient
costs through the current index, and the pullbacks at each
eligible fixed reference. For the two-position estimates first
fix a polynomial dominating all the unweighted costs on these
classes. Take $\alpha=1/J$ and $L$ as in Double §3, increasing
$L$ to cover that polynomial. The exponents in Double (5)
and §1 here are negative. All added contacts are rapid.
Require the resulting bounds, including fixed evaluation costs,
to be at most $1/J$ before proceeding to the next plateau.
These are finite lower requirements on the candidate, compatible
with Choice and Common. Incorporate them also at the delayed
reference choice of Diagonal §3. For fixed $\alpha>0$, eventually
$\alpha\ge1/J$ and the weight is no larger. This proves (1).

For any joint test satisfying
$|\phi(\mathbf c/a)-\phi(0)|\le H v(h)^\alpha$ the difference
between its reading and $\phi(0)$ times the uncut reading therefore
vanishes in absolute integral, with arbitrary bounded history
multipliers. Indeed summing the projected readings restores the
uncut reading by multilinearity. The tests need only be measurable
with this bound at the origin. The resulting physical reading
can still be nonzero. This is a joint marginal, with all assignments
of the **other** slots added before taking absolute values.
It does not assert bounded total variation for arbitrarily many
independently projected slots or for a pair of opposite chiralities
in a longer word. There is no period-uniform estimate or assertion
of a rescaled spectral limit at $c/q$.

For example choose two actual plus-chiral retained positions in
a longer ordinary product and take the indicator that their
maximum singular value exceeds any fixed positive multiple of $a$.
It satisfies the hypothesis and its absolute variation vanishes.
The same holds for a bounded test of their height ratio multiplied
by $\min(1,(\max(c,d)/a)^\alpha)$, even if the ratio test is
discontinuous. At the common zero set define this product to be
zero. Neither example treats discontinuous tests on the two
unweighted ultrasoft heights at once.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
