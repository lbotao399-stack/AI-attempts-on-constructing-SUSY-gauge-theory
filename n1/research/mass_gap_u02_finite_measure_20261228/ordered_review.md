# Review of the undivided ordered Majorana contact and Pfaffian criterion

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap, supporting evidence for Xu U1.U02.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family
internal AI reviewer, 28 December 2026 UTC. No grading or external refereeing.

**ACCEPT for the finite algebra below.** I reviewed commit
**d2954e9acecd90f81f093fc3d7df9a349cca0efb** relative to input
**bfb7a921d0057696512c8b93a2c8dcc48c003eb8**.
The eleven files in n1/research/mass_gap_u02_finite_measure_20261228
constitute Git tree **838d80805af518cad8ab8b00017ebfc9815ccbec**.

| Lean module | Git blob | Theorems |
|---|---|---:|
| SlotContraction | 2e5685c456ea175a3bd0331c4f1930fc20a02387 | 7 |
| OrderedSlots | b9e9f8642de505c36d5d5f372ad353354c2af61a | 13 |
| OccupiedProduct | be77c060faea9ecff992a07e18e25b5794d439a3 | 7 |
| PairSymmetry | bff8270fff77eb408fb791a3312b14ae31237420 | 6 |
| PairTransport | 8dea0403ae5e3ec04715cb85ecb47435f97c75d6 | 7 |
| AppendContact | f56ec4bc0ea5b674361ff7d0bddb95a66998445e | 8 |
| OrderedContact | 341cb4981c8a09b8bccbf446e3aeaaea4b5759f5 | 3 |
| RowCombination | e299f3dd7fb69338b5ac973fa10efea09b08b29e | 9 |
| TopOrientation | 153d919a06b8947e2ed1b5eb38b534391a3f999c | 7 |
| PfaffianCriterion | 62c4943d437fae0783cbc31b9159b64eba79a480 | 5 |
| PairedFrame | a833fbfbf7237a154ea4a0cad71ed6c21fa2fec4 | 5 |

**Binding.** The imports lead through ActualFiniteBerezinU01.lean
**a17ec9e665d18b5a3c4c832287f7c82338a11e85** to the literal
orderedWord and pfaffianOrdered of ActualFiniteSU2OverlapU01.lean
**9287938d111acdb9cd5f71a1e66870e27af6f243**, lines 133–174, in
n1/research/mass_gap_u01_finite_input_20261228. ActualU1FiniteInput.lean
**588c1719fb16e80b1738a4a15a249bfc2afac79e** uses these words in
one original numerator and vacuum. I compared the positive quadratic
exponent, increasing site/spin/color orientation and ordered fields
to [measure and chiral §§1–4](../overlap_adjoint_20261205/measure_and_chiral.md)
**1fd51842e3580d4434ec28a75565c891257b1d13**. This comparison uses
the local algebra shared with that earlier temporal-seam note. U01
uses four antiperiodic axes. No change of spin structure is needed
for the polynomial identities.

**Signs and degrees.** In alternate_contraction, exchanging the
replaced slot with the preimage of $b$ preserves both the updated
assignment and the original value tested by $u$. Off the fixed
locus a single transposition reverses the sign. The fixed locus
contributes $u_b$ times the original alternating sum. In a valid
degree $k+2r=N$ the occupied positions do not wrap. A pair flip
changes the sign of both the permutation and the skew entry.
Exchanging entire pairs costs two transpositions, or the identity
when their indices coincide. The $2(r+1)$ equal contributions
exactly cancel the ratio of the Taylor denominators.

Hence for $N>0$, complex skew $A$, arbitrary rows and every
$k$, the original undivided word obeys
$$
 W_A(f,u,zA)=(z\cdot u)W_A(f)-
       \sum_j(z\cdot f_j)W_A(f[j\gets u]).
$$
The pairing is bilinear. The replacement sits in the original
position, which accounts for the uniform subtraction sign.
There is no additional left-source phase. The two-row identity
agrees with the ordered contraction $-A^{-1}$ wherever invertible.
At $k=N$ the left side vanishes and top_contraction cancels the
right. Excess degree and mismatched parity vanish by the literal
word definition. This checks the boundary $k=N-1$ as well.
The physical slot count $12n^4$ is positive and even.

**Kernel and orientation.** If the word survives, its rows detect
every nonzero left null vector. This necessary condition gives
invertibility from nonzero vacuum. In the converse direction
IsUnit supplies surjectivity of row multiplication, so zero
vacuum would propagate through every even degree up to the
increasing top word, which equals one. The contacts and kernel
test use no inverse or division by vacuum. For positive even
dimension this proves equality of the two vanishing loci.
PairedFrame requires exact positive partner rows at the even
positions of the given permutation. Under that hypothesis
the ordered Pfaffian equals the permutation sign.

**Checks.** I compared all eleven source blobs and the nineteen
U01 sources with the replay copies. The author logs cover all
77 new theorems and the earlier 39 plus 188 U01 reports.
Using Lean 4.19.0 (6caaee842e94) with the cached modules I ran
a separate import check with `lean --trust=0 -j1 --stdin`.
I instantiated contact_all, pfaffian_zero_iff and paired_eval
directly against the original orderedWord and queried all 77
axiom dependencies. Only propext, Classical.choice and Quot.sound
occurred. I used the author's build for this import check.
Independently, an in-memory exterior-product check in Python
(seed 3050228, dimensions one through six) passed 873 top signs,
746 paired frames, 193 degree/contact cases, 154 annihilated
words and 15 Pfaffian vanishing comparisons.

**Limits.** This establishes generic finite facts about the actual
word definition. Applying them to the physical equation row
requires the charge factor converting $z C D$ to a row of $D$,
the specified smearing powers and skewness of the actual matrix.
The concrete charge permutation, Pfaffian reality and positivity,
nonzero integrated denominator, complete sector and flag rules
and normalized source law remain outside these eleven modules.
A null-space detection condition alone gives no general formula
for the saturated coefficients. This review grants no U02
completion, continuum result or mass-gap conclusion.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
