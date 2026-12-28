# Review of the sign and normalization of the centered pair coefficients

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap, Xu U1.U02 support.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family
internal AI reviewer, 28 December 2026 UTC. No grading or external refereeing.

**ACCEPT for the finite results below.** I reviewed the eight new
modules from **57cd53a3294688745b212e1406ceb6e16d6c6c4d** through
**2e4003aa20ebbb0c2383d95aed01824301ff18ac**. The occupied directory
changed from tree **96b29aa1487b51888442a647279bd59ac196fbea** to
**d9e641481eeb0a31290730e0c70093e1fc7053d2**.

| Lean module | Git blob | Theorems |
|---|---|---:|
| CommonSign | 1d570de2cd498fd5a3bfac14b08b4a4e8e85cc1a | 3 |
| PairAgreement | 71339369bcf1aab8096447353d9d28cc61e87d21 | 3 |
| CoordinateLine | 354e0385bbab9e9bb80e3e748386e013a8533b5d | 6 |
| PackedRows | a12b6b8701f970cbf8aa419e0631c74143c80d32 | 6 |
| PairInsertion | c03325995866475242752c0ef0ecd9a20efebdd8 | 3 |
| PackedNormalization | 3a914461a4a414e8a31f3bbd54a25062c1920b2d | 5 |
| PairedTotal | e58cbf0dfbae23f5c608e7ef9238dd8b766fe8cb | 3 |
| PositivePairs | 34ed6d81bdd63d49e0e4e56bfc3e0618d35d9671 | 5 |

**Inputs.** I checked the [U01 finite regulator](../mass_gap_u01_finite_input_20261228/)
tree **1c063f8c5f788656b0dcb5568954df15ffc997f4**,
[admitted spectral input](../mass_gap_u01_admitted_spectral_20261228/)
tree **8d6ae047d132a0004c469ac8509638cc41de5b25**,
[finite measure](../mass_gap_u02_finite_measure_20261228/)
tree **44dbe04df3f1d952d885d751f03e6791030fc4a7**, especially
ChargePairs, SitePacking, ChargeOrientation and TopOrientation,
and the [centered square](square_review.md), including the
occurrence assignments, pair rules and diagonal convolution.
I compared [Square (1)](../overlap_adjoint_20261205/overlap_division_square_dec24.md)
**d9abbdc1ba3f43b8fa719d4d302433128f12b480** to the result for
the defined centered action on U01's all-four-antiperiodic geometry.

**Common sign.** Write juxtaposition for concatenation. For a
permutation-invariant real coefficient $P$ that kills duplicated
labels, the previous square gives a nonnegative convolution for
every list, hence for every common tail $s$ by doubling its labels.
I checked the strong induction on the sum of the two prefix lengths
with the tail universally quantified.

Suppose $P(abs)P(cds)<0$ at the first failing length. Consider the
assignment with product $P(acs)P(bds)$. When $b,c$ are both empty
or $a,d$ are both empty it gives the original negative product in
one order. Otherwise $|b|+|c|$ and $|d|+|a|$ are both strictly
smaller. Using the tails $as$ and $cs$ respectively and permuting
the prefixes shows that $P(acs)$ has nonnegative product with
each original factor. Multiplying those two inequalities forces
$P(acs)=0$. Thus every reassignment gives a nonpositive term.
This argument uses lengths of occurrences and remains valid with
overlap, repetitions or an empty prefix.

Splitting the assignment sum first over the original left prefix
and then over the right includes the original negative term.
The strict inequality therefore contradicts diagonal nonnegativity.
Taking the common tail empty yields $P(A)P(B)\ge0$ for any two
lists, including when $P(\varnothing)=0$. This step alone allows
either overall sign.

**Fixing the sign.** For a unit coordinate row $e_i$ of chirality
$s_i$, $e_i C=-s_i K e_i$ with $Kf=\bar f J_{\rm spin}$.
The pair operator on bras is therefore $x(e_i C)x(e_i)$.
The twelve local slot indices in the packed permutation are

$$
 (3,0),\ (4,1),\ (5,2),\ (6,9),\ (7,10),\ (8,11).
$$

Each $(i,j)$ has $e_i C=e_j$ and $e_j C=-e_i$. On the preceding
packed blade $a$, both coordinate contractions vanish by disjoint
support. Applying the two centered actions gives the appended raw
pair minus $a$ because the second contraction is $-L(e_i)$.
Adding the omitted-pair contribution $a$ leaves exactly the raw
pair. The upper bound $2r\le12n^4$ prevents any modular wrap in
this induction. Although frameList conses the new coordinate first,
fill evaluates the shorter list first and appends the next two
raw coordinates in packed order.

There are $6n^4$ lines in this basis. The packed permutation has
sign $+1$ on even nonzero side $n$. The top word has no remaining
kernel factors. Hence the real-part sum over all paired sublists
of this basis is one for **every** configuration. This uses the
raw top coefficient directly. On $\rho_\beta(U)\ne0$ the paired
words themselves are real. Multiplying the basis sum by any
$P(B)$ and using the common sign term by term proves $P(B)\ge0$,
without a rank test or a division by the vacuum.

**Scope of square.** For fixed admitted links the theorem combines
reality, positivity for every finite list of definite-chirality
rows, this particular basis sum and the exact equality of the
squared singleton sum with the paired convolution. Every occurrence
is counted, including repeated or nonorthogonal tests. The
coefficient for the empty list is the real part of the original
vacuum Pfaffian. The basis sum is over all sublists including the
empty one. No assertion that arbitrary test families have sum one
is needed.

**Replay.** I compared all 19 U01, 96 finite-measure and 32
earlier occupied module sources with both commits before reusing
the reviewed compiled files in a fresh directory. I extracted
the eight new sources from Git. LEAN_PATH began there and
continued with the author's package build paths. Package revisions
matched manifest **992fa4b3e9e3b4ee008c8173c3991546f34f9683**,
including Mathlib **c44e0c8ee63ca166450922a373c7409c5d26b00b**.
I ran Lean 4.19.0 (6caaee842e94) serially.

~~~~sh
lean --version
for mod in CommonSign PairAgreement CoordinateLine PackedRows \
           PairInsertion PackedNormalization PairedTotal PositivePairs
do
  lean --trust=0 -j1 -o "XuGap/$mod.olean" "XuGap/$mod.lean" \
    > "log/$mod" 2>&1 || exit 1
done
~~~~

All eight compilations passed. I matched 34 distinct theorem names
to axiom reports confined to propext, Classical.choice and Quot.sound.

**Independent checks.** For all 6,561 tables with three labels and
entries in $\{-1,0,1\}$ I evaluated 177,147 diagonal convolutions.
Each of the 6,050 mixed-sign tables had a strictly negative
convolution at a minimal opposite-sign pair. Direct exterior
updates gave the packed top sign $-1$ at one site and $+1$ at
2, 16 and 256 sites. Gaussian-rational calculations on 49 eight-slot
models checked 3,136 paired values and every coordinate basis sum.
They included 263 strictly positive values with zero vacuum.
Separate numerical augmented Pfaffians on side two checked 240
paired values at flat, weakly perturbed and commuting holonomy
links, including nullity eight. The smallest real part was above
$-5\cdot10^{-18}$ and all imaginary parts below $10^{-20}$ in
absolute value.

**Limits.** This is the finite paired square for the CAR action
already defined. Comparison with an independent auxiliary-field
integral or filled-state construction requires further proofs.
There is no integrated estimate, uniform bound, continuum result
or full supplier decision here.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
