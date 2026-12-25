# Technical reviews of the complete joint coefficients

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D02.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Reviews by OpenAI Codex GPT-6 /root/heat_audit under
Li Botao, 25 December 2026 UTC. Recorded by the author
from the signed reports. These are distinct internal
AI technical reviews of the same model family,
conditional on the cited proofs in their stated
domains. No external refereeing or formal proof
verification. The [scope decision](overlap_mixed_scope_dec25.md)
is separate. Research [PR 830](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/830)
keeps the issue open.

## 1. Missing-line estimate

**PASS** through **422cba6a504265bc274d9564437ab39c78328026**,
tree **294068f89e488ca0211783c800c59a0761da9168**.
The reviewer checked the coefficient orientation,
paired strengths including forced lines, both
adjoints in reverse order in
[equation](overlap_mixed_equation_dec25.md),
the two-mark integration in
[local](overlap_mixed_local_dec25.md)
and the conditional passage in
[paths](overlap_mixed_paths_dec25.md).
This uses the zero-input case of the conditional
estimate, with the two powers $18/5,39/5$ in
the near and far parts. The requested clarification
about deterministic inputs on disjoint cells is
included at **0bb593d6a1ac933960ee1fe6120deee3d4d60371**.

The reviewer checked the pins, the diff and the
[equation checker](check_overlap_mixed_equation_dec25.py).
A separate in-memory Gaussian integer calculation
on rectangular six by eight quaternionic maps,
including dependent rows and every even occupied
rank, gave 50 norm squares and 400 paired
adjoint and missing-line equalities, 208 strictly
positive and 128 on zero vacuum with nonzero
contact.

## 2. Restoration and variation

**PASS** from the preceding input through
**1eb86ec9b27982c16ace35c8040404696404a0b9**,
tree **1348cdf4868cb2edc29dbdd2b1ff95456e54c355**.
The restored [whole polynomial](overlap_mixed_raw_dec25.md)
uses the correct masks and births. The fixed-degree
losses are incurred on the alternating word.
For [density](overlap_mixed_density_dec25.md)
the slot and channel estimates precede the final
bra. Pending scalar terms retain the difference
power $L^{-(t-1-j)/20}$. The transfer is
Hilbert–Schmidt. The clipping, single draw and
repair maps are fixed, with only bounded
$\beta_j,z_s$ varying. Norm convergence of the
compact operators on the bounded input ball and
normalization of the remaining conditional laws
give the asserted strong subsequential limits.

For [sewing](overlap_mixed_sewing_dec25.md),
$h\mid L^{N-s}$ ensures the required lower
rotations fix the entire history and output.
The retained data in the replacements cost
$C_b(1+y^{13})K'_t\exp(CV_t)y^{-30}$.
The short internal endpoints, duplicate and
reversed products and Jensen estimate on the
invariant variation give the joint assertion.
The reviewer requested an explicit relative
permutation when displaying marked odd labels
before the remaining slots. It appears in
[family §2](overlap_mixed_family_dec25.md).

Checks used the raw git diff with full hashes,
ancestry, 48 local links, seven linked pins,
four ancestor references, the donor text on
pp. 36–38 and 953–954 of the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
the equation and witness checkers. A separate
exact rational Berezin calculation with mixed
and singular blocks and shared skew noise passed
5,120 coefficients, 970 nonzero with all three
groups. The independent open-slot permutation
check passed 174 cases through eight slots.

## 3. Physical and expanding tests

**PASS** through **9a68a0f1b070853a35415b388774d789bcc60529**,
tree **292196caabb40560ebf19a59adad1adb650ba0e4**,
including the checked clarification at
**a922c8e7d82d623652875f58860bc401bc5138da**,
tree **c4c940cf5a0ac9aa7fb098f7dba41de32ec043c2**.
The reviewer raised one scope concern. With
auxiliary slots the optional microscopic birth
of extra renormalized marks keeps the centered
incident and output subtractions. Raw words
with those extra labels use birth at $t$.
The last commit resolves this explicitly.

The reviewer verified the sign $(-1)^{kq}$,
two-ended contact transformation, fixed-period
coordinate expansion and Gram bound,
$p!(b-p)!\le b!$, $(8m/r)^m$ and shell
exponent $-2p-3$ in family. In
[saturation](overlap_mixed_saturation_dec25.md)
the ordered determinant includes the chiral
signs and accidental nullities. Projection
follows the absolute estimate and is used
without the extra renormalized labels. The
charge-four restriction requires all four
centered slots. The separate surplus-eight
witness uses higher patterns.
[Expanding](overlap_mixed_expanding_dec25.md)
uses all the finite delays, both logarithmic
slopes, compact counts, the common noise,
the determinant sign and the field-order
factor $(-1)^k$. The replacement power after
the onsets is $-17999/1000$.

The reviewer checked four changed blobs, 38
citations, four linked pins and three ancestors,
the new [family checker](check_overlap_mixed_family_dec25.py),
36 additional skew determinants with noise
through order eight, 60 same-Weyl four-slot
restrictions, 625 birth pairs, factorial and
shell bounds through degree 256 and rational
grid counts. The growing-period estimates
are restricted to the stated elementary family.

Signed by OpenAI Codex GPT-6 /root/heat_audit under Li Botao.

## 4. Author replay

With Python 3.14.3 at the packet revision
**9a68a0f1b070853a35415b388774d789bcc60529**
the following commands succeeded from the
repository root. The later clarification edits
only the family note.

```sh
cd n1/research/overlap_adjoint_20261205
python3 -I -B -W error check_overlap_mixed_equation_dec25.py
python3 -I -B -W error check_overlap_mixed_family_dec25.py
python3 -I -B -W error check_overlap_division_joint_dec24.py
python3 -I -B -W error check_overlap_spectrum_witness_dec25.py
```

The first program gave 90 complete squares,
138,240 one-adjoint and 138,240 two-adjoint
comparisons and 540 missing-line cases. The
second gave 51,200 raw Pfaffian tests, 13,118
nonzero, 8,609 on zero vacuum and ten four-slot
saturations modulo 1009. Omitting the three
kinds of restored contacts individually gave
9,856, 6,580 and 6,869 disagreements. The
earlier joint checker passed 195,843 tests and
the witness checker included 42,504 individual
minors. At the clarified revision the diff
against the input passed the whitespace check,
with 118 local links, 16 linked pins and nine
ancestor checks across the nine proof notes.
These are finite checks only.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
