# Review of the full finite source congruence and axial change of variables

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap, supporting evidence for Xu U1.U02.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family
internal AI reviewer, 28 December 2026 UTC. No grading or external refereeing.

**ACCEPT within the finite scope below.** I reviewed the ten new Lean
modules from **0c5029cd3daee5f12ce31e49e463646d5c89cb3a** through
**4d376b4bb03c1d84b151b77ea5da484a9278713f**. The U02 directory changed
from tree **1abe4446d6ba8e1a3de4bb001bab4d01c6e6115d** to
**8513ad7abbab2fe2dcdcb1fbb80dd8f76b057fc7**.

| Lean module | Git blob | Theorems |
|---|---|---:|
| LastRows | b03ec025b8fdf569e8bf0898282b18410ae70842 | 4 |
| PairRecurrence | 35cae1aa567e4760dd2b72333b2b1e28eec30990 | 5 |
| ChangedRows | 02ef1038cdf1f349c1abae672401487c93ead8f2 | 6 |
| WordCongruence | f8b4638b3956cbcabc33557d3b418465f9f21c1f | 3 |
| ExponentialAction | fa5d8cdbac094082ed8a72599aab5214156aefd7 | 5 |
| PhysicalCongruence | 11c068065cebfdbb68ed125c016e17823ad35561 | 6 |
| AxialSymmetry | 340818195f046005a9c1bc67df07eb48aa00e6c4 | 5 |
| AxialSource | 8ea9816fa4a650b9632569227035841593d82fca | 4 |
| AxialIntegral | 8b8213aa12bdcb47cf1ef22b8cf829e7c587f624 | 5 |
| MassBreaking | bcbad92e97d7dd38918aa2663f27c4debb92ae6f | 5 |

**Inputs.** I compared the ordered source and mass conventions in the
[U01 definitions](../mass_gap_u01_finite_input_20261228/) tree
**1c063f8c5f788656b0dcb5568954df15ffc997f4** and the
[admitted spectral input](../mass_gap_u01_admitted_spectral_20261228/)
tree **8d6ae047d132a0004c469ac8509638cc41de5b25** with the earlier
[contacts](contacts_review.md), [mode algebra](mode_review.md) and
[index and flags](index_review.md). I checked signs and ordering against
[measure §7](../overlap_adjoint_20261205/measure_and_chiral.md)
**1fd51842e3580d4434ec28a75565c891257b1d13**. The geometry here
retains U01's four antiperiodic axes.

**Congruence.** For skew $A$ on $N>0$ slots and $k$ test rows $F$,
the last two linear slots occur in the order $e_b,A_b$. The contact
summed over $b$ gives $N$ copies of $W_A(F)$ less one copy for each
substituted row by multilinearity. Hence

$$
 \sum_b W_A(F,e_b,A_b)=(N-k)W_A(F).
$$

Under a right action by $T$ the pair becomes $T_b,(AT)_b$. Expanding
the first and collecting the last gives the rows of $T^TAT$ in the
second position. Descending from the top word $\det F$, this proves

$$
 W_{T^TAT}(FT)=W_A(F)\det T.
$$

Only $N-k$ for $k<N$ is cancelled. The step at $k=N-1$ uses the zero
word above degree $N$. This covers both parities, the zero-source
Pfaffian and all overfull lists. Neither matrix needs to be invertible.
The common reindexing of physical slots preserves the determinant,
transpose and right action.

**Mass and axial signs.** With $\Gamma$ the grading, $D$ the literal
half-overlap, $H=\Gamma D$, $Q=\Gamma(1-D)$ and $C=-J\Gamma$, the
admitted inputs give $HQ+QH=0$ and $Q^T(-J)=(-J)Q$. Thus
$\Gamma D+D\Gamma=2D\Gamma D$. For real $m$ we have
$A_m=CD_m=-J(H+mQ)$ and

$$
 Q^T A_m+A_m Q=-2mJQ^2=2mC(1-D)\Gamma(1-D).
$$

This retains the order of both factors. At mass zero, intertwining
the exponential series for $R=\exp(cQ)$ gives $R^T A_0 R=A_0$
using ordinary transpose, also for complex $c$. Hermitian
diagonalization of $Q$ gives $\det R=\exp(cj)$ with
$j=\operatorname{Tr}Q=n_+-n_-$. Acting on each row by $R$ therefore
multiplies the raw word by $\exp(cj)$. The left-source factor
$(-1)^{k(k-1)/2}$ is unchanged. For $c=i\alpha$ the inverse
Berezin determinant is $\exp(-i\alpha j)$. The distinction matters
for saturated insertions on a zero-vacuum background.

**Integration.** The raw axial formula uses nonzero gauge density.
After weighting, off-collar terms vanish and the density identity
holds everywhere with a single original denominator. The phase stays
inside the Haar integral until restricting to a fixed signed index.
For rows admitting globally continuous representatives that agree
wherever the gauge density is nonzero, the exponential of the
continuous axial extension supplies
representatives for the rotated rows. This justifies integrability
and the sum over all mode counts, signed indices and finite measurable
flag patterns. The unrestricted rotated_source and sector_rotation
equalities use Lean's total integral. They provide no integrability
claim for arbitrary requests.

**Independent replay.** In a fresh directory I reused 19 U01 and 62
earlier U02 compiled modules after comparing the sources to both
commits. I extracted the ten new modules from Git and set LEAN_PATH
to this directory followed by the pinned package build paths.
I checked revisions against manifest
**992fa4b3e9e3b4ee008c8173c3991546f34f9683** including Mathlib
**c44e0c8ee63ca166450922a373c7409c5d26b00b**. With Lean 4.19.0
(6caaee842e94) I ran serially

~~~~sh
lean --version
for mod in LastRows PairRecurrence ChangedRows WordCongruence \
           ExponentialAction PhysicalCongruence AxialSymmetry \
           AxialSource AxialIntegral MassBreaking
do
  lean --trust=0 -j1 -o "XuGap/$mod.olean" "XuGap/$mod.lean" \
    > "log/$mod" 2>&1 || exit 1
done
~~~~

All ten passed. I matched all 48 theorem names to axiom reports
using only propext, Classical.choice and Quot.sound. Independent
Gaussian-integer exterior products checked 392 congruences and pair
recurrences on one through seven slots, including 208 singular
transforms. In a separate exact calculation on 14 small reflection
models I took $e^{i\alpha/5}=(3+4i)/5$. All 130 source and 56 mass
tests passed. Twenty source values distinguished the phase from
its inverse, and 30 mass tests detected moving $\Gamma$ past a
factor of $1-D$. These examples check finite algebra only.

**Limits.** The symmetry is massless. The massive result concerns
the infinitesimal breaking matrix. No four-divisibility of the index,
discrete mass protection, uniform cutoff or volume estimate, continuum
limit or U02 completion follows from this review.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
