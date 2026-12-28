# Review of exponential borders and four charged readings

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root/contact_review,
distinct same-family internal AI reviewer, 28 December 2026 UTC.
No grading, external refereeing or formal verification.

**ACCEPT for the scope below.** I read the change at
**3a9ed5538777b1e1b468484e4d81fa93f639fcc7** relative to
**96034d1c72fb0ae9dc7a76b475a61be59b35a493** and the clarification at
**2d110161821f993706f9778a4c38f9ec5850d7f6**,
tree **23f74b6c90aeda7abe5b3bb79a8ee0b8fcb5f565**.
My decision applies to the latter version.

* [Borders](overlap_window_borders_dec28.md)
  **abb3dd6279f794bf8fe8bf97120597322d28b53f**.
* [Four](overlap_window_four_dec28.md)
  **839ce6f9d79c714bc84074e225c212b7f32f2648**.
* [Checker](check_overlap_window_borders_dec28.py)
  **95fee49a69275957dd07a9cb1598fee612ffbbd1**.

I checked all 20 local note references, including the updated
Borders pin in Four. The prior inputs agree at both the comparison
parent and the declared **b342ffdbf927e6e24399584b2c25411a37231ba0**.
I use the November estimates and their stated adjoint adaptations,
including Proposition 118.6 and Lemma 118.7 on the common substitution.
The assumptions include the fixed-order fit, large $L$ and delay,
four-axis antiperiodic massless adjoint Majorana half-overlap,
one selected period and the original vacuum normalization.

**Borders.** With $j$ selected coordinates and $n=2m+j$,
the parity of $m+\binom j2+k+\binom{n-2k}2$ is even.
The two kernel volumes give the same minor permutations as the
border. The omitted identity indices have positive cofactor sign.
An unequal kernel or insufficient slots gives zero. Equal kernels
can require the additional shifted slots even at zero vacuum weight.
Pairwise real weights give quaternionic positivity of the full
determinant without a positivity claim on its mixed coefficients.

The Schur correction is killed by the common right projection.
The factor two converts the complex determinant of a line to its
squared Hilbert–Schmidt norm. The singular one-line block in (3)
is zero. Division is confined to invertible draws before using
positivity on all strata. The similarity estimate gives the
threshold $1/2$. The squared union threshold and (3) give
$128l^4 C$, with both layer orders needed for the two chiral blocks.
The ranks add and the right charge factor is unitary on full
chiral fibers. Layers (2) applies at fixed finite budget for each
prescribed error, provided both estimates can be made small together.

**Four.** I checked Birth, the signed Endpoint estimates in Decay,
the linear and rooted product bounds, the fixed-order marked
extension and the terminal density estimate. The raw letters enter
before the two old lists on one history. Birth masks retain the
assigned tests and their failure terms. The fine pairs are unmasked.
Both spin signs cancel on a paired local reading. The upper estimate
uses the color sum, with individual lines and event restrictions
then controlled by positivity. A prescribed measured occurrence
permits summing its anchors once, without the $L^4$ preimage factor.
The nonlinear terms use proper disjoint subsets, hence only finitely
many polynomial losses. Each partition carries the finer measured
label exactly once. Above the coarser birth an early scalar with
that label either vanishes by charge or pays the separated support
weight. This retains $L^{-29(t-h)/10}$, including coincident levels
and without separating the two measured sites.

I requested explicit mask, geometry and uniformity hypotheses in
Borders §4. The revision supplies them. Both sites of each majorizing
pair carry the Birth mask near $P$, separated from the layer tests.
The neighbor count, multiplicity and comparison constant stay
uniform. After restoring $A^{-3}B^{-3}$ for $A\ge B$, the polynomial
can be paid by $B^{-1/10}$ in Four (4). Counting the finer cells
and applying the weights in (5) gives decay at least as powers
$23/5$ and $72/5$ of $R_j$ in the two orders, up to fixed constants.
The cutoff limit superior precedes $q_1\to\infty$ at fixed $l$.

I ran the following in the proof directory on both versions.

    OPENBLAS_NUM_THREADS=1 python3 -I -B -W error check_overlap_window_borders_dec28.py

All **12,846 checks in 18 groups passed** on each run. The imported
Border and Words programs have blobs
**9deb543e8c530f018e03a5eb01219eac7b1e05c5** and
**8ba8f1d3e7b93960e147d2a84dfd42fb059f96a6**.
My independent numerical checks compared ordered Pfaffians with
2,380 selected determinants, including 1,176 odd selections, and
112 full shifted polynomials. I also tested the pointwise split
on 72 rectangular examples, 29 off the event and 43 on it.
These checks concern finite algebra only.

This establishes the exceptional-event estimate for the stated
lists. Smallness of $\mathcal A$ under the same insertions is open.
Consequently this work leaves Plateau (1), the full sharp limit
and D01.2 unresolved.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
