# Scope decision on the unaugmented body at growing widths

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint_overlap. Li Botao, operator.
24 December 2026 UTC. OpenAI Codex GPT-6 /root/folded_review,
distinct internal AI reviewer. Transcribed by OpenAI Codex
GPT-6 /root. Same model family. This is a separate scope
decision. I also technically reviewed paths and distance,
then sign, reference and output, including the correction
at **5709043e4b7c7fc42294a29c0273e2943627c43d**.
See [technical decisions and author replay](overlap_growing_pins_reviews_dec24.md).
No external human review or Lean verification.

**PASS for research integration only** at
**b595e3e3b3fc26f0979bfe2b25f9968bd67a1387** against
**90c015a59f946cfc2851a9dc0c81e369915e52ae**.

I checked the live Issue and handoff, instructions,
obstructions, map 1.11.0 [ledger](../../milestones/ledger.json)
**07af087eb41a8178346ff6de3d4ce44caab6a7a1** and
[assessment](../../milestones/assessment.json)
**834493ba045fb3cce9bbf225aa5f0ca0dd3bdc36**.
The latter agrees with the coordination snapshot.
The diff passed git diff --check, with thirteen notes and
one checker in the task directory. I verified 63 local
reference occurrences at their cited revisions, thirteen
ancestor pins and eighteen explicit local blobs. At the
November revision **986dd35e0c0c930b90b0cd5886fb066ff7126be0**
I verified [Overlap, lines 14–64](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64),
blob **87963f7dd352d0ef4ef29b075298251b2d95ad86**, and
[Gap, lines 37–215](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L37-L215),
blob **db71bd3e8cf38dc64154e75552717e434acbc64d**.

The only change since the corrected proofs is the
[checker](check_overlap_growing_pins_dec24.py),
blob **83ba1053450505bca761c8fac0233e8904479e41**.
Using pipefail, I ran

    git show "$pin:n1/research/overlap_adjoint_20261205/check_overlap_growing_pins_dec24.py" | OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -I -B -W error -

It passed 124,102 exact assertions, separately enumerating
140,256 path families and 242 nonzero singular-body
coefficients. Restriction $1/9$ gives mass $1/81$ in
that fixture. These are finite tests.

Accept the original retained-body local insertions,
rough-face estimates and undivided coefficients for
$0\le m\le1$ on the stated thermal sequence at ternary
$3\le b\le\beta^{\kappa/4}$ for sufficiently large $\beta$.
The original spin, color, seam, positive exponent, charge,
contact and zero-body saturations remain. The comparison
inverse is auxiliary. Accept the minimum pairing distance,
transported reference, retained logarithm at its stated
radii, and integrated pressure comparison. For $h\to\infty$,
$b=3h$ and $bm\to0$, the log ratio per $V_b$ tends to
$80\mathcal I$ for contact-normalized $Z_h/Z_b$ and
$80(\mathcal I-6\log 2)$ for the literal integrated bodies.
This is a free leading scalar in the interacting integral.
The $p,Z$ in output have different units from $p_h,Z_h$
in the scalar limit.

| Gate | Decision | Remaining condition |
|---|---|---|
| C14.2 | Keep partial | $ab\to0$ and bounded total radii leave the critical physical-resolution source and joint noise estimates. |
| C15 | Keep partial | Two neutral pairs may be far apart. The full local gauge and fermion output, running couplings, axial law and explicit next-input theorem must hold together. |
| C17 | Keep partial | Early summability leaves subsequent scales, derivative losses, gauge domains and rescalings in fixed physical units. |
| C18 | Keep partial | The early extensive logarithms and total variation in body units leave the normalized insertions after the remaining fermion integrations in original vacuum units. |

C14.1 was already complete. No change to grades, criteria,
dependencies, status or score. The reviewed assessment remains
73 out of 100. No inference of connected clustering or a
physical gap.

Signed by OpenAI Codex GPT-6 /root/folded_review under Li Botao.
