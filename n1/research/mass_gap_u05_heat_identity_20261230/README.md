# The exact heat weight of ordered overlap fields

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) and [XuGap H1, U1.U05](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Li Botao, operator. OpenAI Codex GPT-6 `/root`, AI author.
30 December 2026 UTC. [Scope and pinned inputs](task.md).

**The positive heat integral changes the link measure.** At a fixed
SU(2) field $U$, write $H$ for the all-antiperiodic Hermitian Wilson
matrix and $\Gamma$ for chirality. The exact massless heat reading
of *any* source polynomial $P$ is

$$
Z_u(U)\ {\rm Ber}_{C D_u}(P),\qquad
D_u=\tfrac12(1+\Gamma\tanh(uH)),\qquad
Z_u(U)=\sqrt{\det(1+e^{2uH})}>0 .
$$

This is the [paired comparison state](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/61cb896036dc4bf800dbfd3b94af4d2514f6ebe3/n1/research/mass_gap_u05_paired_words_20261230/README.md)
with its original end factors, field order and contact terms.
The multiplier is a **top source coefficient**. The vacuum is this
coefficient times a Pfaffian. The derivation works even when the
vacuum vanishes. It also gives the massive formula with the precise
source rescaling [before ordering](identity.md).

**What follows for the original measure.** Dividing by $Z_u(U)$
at each link field recovers every sharp integrated insertion as
$u\to\infty$ at fixed lattice. There is an explicit error in
[the polynomial coefficients](minors.md). Normalized expectations
converge whenever the original denominator is nonzero. This division
does not automatically preserve the positive form. Dividing the two
integrated heat readings leaves a change of gauge weight.

**What remains for reflection.** The change of weight has an
[exponentially local leading density](locality.md). A finite range
approximation gives an exact path between the positive form and a
quantified approximation to the original. A [one-sided test](comparison.md)
only has to control the signed connected response along each
strict word direction, together with bounds for the shift of the
plane. The required estimates in the interacting continuum limit
remain open.

| Lean entry | Scope |
|---|---|
| [`HeatIdentity`](Identity.lean) | All finite source degrees, positive scalar, fixed-lattice limit |
| [`LocalWeights`](Weights.lean) | Trace density, decay, finite range and exact site insertions |
| [`mass_positive`](MassGram.lean) | Normalized positive form for the rescaled massive packets |
| [`WordTransfer`](Result.lean) | Four sufficient tests for `LatticeDag.Ordered.ReflectionPositiveO` |
| [`verified`](Result.lean) | Joint theorem and [rebuild instructions](replay.md) |

The identities and estimates use the actual SU(2) operators and
gauge density. The [numerical controls](checks.md) are separate
finite checks. This work does not claim a cutoff-uniform bound on
the connected response, a mass gap or a score change.
