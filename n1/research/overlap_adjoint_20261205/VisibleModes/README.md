# Which fine directions does the detecting source see?

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · Task `overlap-adjoint-20261205` · Adjoint overlap D01.2 · Xu U07–U09.
Li Botao, operator. OpenAI Codex GPT-6 `/root`, author. 29 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c9b41ba2ac9a16b97d8711921e12447e6b2fc44d) ·
[Integration base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6945166f642ef439171d2c20eddce9d5cd70ff3b).

The [proof](proof.md) extends [Claude Opus 5.6's fixed-height argument](../../mass_gap_u1_u07_fixed_height_20261229/README.md).
For a low reading of a word with $n$ slots, the detecting list $X$ sees
at least $n-\operatorname{rank}B$ independent directions missed by an observer $B$.
One and the same list works for every observer selected afterwards.
The [three placements](placements.md) remove the need to assume that the scalar
subtraction at each retained location vanishes. Only the original positive
Majorana probability is used. A bare rank event transfers to auxiliary draws
carrying no copy of the test.

| Lean entry point in `XuGap` | Checked conclusion |
|---|---|
| [VisibleRead](VisibleRead.lean), [VisibleBlade](VisibleBlade.lean), [VisibleWitness](VisibleWitness.lean) | Ordered, tilted reading, source image dimension, strict kinetic inequality and common missed direction |
| [VisibleEvent](VisibleEvent.lean), [VisiblePlateau](VisiblePlateau.lean) | Absolute source weight, signed probability test and fixed-plateau rates |
| [VisibleCancel](VisibleCancel.lean), [VisibleSubtract](VisibleSubtract.lean), [VisibleSignal](VisibleSignal.lean) | Cancellation for each numerical singleton, entrywise margin and extraction of a homogeneous list combination |
| [VisibleGauge](VisibleGauge.lean), [VisibleTransfer](VisibleTransfer.lean) | Measurable bare rank event, moving selection and divergence of positive inverse determinant moments |

The independent [regular band argument](../ObserverRank/README.md) proves a stronger
vacuum probability conclusion under its own two- and four-slot estimates. Its probability
tends to one in a two-sided band. The proof here uses neither concentration nor a
lower edge. It identifies what the detecting list sees on its own hit event.
The [moving halo candidate](../../mass_gap_u07_uniform_actual_halo_criterion_candidate_20261230/README.md)
uses growing rank. The fixed-rank obstruction does not apply to that observer.
These are Euclidean estimates. No grade or physical energy-gap conclusion follows.

## Replay

In a full checkout containing the input Git objects, prepare the pinned dependencies of
[the XuGap project](../../mass_gap_formal_20261227), then run here

```sh
python3 -I -B verify.py --sources-only
python3 -I -B verify.py --jobs 2
```

Use `--project` to choose a prepared copy. The [driver](verify.py) checks the input
[ResidualLaw](../ResidualLaw/README.md) drivers and donor files, the [inventory](modules.json),
all 33 new sources, imports and declaration lists. Lean 4.19.0 runs with
`-j1 --trust=0 -DwarningAsError=true` per process in an empty research directory.
The 392 donor modules and 33 new modules have 2,302 and 136 reports respectively.
The joint import requests all 2,438 reports again. The only permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`.
The bound on the physical placement matrix, the original high-line estimate and
the common limiting onsets remain analytic inputs to the Lean application.
