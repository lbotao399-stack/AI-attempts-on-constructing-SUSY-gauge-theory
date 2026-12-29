# Original positive sea, joint sharp errors and inner opposite lines

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) ·
[Input 1a226944](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/1a226944e8b074811350af4694e75e5d7d5790e5) ·
Task `overlap-adjoint-20261205` · Adjoint overlap D01.2 · Xu U03, U04, U07–U09.

Li Botao, operator. OpenAI Codex GPT-6 `/root`, author. 29 December 2026 UTC.

The [calculation](proof.md) uses the
[residual stage](../../mass_gap_u1_post_map140_actual_sources_20261229/XuGap/ActualU1ResidualStageDec30.lean),
[original denominator](../../mass_gap_u02_original_denominator_20261228),
[occupied spectral construction](../../mass_gap_u08_spectral_20261228) and
[positive histories](../PositiveHistory). The finite regulator and the common auxiliary draws stay fixed throughout each comparison.

| Checked endpoint in `XuGap` | Scope |
|---|---|
| [sea_stage, sea_stage_volume](SeaStage.lean) | Positive partition function bounded below by the zero reference and the exact physical equation contact. |
| [sea_diagonal](SeaDiagonal.lean) | One freely chosen positive bare mass per finite period list, with normalized control of all degrees in the stated bounded affine class. |
| [sea_physical_expansion](SeaExpansion.lean), [sea_physical_price](SeaPhysical.lean) | Ordered field expansion with one vacuum weight and a bound on the integral of the absolute difference. |
| [SeaDraw.same_kernel](SeaDraw.lean), [sea_flag_error_borel](SeaFlagBorel.lean) | Auxiliary draws preserve the previous marginal. Equality of output labels on measurable assignments suffices to measure the variation. |
| [sea_exact_moment](SeaOriginalMoment.lean), [sea_cell_limit](SeaRateLimit.lean) | The original paired insertions control rapid joint comparison in the prescribed schedule, conditional on the finite row, multiplier and two-field bounds. |
| [sea_inner_limit](SeaInnerLimit.lean) | Absolute joint value on the union of the inner opposite-line events, using deterministic row and multiplier bounds alone. |
| [sea_opposite_measured](SeaWindowPair.lean) | A one-pair bound at every nonnegative physical width, conditional on mass-linear paired insertions. |

## Replay

Use a full checkout containing the input commit. Prepare the dependencies of
[the formal project](../../mass_gap_formal_20261227) at its checked-in revisions.
From this directory run

```sh
python3 -I -B verify.py --sources-only
python3 -I -B verify.py --jobs 2
```

An equivalent prepared project can be selected with `--project`.
[verify.py](verify.py) checks the [ordered inventory](modules.json) against the
input tree and local files. It stages 298 `XuGap` donors byte for byte.
The 26 `PositiveHistory` donors use a prefix on their local imports only,
including three source files from the vanishing mass proof. The prefix prevents
collisions with local filenames. The declaration namespaces stay unchanged.

The replay starts in an empty directory with only the pinned package paths.
It compiles 324 donors and 68 new files with Lean 4.19.0,
`-j1 --trust=0 -DwarningAsError=true` per process. It verifies 1,934 donor
and 368 local reports individually, then all 2,302 again through one import
of the three endpoint modules. Only `propext`, `Classical.choice` and
`Quot.sound` are permitted. The one inherited tactic hint is removed only
after the complete diagnostic stream of its module matches its pinned hash.

## Open inputs

The original [column](../../mass_gap_d01_vanishing_sea_mass_20261229/columns.md)
and [measured-row](../../mass_gap_d01_vanishing_sea_mass_20261229/paths.md)
estimates on the generated interacting hierarchy must still supply the paired
insertion bounds. The full physical operator and contact expansion, common
limiting selection, grouped high estimates and identification of the selected
sector remain necessary. The inner-window conclusion alone permits a nonzero
grouped low limit. No score or unconditional mass-gap claim is made.
