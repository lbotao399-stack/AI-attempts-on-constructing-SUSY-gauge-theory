# Sharp overlap comparisons with paired cells and local energy

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2, XuGap U08–U09.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/05db131ed28ed136e584dfea0909fba9e9954572).

**Result.** At any fixed displayed degree one trapped
quaternion line in each of many distinct small cells
is compatible with unweighted variation **inside**
the sharp low window. Several lines per cell are also
allowed by a cumulative energy test. Neither conclusion
uses a rank bound or a minimum gap between positive
heights. These are conditional comparison theorems.
The energy-tilted site estimate and its position sums
use the original regulator estimates without a
spectral hypothesis.

The first missing estimate is control of the rest
of the actual weighted histories. It includes
intermediate scales and possible additional local
directions involving the error row. We do not
resolve the unrestricted test in
[the D01.2 decision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1571#issuecomment-8182905846),
claim the unconditional Xu gap, or request a grade
change. All claims use the original source and
schedule hypotheses listed in the proofs.

## Reading order

| Result | Key step |
|---|---|
| [Setting (1)–(4)](setting.md) | The true low spaces of both signs, kernel included, and the extra column of the uncut discrepancy |
| [Packets (3)](packets.md) | A fully visited spin pair occupies a single degree-two label in the square |
| [Recovery (1)](recovery.md) | Use a common offset and control the ordered loss by the second quaternion eigenvalue |
| [Extension (1)](extension.md) | The old-ball constraint is common to all boxes. A second trim handles a different matching box on each input |
| [Transfer (4)](transfer.md) | Recover projected moments and arbitrary height variation of whole words with one mark, including its high partner |
| [Variants (1)](variants.md) | One window suffices. An alternative test uses the exterior norm off one line per ball |
| [Tilt (1)](tilt.md) | Keep mass separations in the fixed-site estimate even when neutral face labels are arbitrarily close |
| [Collision (1)](collision.md) | The true strong action pays for every short mutual pair, including partial diagonals and the optional uncut error |
| [Several (1)–(6)](several.md) | Use cumulative lower energy sets to build a nested local frame. On the highest energy event there is no geometric test |
| [Examples](examples.md) | Strict distinctions, counterexamples and an optional microscopic energy input |

The additional lower bounds on the ratio and delay
for Tilt and its applications are taken at fixed
plateau order before the common onsets. All variations
of the physical comparison use the actual $c/a$
unit, the cutoff first, and the original delayed
physical rows. The centered estimates apply before
the gauge integration. They permit different sharp
partitions on different arguments. The physical
contact expansion is in Transfer §4.

## Provenance and checks

Use [the pinned file list](sources.txt) at the
input above. In addition to those inputs,
[Regions §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/64110ee22339ae444bc34b7de48da78f66128b60/n1/research/mass_gap_d01_localized_overlap_energy_20261229/regions.md)
introduced the simultaneous neutral face marking.
The proof in Tilt spells out the construction and
uses a different fixed-site induction. Examples §3
cites a separate energy estimate at that same
revision only for its conditional application.
The research directory is
`n1/research/mass_gap_d01_paired_cell_sampling_20261229`. The
discussion entry records the proof commit.
The check driver adapts [the earlier stage](../mass_gap_d01_rank_free_projected_moments_20261229/verify.py).

From this directory with the pinned XuGap toolchain
and the imported Mathlib targets built, the commands
used are

```sh
python3 -I -B -W error verify.py --sources-only
python3 -I -B -W error verify.py --finite-only --numerical
python3 -I -B -W error verify.py --lean-only
```

[verify.py](verify.py) without options runs the exact
tests and the Lean stage. Only the optional numerical
test uses NumPy. The Lean 4.19.0 run at trust zero
passed **11 modules and 54 public reports**, all
repeated on one import, allowing only propext,
Classical.choice and Quot.sound.

* [Margins](Margins.lean), [Crowding](Crowding.lean)
  and [Rosters](Rosters.lean) cover offset averaging,
  ordered losses, multiplicities, injection and
  independent nonnegative sums.
* [Cutoffs](Cutoffs.lean), [RankPrice](RankPrice.lean)
  and [Outside](Outside.lean) check the trace, trimming,
  norm budgets and exterior recurrence.
* [Reserve](Reserve.lean), [Radii](Radii.lean),
  [Power](Power.lean), [Layers](Layers.lean) and
  [Mutual](Mutual.lean) check the residual action,
  radius budgets, net exponents, noncommuting
  telescoping, support counting and pair charges.

Finite results on the same sources:

* [Packets](check_packets.py) with [model](pair_model.py)
  passed 2,432 coefficient identities, 256 rotations
  and 373,240 assignment checks. The incorrect degree
  rule was distinguished in 933 cases.
* [Heights](check_heights.py) passed 82,975 height
  tuples and 20,480 reconstructions, with 195
  nonzero high partners.
* [Geometry](check_geometry.py) checked 18,240
  offsets, 7,956 lists, 2,550 recurrence steps
  and 1,941 exterior tests.
* [Energy](check_hot.py) checked 95,981 arrow graphs,
  191,962 partitions, 39,078 subset terms and
  140,301 nested witnesses.
* [Numerical diagnostics](check_blocks.py) passed
  168 prefix ranks, 112,680 minor rows and 72
  trims. Reversing the compression order violated
  120 prefix caps. Random simple cuts are used in
  this test. The proof allows ties.

These programs check finite parts of the argument.
The Hilbert space, multiscale and uniform estimates
are written proofs. Independent review is requested,
especially of Tilt §3, the appended mark in Collision,
the common constraint in Extension, and the filtration
and frame replacements in Several §§3–4.
