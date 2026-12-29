# Localized overlap spinors and the six-slot sharp comparison

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2 and XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

The [six-slot obstruction](../mass_gap_d01_sharp_lines_20261229/mixed_rows.md)
leaves a scalar when two nearly parallel low responses are cut
at different heights. Bounds for one microscopic pair cannot
by themselves exclude it. Here we bound a portion of the
**absolute** variation on the original gauge integral. No score
change is proposed.

Consider a low spinor concentrated within a growing ball of
lattice radius $R$ with $tR^2\to0$, where $t$ is the original
bare flag threshold.
Require either a vanishing maximum plaquette chord on a slightly
larger ball or a vanishing ratio of the maximum amplitude to its
counting four-norm after localization. [Cores §1](cores.md) and
[Regions §4](regions.md) give the precise hypotheses. When both
chiralities have such vectors with centers at most a polynomial
in the depth apart in lattice units, their combined action on strong failed
plaquettes is at least $128\pi^2/81$ in the limit. A single
chirality gives half this value.

For six displayed ordinary slots it suffices that **one** of
those two vectors is in the span of the low heights participating
in the tuple. The other may come from elsewhere in that low
window. On these tuples the integrated absolute sum of each
whole projected word, and hence the replacement error, is at
most a polynomial in the depth times $a^{1/8}$. All heights
are those of the actual half-overlap. There is no isolation
condition or upper bound on the rank of a tied height.
[Windows §1](windows.md) states a more general test by the trace
on strong flag neighborhoods and also gives a restricted
eight-slot estimate.

## Proof map

| Step | What is needed |
|---|---|
| [Overlap](overlap.md) | Sort gauge paths and estimate the error on the input vector. Remove the free pole to control both the symmetric derivative and all second differences. |
| [Threshold](threshold.md) | Retain the chiral curvature in the lattice square identity. Interpolate spinors cube by cube and control the jumps of their lengths. Use the sharp continuum scalar Sobolev inequality after smoothing. |
| [Cores](cores.md) | Cut off on the actual projected space and locate a common original flag group. |
| [Marked](marked.md) | Reserve the failed-face price before the startup sum. Keep the first mass and flag sites fixed through scalar extraction. Use the same fitted transfer and one divisor. |
| [Regions](regions.md) | Sum the tilted action across groups. Use a common set of faces for both spinors, including overlapping balls. |
| [Windows](windows.md) | Use a site-weighted complete-pair sum and split the complex multiplicities between two legal quaternionic occupancies. One factor in the six-slot case needs only the original one-probe estimate. |
| [Spectators](spectators.md) | Add arbitrary fixed numbers of high pairs. Prove the rapid comparison without the spatial test at zero or two low slots. |

The input includes the existing marked and unmarked estimates on
the selected increasing schedule, with their November assumptions.
This is a restriction of the original
[physical comparison](../mass_gap_d01_actual_opposite_cofactor_and_microscopic_predictor_dec29/d01-independent-pr1571-clause-map-frozen-scope-decision-dec29.md).
It leaves open the complementary sharp tuples, including
concentration on longer scales, individual rough lattice cores
outside the tests, and general fixed-degree composites. The next
estimate would have to control those terms in the original
source weight. No general spectral or mass gap follows.

## Reproduction

Run from this directory with the pinned XuGap Mathlib built.
The Git option needs the input commit. The optional
`--november PATH` checks the cited PDF blob.

```sh
python3 -I -B -W error check_sources.py --git
python3 -I -B -W error check_overlap.py
python3 -I -B -W error check_windows.py
python3 -I -B -W error check_tilt.py
packet="$PWD"
cd ../mass_gap_formal_20261227
lake env lean -j1 --trust=0 -R "$packet" "$packet/HeightSplit.lean"
lake env lean -j1 --trust=0 -R "$packet" "$packet/CoreEstimate.lean"
```

[Source check](check_sources.py) uses [the manifest](sources.sha256).
[Matrix check](check_overlap.py) made 6,120 numerical comparisons
and structural checks on two- and three-site axes, with noncommuting
links and flat Cartan holonomies. The latter had eight kernel
coordinates on each torus. [Exact check](check_windows.py)
tested 20,736 occupancy splits, 4,086 paired lists, 494 weighted
site identities, 868 nonzero words, 2,016 height mismatches and
12 rank excesses by integer and rational arithmetic. The block
examples include unequal kernel ranks. [Tilt check](check_tilt.py)
tested 66,429 face and group assignments, rejected 57,099 premature
evaluations and checked 816 orientation and residual rows. Python
3.12 and NumPy 2.3.5 were used.

[HeightSplit](HeightSplit.lean) proves the balanced split for
arbitrary finite rosters, with the selected occurrences balanced
as well. [CoreEstimate](CoreEstimate.lean) checks scalar inequalities
and finite weighted Cauchy. Lean 4.19.0 at trust zero reported only
subsets of the standard three axioms in 12 reports. The operator,
interpolation and integrated estimates are written mathematics and
require separate review. None of these checks proves them.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
