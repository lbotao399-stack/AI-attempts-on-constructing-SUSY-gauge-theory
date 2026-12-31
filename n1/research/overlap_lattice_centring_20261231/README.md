# Centring and reflection from the existing ordered estimates

Adjoint overlap construction, [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8243941496).
Shaoyang Guo (@guoshaoyang-pku), assisted by OpenAI GPT-6.3 Astra. Independent review requested. No score change.

## Which input disappears?

For the same programme, coefficients, ordered fields and subsequences, [the four consumers](LatticeCentre/Roots.lean) prove `LatticeGap.Final`. In the direct presentations [Reduced](LatticeCentre/Recover.lean) retains scalar translation and drops the two requests for scalar reflection and the uniform centred bound. The equivalences `zero_iff` and `residual_iff` are on the original witnesses with their existing leaves. In the averaged presentations [Averaged](LatticeCentre/Coefficients.lean) omits the mirror condition on the coefficients and the centred estimate. This suffices to restore the *readout* laws. There is no inference of a coefficient identity from equality of readings.

| Original consumer in LatticeOpen | Original data fields | Here | Physical estimates on both sides |
| --- | ---: | ---: | ---: |
| `final_of_massless` | 73 | 71 | 8 + 21 |
| `final_of_open` | 69 | 67 | 8 + 22 |
| `final_of_massless_averaged` | 72 | 70 | 8 + 21 |
| `final_of_open_averaged` | 68 | 66 | 8 + 22 |

The comparison is against [the original graph](../lattice_gap_open_20261230). It is independent of the separate turn and current calculation in #2334. These counts compare presentations of the same problem. They do not add across branches. The uniform estimate here is for one insertion. The two-mark AP comparison in #2143 addresses a different problem.

## Uniformity and support

1. [Ordered](LatticeCentre/Ordered.lean) extracts the two estimates on the notes from the existing ordered reflection positivity, filled cells and contact at zero mass. The programme already gives the nonvanishing vacuum used here. [Local](LatticeCentre/Local.lean) applies the word bound on these notes themselves, using the identity comparison. The application does not transfer a bound from one bare mass to another.
2. The word bound gives a fixed uniform constant for each individual test eventually, and a second, period-dependent operator bound eventually on all tests. The first quantifier alone would not permit a test chosen at the cutoff. [Jets](LatticeCentre/Jets.lean), [Net](LatticeCentre/Net.lean) and [Approx](LatticeCentre/Approx.lean) construct a finite net of actual compactly supported tests using one additional derivative. At a fixed period use the reciprocal of one plus the second bound as the mesh. [Uniform](LatticeCentre/Uniform.lean) then loses at most one in the first bound. The finite maximum of the cutoffs is taken after the period is fixed.
3. [Geometry](LatticeCentre/Geometry.lean) and [Move](LatticeCentre/Move.lean) recenter by finitely many coarse translations at fixed period. [Piece](LatticeCentre/Piece.lean) splits the recentered test at unit scale, controls each translated piece and sums with the original weighted bound. For each generating label [quantitative](LatticeCentre/Centred.lean) gives an order and constant independent of the support radius and collar. The bound is `C (1 + |2ρ + 2a₀|)⁸`. The starting indices may still depend on the radius and collar.
4. [Positive](LatticeCentre/Positive.lean) and [Half](LatticeCentre/Half.lean) obtain the mean identity on small patches using the original positive-side argument. They move the reflected patch by the reflected translation. [Reflection](LatticeCentre/Reflection.lean) sums the finite split for each fixed test. Its convergence quantifier stays pointwise in the test.

All uses of the grid, translation, label conventions, contact, ordered positivity and filled-cell estimates are explicit. Actual choices satisfying the remaining hypotheses and their physical estimates are open. The proof supplies neither a new raw normalization nor a bound on the full interaction.

## Reproduction

Run from this directory with Python 3.10 or later and the Lean 4.19.0 toolchain of [the formal project](../mass_gap_formal_20261227). Its locked Lake packages must already be built. Supply a new output directory and an absolute path to the Lean executable. Use an existing checked build for the middle input when available.

```sh
python3 -I -B inputs.py
python3 -I -B upstream.py
python3 -I -B upstream.py --lean "$LEAN" --jobs 3 --out "$INPUTS"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 3 --objects "$INPUTS" --out "$RUN"
```

The first two commands just check the source paths, contents and import graph. The third is the optional rebuild. The fourth admits a combined source/object tree only after a second name-and-source hash check. It exposes only pinned upstream objects in a fresh stage and compiles this packet from source. The final replay starts with an empty kernel. The verifier uses the pinned [GoT replay](../gap_of_theory_20261227/Replay.lean) with the [selector by chidafenxiaogui-alt](../lattice_gap_charge_calibration_20261230/ReplayDriver.lean.in) from #2302, changing only the selected namespace.

[Build and replay evidence](RECEIPT.md) records which inputs were shared, the two verification stages and the scope of the checks.
