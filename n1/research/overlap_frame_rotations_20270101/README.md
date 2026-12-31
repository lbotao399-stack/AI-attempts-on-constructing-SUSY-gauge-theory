# Two rotations and one dotted component for the short-distance frame

[FrameRotations.before_square](FrameRotations/Early.lean) gives the rotation comparison needed for the early charge square. At each level and accuracy it suffices to match the basis columns of **two fixed Euclidean rotations** with the same change of coordinates. The pair is independent of the theory, dimension and accuracy. The argument uses no charge limit, growth bound or shell estimate. [The converse](FrameRotations/Before.lean) gives equivalence at the level of the programme.

Once the earlier algebra is available, [from_stage](FrameRotations/Order.lean) restores the full frame using just the second dotted component. Its normalization is read from a fixed free vector and a single output coordinate. The physical limits are still required. [The proof](PROOF.md) separates the two stages and the construction of an exactly equivariant tower.

## What changes

* [The earlier column tests](../overlap_frame_columns_20261231/) use a joint spanning list of at most twice the squared dimension, both dotted components and a supplied sequence of normalizations. Here two prescribed pairs suffice in every dimension. [One pair can fail](FrameRotations/One.lean) for a prescribed family of coordinates already in dimension two.
* [Coherent correction](FrameRotations/Exact.lean) replaces a moving approximate family by an exactly equivariant one at every index, compatible across **all** levels. The near-identity comparison holds at each fixed level. [Preservation](FrameRotations/Preserve.lean) keeps the scales, factors, exponents and the original shell assertion.
* [Staged](FrameRotations/Stage.lean) asks for the early approximation first. The later supplier may use the actual early algebra. It must give one compatible family satisfying the two rotation limits, one normalized dotted limit, the sizes and the shell together. Its coordinates can differ from the early choices. No uniform accuracy in the weight and no rate of convergence are inferred.

## Construction and scope

The [input records](FrameRotations/Inputs.lean) replace only `shortDistanceFrame` in [#2758](../overlap_chiral_alignment_20270101/) by `stagedFrame`. [Programme](FrameRotations/Programme.lean) restores the earlier hypotheses at the given choices of geometry and theories. [Equivalent](FrameRotations/Equivalent.lean) proves the reverse implications on the original data, including the massless hypothesis on the zero route.

| Route | [Construction](FrameRotations/Existence.lean) | [Gap](FrameRotations/Final.lean) | Estimate fields | Other data conditions |
| --- | --- | --- | ---: | ---: |
| Exact zero | `existence_of_massless_staged` | `final_of_massless_staged` | 24 | 69 |
| Exact zero, averaged | `existence_of_massless_averaged_staged` | `final_of_massless_averaged_staged` | 24 | 68 |
| Small residual | `existence_of_open_staged` | `final_of_open_staged` | 25 | 65 |
| Small residual, averaged | `existence_of_open_averaged_staged` | `final_of_open_averaged_staged` | 25 | 64 |

The [field and data counts](roster.py) are unchanged. These are conditional construction and mass-gap theorems. One must still realize the finite-dimensional comparisons, the common later family and the remaining physical inputs on the interacting trajectory. In particular the proof does not construct the continuum field data, bound the shell, establish energy growth, or give the positive signal. No score change is requested.

[Issue #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8263207673), adjoint overlap, Group 5. See [the requested order of proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8263293051). Operator Shaoyang Guo (@guoshaoyang-pku), assisted by OpenAI GPT-6.3 Astra. The construction entries adapt #2758. The geometric comparison in [Points](FrameRotations/Points.lean) follows the argument in [Agree](../lattice_gap_dag_20261229/LatticeDag/Split/Agree.lean). The [verification record](RECEIPT.md) lists the pinned inputs, joint checks, dependency exclusions and kernel replay.

## Reproduction

Use Linux x86-64 and the Lean 4.19.0 toolchain and Mathlib of the [formal project](../mass_gap_formal_20261227/). Follow the [#2758 instructions](../overlap_chiral_alignment_20270101/README.md#reproduction), retain all paths including `$AXIAL` and `$SYMMETRY` and assign its verified output to `$ALIGNMENT`. Use absolute paths and two new output directories for this packet. Run from this directory.

```sh
PACKET="$PWD"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 2 \
  --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" --words "$WORDS" \
  --periodic "$PERIODIC" --magnetic "$MAGNETIC" --first "$FIRST" \
  --slopes "$SLOPES" --trial "$TRIAL" --matching "$MATCHING" --share "$SHARE" \
  --pressure "$PRESSURE" --running "$RUNNING" --wave "$WAVE" --scalar "$SCALAR" \
  --trace "$TRACE" --axial "$AXIAL" --alignment "$ALIGNMENT" \
  --symmetry "$SYMMETRY" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```

The last command checks the packet again in a fresh directory. It links only the external objects and compares source bytes, compiled objects and individual reports. Use the toolchain binary for `$LEAN`.
