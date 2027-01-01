# The occupied quarter turn and the projected Wick start

On every finite regulator, on the support of the original gauge density, the occupied exterior coefficient has the trivial character. This holds for every basis of the occupied space, including ranks with singular vacuum compression. In the ordered reading at a site we may therefore rotate all the centered letters by a quarter turn. The same selection holds for products of separately ordered words on pairwise disjoint supports. At coincidence the two plus letters at slots 0 and 1 of one colour give a contact of $-1$.

The regular Wick start in [Short distance (6)–(7)](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md#L145-L181) also respects the turn. Its nonempty part is an invertible change on the filtered gauge-invariant raw polynomials for an invariant, parity-preserving covariance. On the flat graph the covariance of a regular particle and hole in that order is $M-P$. Substitution of the raw graph $M$ can leave a **nonempty** term. In a four-letter test on three colour copies of a two-mode block, the error is exactly minus one singlet bilinear. The difference survives both the free equations and evaluation in the lattice exterior algebra.

## Interface

Import `ColumnTwist.Supply` with Lean 4.19.0. [The derivation](PROOF.md) follows the notation of the [charge note, Lemma 1](../overlap_adjoint_20261205/overlap_schedule_charge_equivariance_dec27.md#L29-L55). [The four-letter test](TEST.md) records the signs, scope and counterexamples.

| Input | Theorem |
| --- | --- |
| Actual gauge support and an element of the span of the occupied basis kets | [`on_span`](ColumnTwist/Sea.lean) fixes it under the turn. [`original_site` and `original_product`](ColumnTwist/Original.lean) give the ordered site and separated-product identities. |
| A finite graph, a projection with its range and two arbitrary rows | [`raw` and `regular`](ColumnTwist/Flat.lean) compute both readings in an explicit CAR ket. |
| Parity-preserving gauge-invariant covariance | [`basisChange`](ColumnTwist/Bijective.lean) is an automorphism on every filtered space. For a balanced covariance it respects the turn. |
| Any measure and a family of finite projected stencils with a prescribed curl block | [`simultaneous`](ColumnTwist/Family.lean) supplies a single bare section, faithful after the nonempty start. Diagonal colour copies almost everywhere suffice for the gauge statement. |
| That section or any `WeightTurn.Lift` and the supported occupied ket above | [`ordered_start` and `ordered_vanish`](ColumnTwist/Supply.lean) give the ordered reading and vanishing at nontrivial character. |

## Scope and next input

The spectral argument has no vacuum divisor. The graph computation uses an explicit transverse chart for the flat comparison only. The integral statements prove structural identities and do not estimate the symbol at zero momentum, establish integrability or derive the curvature metric. A chosen basis need not be a measurable physical normalization. The example uses a finite comparison block.

These are steps toward charge preservation of the physical construction. One still has to transport the actual columns and the marked matching through the common histories, identify the lower-closed readings and the matching in Short distance (8), and identify the resulting map with `o.R0`. The spectral projection on one tested jet may mix chiralities. In particular the theorem here does not assume or prove `IndexRoot.LateEach o.R0 G`, a condition in the [current root](../lattice_gap_index_root_20270101/). There is no change to the estimate lists, data conditions or scores.

[Group 6 of #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8271327124), route adjoint overlap [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), E15.2. Operator Guo Shaoyang (@guoshaoyang-pku) with OpenAI GPT-6.3 Astra. [Verification record](RECEIPT.md) and [replay log](VERIFIED.txt).

## Reproduction

Use Linux x86-64, Lean 4.19.0 and the Mathlib of the [formal project](../mass_gap_formal_20261227/). Follow the [#2822 instructions](../overlap_weight_turn_20270101/README.md#reproduction) and keep all the absolute input directories. Set `$WEIGHT` to its first verified output directory. Set `$RUN` and `$COLD` to new locations and execute the following here with the direct Lean executable.

```sh
PACKET="$PWD"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 3 \
  --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" --words "$WORDS" \
  --periodic "$PERIODIC" --magnetic "$MAGNETIC" --first "$FIRST" \
  --slopes "$SLOPES" --trial "$TRIAL" --matching "$MATCHING" --share "$SHARE" \
  --pressure "$PRESSURE" --running "$RUNNING" --wave "$WAVE" --scalar "$SCALAR" \
  --trace "$TRACE" --axial "$AXIAL" --alignment "$ALIGNMENT" \
  --frame "$FRAME" --symmetry "$SYMMETRY" \
  --character "$CHARACTER" --finite "$FINITE" \
  --index "$INDEX" --spin "$SPIN" --comparison "$COMPARISON" --split "$SPLIT" --affine "$AFFINE" --four "$FOUR" --links "$LINKS" \
  --twist "$TWIST" --weight "$WEIGHT" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```
