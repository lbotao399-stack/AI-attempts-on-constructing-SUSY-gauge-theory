# Which lower columns can change the charge?

On each tested lattice the four reflection identities force the charge of every leading coefficient. They also force the charge of many lower coefficients. A coefficient of doubled weight $m$ multiplying a test derivative of order $k$ can have the wrong phase on a pure input of doubled weight $d$ only when

$$
  6\le m,\qquad d-m-2k\in\{2,6,10,\ldots\}.
$$

The first possible failure really occurs. [`WeightTurn.sharp`](WeightTurn/Sharp.lean) gives two reflection-covariant renormalizations on **every** trajectory with the same leading coefficients. One commutes with the charge. On the other, a weight-eight curvature square picks up a weight-six fermion scalar that survives evaluation at every site of every link field. This tests the sufficiency of the polynomial and symmetry hypotheses. There is no claim that the physical fit produces this correction.

[The proof](PROOF.md) constructs projections and bare representatives on the actual smooth-field quotient and identifies the exact error of charge averaging. [The example](SHARP.md) proves the threshold and gives the visibility check. Import `WeightTurn.Supply` with Lean 4.19.0 for the complete package.

## Use with the original ordered map

Let `R = o.R0`, let `J d` be the lattice column on input weight $d$, and write `s d i N` for the region on which this column has started. The period is indexed by $i$ and the cutoff by $N$. An example is $i\ge i_d$, $N\ge q(d)+2K_{q(d)}$. The interface allows the second threshold to depend on $i$ as well. No estimate is used for the dormant entries of `J`.

| Available input | Lean conclusion |
| --- | --- |
| Bounds and symmetries of the active columns, with freedom to choose the bare prescription | [`one_map`](WeightTurn/Mirror.lean) constructs one global renormalization with those columns, reflecting and commuting with the charge on every lattice. |
| Actual identification `realizes R s J` and eventual release, with exact turn on the active columns | [`turn_of_columns`](WeightTurn/Supply.lean) gives `NullTwist.exteriorTest o.R0 G` on any list. |
| Same identification and release, with just the four reflections on the active columns and a spanning list | [`active_exterior`](WeightTurn/Active.lean) gives an **equivalence** between that exterior test and eventual exterior vanishing of the sum of the displayed lower coefficients. |
| Same identification, release and reflections, with that sum null against a stable set of spectators | [`relative`](WeightTurn/Supply.lean) gives both `OrderedIndex.Relative o G` and `LatticeCharacter.ChargeTwo P G (zeroWords o)`. No spanning hypothesis is needed in this direction. |

The inference from an identified map needs no new polynomial bound. [`realizes.priced`](WeightTurn/Active.lean) gets it from `R`. A construction of a suitable map in isolation does not identify `o.R0`. In particular the reflection hypothesis on another field map cannot be used here without proof of the identification.

## Scope

The construction problem is to show that the actual fitted columns give the required charge on the same ordered data. [The charge argument](../overlap_adjoint_20261205/overlap_schedule_charge_equivariance_dec27.md) uses the entire lower-closed set of readings. A separate check of that fit remains necessary, even with all leading terms in hand. The result below the threshold can be used without it. The theorem makes no change to the two shared lists, their physical assumptions, or any score.

[Group 6 of #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8270505287), adjoint overlap #305. Operator Shaoyang Guo (@guoshaoyang-pku) with OpenAI GPT-6.3 Astra. The ordering of the construction is from [one renormalization, Step 2](../one_renormalization_20261230/README.md#step-2-one-map-for-all-dimensions). The [discussion of the physical input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8270727975) gives the next step. [Verification record](RECEIPT.md) and [replay log](VERIFIED.txt).

## Reproduction

Use Linux x86-64, Lean 4.19.0 and the Mathlib of the [formal project](../mass_gap_formal_20261227/). Follow the [#2820 instructions](../overlap_null_twist_20270101/README.md#reproduction). Keep all its absolute input directories and set `$TWIST` to its first verified output directory. Set `$FOUR` to a verified #2811 directory containing `IndexFour/`, or to a nonexistent sibling path where the verifier will build it from the checked-in sources. The same [source and object hashes](FOUR.sha256) are required in either case. Set `$RUN` and `$COLD` to new locations and execute the following here with the direct Lean executable.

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
  --twist "$TWIST" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```
