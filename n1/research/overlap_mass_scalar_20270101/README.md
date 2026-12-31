# The two transformation laws of the half multiplet

This packet proves scalar covariance of the charged mass and vector covariance of the axial current on the selected theory. Both were fields in the Group 5 condition `halfMultiplet` of [#2691](../overlap_charged_wave_20261231/). The new condition `localMultiplet` keeps the four equations `chiral`, `δR`, `J_trace` and `δbJ`, with the original quantifiers on the selection, zero energy and coefficients. There is no new identification of the current with a particular bare expression.

[MassScalar.restore](MassScalar/Restore.lean) proves the original condition from these four equations and data already available at the point of use. [MassScalar.restrict](MassScalar/Reduced.lean) forgets the two laws. The proof of the scalar law works even before selecting a zero energy state. The vector proof uses the charge algebra, an auxiliary sector decomposition and the rank of the original zero-integral tests. See the [proof](PROOF.md) for the order of these operations.

## Construction and gap

The new input records are [ReducedData, ReducedZero and ReducedOpen](MassScalar/Inputs.lean). [Previous](MassScalar/Previous.lean) maps the old records to these. In the other direction [on_programme](MassScalar/Programme.lean) restores the transformations on the chosen reconstruction and calls the previous completion theorem. It makes no assertion about a choice of coefficients or a reconstruction outside the old quantifiers.

Import `MassScalar.Final` for all eight endpoints in namespace `MassScalar`. Replace `*` in the table by the route name.

| Route | [Construction](MassScalar/Existence.lean) | [Gap](MassScalar/Final.lean) | Estimate fields | Other data conditions |
| --- | --- | --- | ---: | ---: |
| `massless` | `existence_of_*_reduced` | `final_of_*_reduced` | 24 | 69 |
| `massless_averaged` | `existence_of_*_reduced` | `final_of_*_reduced` | 24 | 68 |
| `open` | `existence_of_*_reduced` | `final_of_*_reduced` | 25 | 65 |
| `open_averaged` | `existence_of_*_reduced` | `final_of_*_reduced` | 25 | 64 |

The outputs are `LatticeGap.Existence` and `LatticeGap.Final`. The gap applications use `LatticeGap.final_of_existence`. The outer counts are unchanged. One estimate field has gone from six component laws to four. The counts of other conditions use the inherited traversal of the input types. They do not count independent physical conjectures.

The local equations, stress Ward estimates, short distance and sector limits, marked and charge measurements and all the other physical hypotheses remain to be supplied for an actual programme. In particular the zero-mass route retains its own exact masslessness data. No score or gate changes are proposed.

## Prior work and scope

This continues the [Group 5 claim](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8259326110) on [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686). @Hope7Happiness [reported](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8259393853) an [earlier independent proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f66af759406f115bb3ca66cde9cbf8c4c137ed44/n1/research/half_multiplet_split_20261230) of the scalar law and a four-equation split. That proof of vector covariance takes an extra `AxialName` identification. The argument here proves the vector law for the current already selected in #2691. Both arguments use the same reconstruction project. The scalar calculation here was developed independently. See [the coordination note](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8259760189) and the [verification receipt](RECEIPT.md).

## Reproduction

Use Python 3.10 or newer, Linux x86-64 and the toolchain and Mathlib of the [formal project](../mass_gap_formal_20261227). Set absolute paths. Follow [the preceding packet](../overlap_charged_wave_20261231/README.md#reproduction) through the verification of #2691. Name its verified output directory `$WAVE`, retain all its inputs including `$TRIAL`, `$MATCHING`, `$SHARE`, `$PRESSURE` and `$RUNNING`, and use two new output directories here. Verified dependency trees can be reused.

```sh
PACKET="$PWD"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 4 \
  --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" --words "$WORDS" \
  --periodic "$PERIODIC" --magnetic "$MAGNETIC" --first "$FIRST" \
  --slopes "$SLOPES" --trial "$TRIAL" --matching "$MATCHING" --share "$SHARE" \
  --pressure "$PRESSURE" --running "$RUNNING" --wave "$WAVE" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```

The last command checks the packet again in a fresh directory. It links only the external objects and compares source bytes, compiled objects and individual reports. Use the toolchain binary for `$LEAN`.
