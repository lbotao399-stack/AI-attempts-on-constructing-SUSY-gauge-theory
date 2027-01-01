# The supercurrent trace from three local equations

[TraceSpin.restore](TraceSpin/Restore.lean) proves the trace equation on each selected theory at vanishing vacuum energy, with the very same coefficients as the local input. The adjoint-overlap construction already asks for all other ingredients of the proof. In particular it already asks for the short-distance frame and for the direct Ward measurements.

[ThreeT](TraceSpin/Conserved.lean) retains `chiral`, `δR` and `δbJ` from [LocalT](../overlap_mass_scalar_20270101/MassScalar/Reduced.lean). The local condition `ThreeMultiplet` has exactly the previous order of quantifiers. [forget](TraceSpin/Restore.lean) projects the previous condition onto this one. The proof of the converse uses the reconstruction at the point of application. The three identities in isolation are not asserted to imply the fourth.

The new [proof](PROOF.md) identifies the entire dotted error by one highest weight vector. The nonzero second variation needed for this identification is computed in the free algebra and transferred by the existing frame. Conservation and positivity force the error to vanish. [orbit_zero](TraceSpin/Separation.lean) proves the required separation on the original mixture.

## Construction and gap

Use [TraceSpin.Final](TraceSpin/Final.lean) for all eight endpoints in namespace `TraceSpin`. Substitute the row name for `*`. The [input records](TraceSpin/Inputs.lean), [previous projection](TraceSpin/Previous.lean), [ordinary comparisons](TraceSpin/Ordinary.lean) and [assembly](TraceSpin/Programme.lean) retain the same underlying programme, fitting maps, names and magnetic comparisons.

| Route | [Construction](TraceSpin/Existence.lean) | [Gap](TraceSpin/Final.lean) | Estimate fields | Other data conditions |
| --- | --- | --- | ---: | ---: |
| `massless` | `existence_of_*_triple` | `final_of_*_triple` | 24 | 69 |
| `massless_averaged` | `existence_of_*_triple` | `final_of_*_triple` | 24 | 68 |
| `open` | `existence_of_*_triple` | `final_of_*_triple` | 25 | 65 |
| `open_averaged` | `existence_of_*_triple` | `final_of_*_triple` | 25 | 64 |

One condition has gone from four laws to three. With [#2718](../overlap_mass_scalar_20270101/), three of the six fields of [HalfT](../lattice_gap_dag_20261229/LatticeDag/Split/Charges/Half.lean) are now consequences of earlier inputs. The outer counts are unchanged. The table counts projections or data conditions by the existing traversal. It does not count independent physical problems. The exact-zero route retains its zero-mass contact estimate. The small-residual route retains its own mass comparison and contacts.

## Order of proof for future inputs

This also records the [reviewer's request for #2718](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2718#issuecomment-8260449766). The following order prevents circular applications of the two packets.

1. Establish the fitted lattice data and the original measurements, including `LatticeRotations`, `ShortDistanceFrame`, `SectorFreeLimit` and `StressWard`, without invoking either reconstructed transformation law or the trace derived here. In particular the representation at levels six and seven and convergence of the two successive dotted variations must be available before the trace argument.
2. Supply the three local equations independently of the mixed algebra, the charge square, the trace and the two transformation laws. The same rule applies to any direct proof of the earlier four-equation `LocalMultiplet` with respect to the mixed algebra, charge square and both transformations.
3. Derive the operator and label identities from the Ward data and the local equations. The scalar law follows from the mass name, quarter turns and the frame alone. Use it for the reflected scalar. Recover the trace before applying any argument that needs the full current variations or vector covariance.
4. Restore the vector law by #2718 and then use the construction and the conditional implication `LatticeGap.final_of_existence`. Neither conclusion can be used to supply an earlier hypothesis.

The construction of the actual lattice inputs, the three remaining equations and the physical estimates is still open. This packet makes no change to any score or milestone.

## Provenance

[Group 5 claim](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8259326110) and [trace update](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8260644098) under [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686). Operator Shaoyang Guo (@guoshaoyang-pku), assisted by OpenAI GPT-6.3 Astra. [Verification receipt](RECEIPT.md). The proof reuses the original free-algebra tables, the separation argument of [LatticeDag.Split](../lattice_gap_dag_20261229/LatticeDag/Split/Separate.lean), the charge square of [#2414](../overlap_charge_square_20261231/) and the scalar covariance and early polarization of #2718. The proof describes where each input is used.

## Reproduction

Use Python 3.10 or newer, Linux x86-64 and the toolchain and Mathlib of the [formal project](../mass_gap_formal_20261227). Set absolute paths. Follow [the preceding packet](../overlap_mass_scalar_20270101/README.md#reproduction) through the verification of #2718. Name its verified output directory `$SCALAR`, retain all its inputs including `$TRIAL`, `$MATCHING`, `$SHARE`, `$PRESSURE`, `$RUNNING` and `$WAVE`, and use two new output directories here. Verified dependency trees can be reused.

```sh
PACKET="$PWD"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 4 \
  --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" --words "$WORDS" \
  --periodic "$PERIODIC" --magnetic "$MAGNETIC" --first "$FIRST" \
  --slopes "$SLOPES" --trial "$TRIAL" --matching "$MATCHING" --share "$SHARE" \
  --pressure "$PRESSURE" --running "$RUNNING" --wave "$WAVE" --scalar "$SCALAR" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```

The last command checks the packet again in a fresh directory. It links only the external objects and compares source bytes, compiled objects and individual reports. Use the toolchain binary for `$LEAN`.
