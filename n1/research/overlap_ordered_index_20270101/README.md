# The ordered axial test in original vacuum units

For the adjoint overlap construction, the charge-two test in [#2780](../overlap_lattice_character_20270101/) has two distinct finite sources. One is a mismatch of **nonempty renormalization coefficients**. The other is an integral over a **finite set of zero-mode counts fixed by the tested word**. [The signed test](OrderedIndex/Relative.lean) retains cancellation between them. It is necessary and sufficient for the preceding test, even if the actual renormalization map mixes all four characters.

The result is a conditional construction step. The test for the interacting theory remains open. The changes below leave the number of outer estimates at 24 for exact zero mass and 25 for the residual-mass route.

## How to use the result

* **General coefficients.** For each fixed separated test in the previous test family, integrate [joint](OrderedIndex/Integrand.lean) with link Haar measure. Bound the absolute value **after** integration by $\varepsilon |Z_0|$, eventually in period and then in cutoff along the prescribed selection. There is one original denominator. The [derivation](PROOF.md) gives the two terms and the single-field correction.
* **Matched coefficients.** Check [Matched](OrderedIndex/Smear.lean) on the projected generators for all sufficiently late cutoffs of all sufficiently late periods. Then only [one signed window](OrderedIndex/Band.lean) remains, for the actual map. With label dimensions $d_j/2$ let $D=\sum d_j$. Only $m=4j+2$ with $3m\le D$ can enter. [Escape](OrderedIndex/Escape.lean), which excludes each bounded exceptional band almost everywhere eventually, suffices. Full index divisibility on the support also suffices.
* **Building one map.** [supply](OrderedIndex/Supply.lean) produces a reflection-covariant, exactly matched map from compatible finite-dimension maps modulo a common stable space. At every dimension it has the same span modulo that space as [all contributing layers](OrderedIndex/Exactly.lean). A specified eigencharacter lifts at the same dimension. This supplies the comparison for that map subject to the stated band condition. It does not prove reflection positivity, the other estimates, or transfer of those estimates from a different map.

[Compare](OrderedIndex/Compare.lean) proves both directions on the same data, including the converse for a realization with this particular quarter turn. [Existence](OrderedIndex/Existence.lean) has four construction consumers. [Final](OrderedIndex/Final.lean) applies the existing mass-gap reduction to those consumers. The signed observable is always evaluated at zero mass, including when the physical comparison is made from the residual-mass programme. The comparison and contact inputs remain in force.

## Provenance

[Group 6 of #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8265909539), independent adjoint overlap route [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305). Operator Shaoyang Guo (@guoshaoyang-pku), assisted by OpenAI GPT-6.3 Astra. The source pin is [ed05f3cf3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/ed05f3cf30de77d54cb9e6c77b5406193dbc2cb5).

* The [source question](../native_referee_source_packet120_20261230/PR2133-actual-original-LatticeCharge-raw-contact-reentry-and-common-label-quarter-character-dec30.md) and Li Botao's raw adapter as corrected in [LatticeCharacter](../overlap_lattice_character_20270101/) specify the action on raw fields. The [anomaly](../overlap_adjoint_20261205/overlap_schedule_axial_anomaly_dec27.md) and [equivariance](../overlap_adjoint_20261205/overlap_schedule_charge_equivariance_dec27.md) arguments motivate the two sufficient inputs. Their full analytic content is not assumed as a Lean theorem.
* The comparison uses [Sprint01](../mass_gap_coincident_and_separated_ward_measurements_20261229/XuGap/Sprint01ChargeSelection.lean), [the finite measure](../mass_gap_u02_finite_measure_20261228/), [the disjoint stencil calculation](../mass_gap_u05_paired_words_20261230/) and the original [OneMap filtration argument](../lattice_gap_dag_20261229/LatticeDag/OneMap.lean). The proof of [Glue](OrderedIndex/Glue.lean) adapts `exists_covariant` with quarter-invariant splittings and localizes its range assertion.
* [Verification](RECEIPT.md) gives source locks, field comparisons, proof dependencies and replay results. Full index divisibility for the physical collar, or an adequate integrated bound in its place, is a separate mathematical task. There is no score or milestone change.

## Reproduction

Use Linux x86-64, Lean 4.19.0 and the Mathlib of the [formal project](../mass_gap_formal_20261227/). Follow the [#2780 instructions](../overlap_lattice_character_20270101/README.md#reproduction). Retain the original paths including `$FRAME` and assign the first checked output to `$CHARACTER`. Use the direct Lean binary, absolute paths and fresh `$FINITE`, `$RUN` and `$COLD` directories. Run from this directory. An optional `--cache DIR` for `finite.py` reuses objects by module name after validation against [the finite lock](FINITE.tsv).

```sh
PACKET="$PWD"
python3 -I -B -u finite.py --lean "$LEAN" --jobs 3 --base "$CHARACTER" --out "$FINITE"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 3 \
  --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" --words "$WORDS" \
  --periodic "$PERIODIC" --magnetic "$MAGNETIC" --first "$FIRST" \
  --slopes "$SLOPES" --trial "$TRIAL" --matching "$MATCHING" --share "$SHARE" \
  --pressure "$PRESSURE" --running "$RUNNING" --wave "$WAVE" --scalar "$SCALAR" \
  --trace "$TRACE" --axial "$AXIAL" --alignment "$ALIGNMENT" \
  --frame "$FRAME" --symmetry "$SYMMETRY" \
  --character "$CHARACTER" --finite "$FINITE" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```

The last command checks the packet again in a fresh directory. It links only the external objects and compares source bytes, compiled objects and individual reports. Use the toolchain binary for `$LEAN`.
