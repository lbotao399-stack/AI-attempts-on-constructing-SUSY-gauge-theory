# A sparse two-point test for the running estimate

A single ordered pair of the original named insertions suffices for the trace argument on each selected zero-energy limit. It is enough to see arbitrarily small blocks of at most **21 consecutive scales** and to rule out exponential decay along the same geometric grid. The blocks and the observations that rule out exponential decay can occur at different scales.

[Group 5 claim](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8256349269) · [Follow-up](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8257261481) · [Mathematical proof](PROOF.md) · [Verification](RECEIPT.md)

## What to check on the interacting lattices

Fix a selection and use the same test functions, names and log step throughout. The [two finite inequalities](SparseRunning/Native.lean) compare the modulus of an undivided determinant
$$
  D = W_{12} Z - W_1 W_2
$$
to positive multiples of $r^2 |Z|^2$, where $r=\exp(-hm)$, $h>0$. The $W$'s are ordered word integrals of the dilated tests on the same lattice and $Z$ is its original vacuum. The [determinant identity](SparseRunning/Raw.lean) allows an arbitrary common subtraction, including zero.

* For every positive tolerance and arbitrarily late starts, one entire block passes the upper test on cofinally many periods and, inside each of those periods, cofinally many cutoffs.
* For each $0<\rho<1$ and $C>0$, at some scale the lower test with multiplier $C\rho^m$ passes with the same order of quantifiers.

[NativePair](SparseRunning/OnePair.lean) gives the precise block length and permits the test pair and step to depend on the selected theory. [BeforeSelection](SparseRunning/Before.lean) is a stronger sufficient test on the full trajectory. The earlier [running estimate implies the new input](SparseRunning/Previous.lean). The construction uses the new input directly. An [exact six-dimensional example](SparseRunning/Threshold.lean) explains the length 21 in the general two-leg equation. It does not establish optimality in the physical theory.

## Construction and gap

[ProbeData](SparseRunning/Inputs.lean) replaces `runningWitness` in [#2528](../overlap_magnetic_vacuum_20261231/MagneticVacuum/Inputs.lean) with `onePair`. It preserves the quantification over candidate theories and uses the same roster of names. The five estimates for the coupling family remain those of [#2651](../overlap_pressure_ratio_20261231/). Each [construction theorem](SparseRunning/Existence.lean) concludes `LatticeGap.Existence`. Its [gap corollary](SparseRunning/Final.lean) invokes the established implication separately.

| Construction theorem in `SparseRunning` | Mass | Estimate fields | Data conditions |
| --- | --- | ---: | ---: |
| `existence_of_massless_sparse` | exact zero | 24 → 24 | 69 → 69 |
| `existence_of_massless_averaged_sparse` | exact zero | 24 → 24 | 68 → 68 |
| `existence_of_open_sparse` | small residual | 25 → 25 | 65 → 65 |
| `existence_of_open_averaged_sparse` | small residual | 25 → 25 | 64 → 64 |

The physical estimate still requires evidence for **both** tests on one and the same interacting trajectory. The argument supplies no such evidence unconditionally. All other estimates, including the short-distance frame, the Ward inputs, the magnetic signal and the energy bounds used here, retain their stated hypotheses. No score change is requested.

## Reproduction

Use Python 3.10 or newer, Linux x86-64 and the toolchain and Mathlib of the [formal project](../mass_gap_formal_20261227). Set absolute paths. Follow [the preceding packet](../overlap_pressure_ratio_20261231/README.md#reproduction) through the verification of #2651. Name its verified output directory `$PRESSURE`, retain all its inputs including `$TRIAL`, `$MATCHING` and `$SHARE`, and use two new output directories here. Verified dependency trees can be reused.

```sh
PACKET="$PWD"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 4 \
  --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" --words "$WORDS" \
  --periodic "$PERIODIC" --magnetic "$MAGNETIC" --first "$FIRST" \
  --slopes "$SLOPES" --trial "$TRIAL" --matching "$MATCHING" --share "$SHARE" \
  --pressure "$PRESSURE" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```

The last command checks the packet again in a fresh directory. It links only the external objects and compares source bytes, compiled objects and individual reports. Use the toolchain binary for `$LEAN`.
