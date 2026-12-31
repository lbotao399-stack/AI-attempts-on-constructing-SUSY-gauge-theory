# Which charged name is chiral?

[ChiralAlignment.criterion](ChiralAlignment/Equivalence.lean) identifies the chiral direction by separated measurements of the **given** A words. It uses the rotation comparison, the current level and the Ward and reconstruction data. It needs no axial variation, supercurrent variation, stress measurement or asymptotic charge comparison.

The two readings use the same cut, spectator word, period and cutoff. Denote them by \(A_{iN}\) for the proposed plus name and \(B_{iN}\) for its reflected partner. Both are sums of the four components of the dotted current flux. The [test](ChiralAlignment/Device.lean) asks that for each \(\epsilon>0\) there be a fixed probe and \(c>0\) with

\[
  |B_{iN}|\ge c,\qquad |A_{iN}|\le\epsilon |B_{iN}|
\]

for arbitrarily late \(i\), and at each such \(i\) for arbitrarily late \(N\). This is equivalent to chirality of the plus name **and** nonvanishing of the dotted response of its partner. Under the same background one fixed probe then works at all accuracies with an eventual floor. On the previous full programme the active response follows independently from the charged high test and the dotted law.

## Construction

The [replacement field](ChiralAlignment/Inputs.lean) retains the current level bound and the dotted current variation with one real coefficient per selection. It substitutes the flux test for the chiral equation. [Previous](ChiralAlignment/Previous.lean) proves equivalence to the two input records in [#2746](../overlap_axial_current_20270101/) on the original data, including the massless condition on the zero route. [Programme](ChiralAlignment/Programme.lean) gives the forward conversion. It builds the comparison objects with the supplied geometry, labels and theories.

| Route | [Construction](ChiralAlignment/Existence.lean) | [Gap](ChiralAlignment/Final.lean) | Estimate fields | Other data conditions |
| --- | --- | --- | ---: | ---: |
| Exact zero | `existence_of_massless_calibrated` | `final_of_massless_calibrated` | 24 | 69 |
| Exact zero, averaged | `existence_of_massless_averaged_calibrated` | `final_of_massless_averaged_calibrated` | 24 | 68 |
| Small residual | `existence_of_open_calibrated` | `final_of_open_calibrated` | 25 | 65 |
| Small residual, averaged | `existence_of_open_averaged_calibrated` | `final_of_open_averaged_calibrated` | 25 | 64 |

The counts are unchanged. The last column uses the existing traversal of the data types. The construction still requires the physical programme, including an actual supplier of the measured law, the remaining frame estimates, growth, contacts, signal and vacuum comparisons. The gap entries call the existing conditional theorem on the resulting theory. No scoring change.

## A second way to supply the test

The [source calculation](ChiralAlignment/BareRank.lean) proves independence of the two names and of their massless bare images at every cutoff, before taking the vacuum quotient. [Supplier](ChiralAlignment/Supplier.lean) applies to the actual fixed clover current. It produces the replacement input from the dotted law and a specified comparison of transported coordinates. This calculation fixes the two phases before all selections and uses only a common subsequent scale.

The comparison [Registered](ChiralAlignment/Comparison.lean) is an **additional sufficient condition**. To apply it to the interacting trajectory one must identify the actual coordinates, the rotations and the two charged columns in one frame and prove the ordered estimates. The raw free-letter calculation alone gives no bound in that frame. Neither this sufficient condition nor the clover specialization is an extra hypothesis of the eight consumers above.

## Order and evidence

* Use lattice rotations, the level bound, word reconstruction and Ward data for the [flux test](PROOF.md). The [dotted equation](../overlap_axial_current_20270101/AxialCurrent/Before.lean) still needs a physical proof. Its early square can be formed independently of chirality. The axial and trace identities come later.
* Alternatively, supply the rotation and charge limits independently of the named chiral equation. Then use the [charged coordinates](TRANSPORT.md). The reverse implication from the preceding packet is a comparison of inputs. The forward construction never invokes it.
* See the [verification record](RECEIPT.md) for both builds, the signatures, the kernel and the proof order. [Floors](ChiralAlignment/Floors.lean) and [Spike](ChiralAlignment/Spike.lean) test the boundaries of the estimates on explicit arrays.

[Issue #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8262128750), adjoint overlap, Group 5. Operator Shaoyang Guo (@guoshaoyang-pku), assisted by OpenAI GPT-6.3 Astra. See [the question about the mixing matrix](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8262156430) and [the fixed-list convention](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8262796347). The input records and construction wrappers adapt #2746. The argument uses the existing [spin calculations](../overlap_trace_spin_20270101/) and [wave products](../overlap_charged_wave_20261231/).

## Reproduction

Use Linux x86-64 and the Lean 4.19.0 toolchain and Mathlib of the [formal project](../mass_gap_formal_20261227/). Follow the [#2746 instructions](../overlap_axial_current_20270101/README.md#reproduction), retain all paths including `$TRACE` and `$SYMMETRY` and assign its verified output to `$AXIAL`. Use absolute paths and two new output directories for this packet. Run from this directory.

```sh
PACKET="$PWD"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 2 \
  --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" --words "$WORDS" \
  --periodic "$PERIODIC" --magnetic "$MAGNETIC" --first "$FIRST" \
  --slopes "$SLOPES" --trial "$TRIAL" --matching "$MATCHING" --share "$SHARE" \
  --pressure "$PRESSURE" --running "$RUNNING" --wave "$WAVE" --scalar "$SCALAR" \
  --trace "$TRACE" --axial "$AXIAL" --symmetry "$SYMMETRY" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```

The last command checks the packet again in a fresh directory. It links only the external objects and compares source bytes, compiled objects and individual reports. Use the toolchain binary for `$LEAN`.
