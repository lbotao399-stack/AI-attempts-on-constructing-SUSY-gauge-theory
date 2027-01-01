# Divisibility by four on the original adjoint gauge support

[**LatticeLinks.four**](LatticeLinks/Support.lean) proves the following finite statement. The divisor and the index are integers.

```lean
theorem four (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (h : gaugeDensity r.beta U ≠ 0) : (4:ℤ) ∣ indexValue r U
```

This uses the original regulator at each cutoff and period. The [tower](LatticeLinks/Tower.lean) is constructed inside the proof. There is no hypothesis about a continuum bundle, a smooth lift, a spectral distribution, the existence of a continuum sector, or a mass gap.

| Consequence | Entry |
| --- | --- |
| A multiple of $-8$ for the sign trace at every Boolean seam choice | [trace_eight](LatticeLinks/Trace.lean) |
| Divisibility on every lattice of every trajectory, hence `OnSupport` and `Escape` | [each, support, escape](LatticeLinks/Trace.lean) |
| Exact quarter invariance of the zero-mass density for an arbitrary ordered insertion | [density_invariant](LatticeLinks/Density.lean) |
| For an arbitrary ordered map the entire signed test reduces to its coefficient mismatch | [charge_iff, relative](LatticeLinks/Words.lean) |
| For a map matched on the projected generators at late periods and cutoffs, eventual exact vanishing | [finite_zero, signed](LatticeLinks/Words.lean) |
| One map for all generator lists, under the finite-layer compatibility assumptions of #2789 | [one_map](LatticeLinks/Supply.lean) |

The [proof](PROOF.md) gives the constants, the changes of order and the original spin identification. The [receipt](RECEIPT.md) records Lean checks and the scope of replay.

## Remaining inputs

The exceptional-index contribution of [#2789](../overlap_ordered_index_20270101/) vanishes identically. A physical choice of ordered coefficients is still required. For an arbitrary such choice one must control the [ordered splice](../overlap_ordered_index_20270101/OrderedIndex/Rejected.lean), or prove the sufficient matching property on that very map. Replacing a map can change the contact and positivity estimates. The construction counts remain 24 at zero mass and 25 at small residual mass. This result gives no score change or unconditional continuum conclusion.

## Credit

[Group 6 of #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8269058810), adjoint overlap #305. Operator Shaoyang Guo (@guoshaoyang-pku) with OpenAI GPT-6.3 Astra. The joint interface and the four-copy argument, including the section and counting argument, are [Hope7Happiness's work in #2809 and #2811](../overlap_index_four_copies_20270101/). This packet supplies the subdivision and applies the resulting index theorem to the original gauge density and ordered observables. Its comparison steps use [#2805](../overlap_index_transport_20270101/), [#2808](../overlap_wilson_comparison_20270101/), [#2810](../overlap_split_index_20270101/) and [#2813](../overlap_affine_links_20270101/).

## Reproduction

Use Linux x86-64, Lean 4.19.0 and the Mathlib of the [formal project](../mass_gap_formal_20261227/). Follow the [#2813 instructions](../overlap_affine_links_20270101/README.md#reproduction). Keep all its absolute input directories and set `$AFFINE` to its first verified output directory. Set `$FOUR` to a verified #2811 directory containing `IndexFour/`, or to a nonexistent sibling path where the verifier will build it from the checked-in sources. The same [source and object hashes](FOUR.sha256) are required in either case. Set `$RUN` and `$COLD` to new locations and execute the following here with the direct Lean executable.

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
  --index "$INDEX" --spin "$SPIN" --comparison "$COMPARISON" --split "$SPLIT" --affine "$AFFINE" --four "$FOUR" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```
