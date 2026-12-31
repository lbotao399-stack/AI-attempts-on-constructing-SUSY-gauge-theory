# Growth of the charged mass product from one marked tangent

The charged test of [#2691](../overlap_charged_wave_20261231/) requires a response that tends to zero but survives every exponential bound along a fixed geometric sequence. This packet proves the required growth from the **local** logarithmic expansion, a common momentum cut and two readings of one tangent. It uses only the sum of the two mass columns. There is no assumption on a product in the difference direction.

[Group 5 claim](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8258329179) · [Derivation and open inputs](PROOF.md) · [Source and kernel checks](RECEIPT.md)

## The two uses of the calculation

Write $p_q=\prod_{j<q}v_j$ for the actual even product. For every available prefix, [original_product](MarkedProduct/Endpoints.lean) gives
$$
 c(q+1)^{\kappa\log L/A}\le |p_q|\le C_1(q+1)^{\kappa\log L/a}.
$$
Here $a(j+1)\le\beta_j\le A(j+1)$ and $|\beta_{j+1}-\beta_j|\le D$. The pole in the [original formula (4)](../overlap_adjoint_20261205/overlap_running_witness_dec25.md#L157-L168) is $\kappa=3/\pi^2$. Any $\kappa>0$ works for the exclusion test. The constants in [Power](MarkedProduct/Power.lean) are explicit. There is no need to identify the limiting ratio to the coupling.

* **Before selection**, `MarkedProduct.pair` in [Product](MarkedProduct/Product.lean) uses finite lattice comparisons with fixed relative error strictly below one. The same chart and the same ordered bilinear reading are used throughout each block. The scalar estimate is pulled through the original vacuum division.
* **After selection**, `MarkedProduct.for_estimates` in [Entry](MarkedProduct/Entry.lean) takes the local hypotheses, convergence of each fixed layer, the action and left inverse on a single vector in six dimensions, the identified ordered observable and four short-distance comparisons. It supplies the precise conclusion of `ChargedWave.WaveData.charged` for the candidate limit under the original quantifiers. This proof works directly at the selected reading. It never asks for the finite lattice short-distance estimate used on the first route.

The [controls](MarkedProduct/Incompatible.lean) explain why taking the differences at a convenient subsequence of cuts can fail. [Two-stage examples](MarkedProduct/Sharp.lean) attain both universal constants in the placement comparison and show what can go wrong with a zero suffix.

## Construction and gap

Use the result of `for_estimates` as the charged field of [WaveData](../overlap_charged_wave_20261231/ChargedWave/Inputs.lean), with the same $P$, moves, names and ordered fields. The [four existing construction proofs](../overlap_charged_wave_20261231/ChargedWave/Existence.lean) and [separate conditional gap implications](../overlap_charged_wave_20261231/ChargedWave/Final.lean) are unchanged.

| Mass | Data route | Estimate fields before and after | Data conditions before and after |
| --- | --- | ---: | ---: |
| Exact zero | direct | 24 → 24 | 69 → 69 |
| Exact zero | averaged | 24 → 24 | 68 → 68 |
| Small residual | direct | 25 → 25 | 65 → 65 |
| Small residual | averaged | 25 → 25 | 64 → 64 |

The counts measure the existing interface. This result provides sufficient hypotheses for one of those fields. The estimates on the interacting history, their matching to the same operator and the free comparison still require proofs. In particular the existential arrays in the packet carry no independent certificate of their physical origin. No unconditional leaf or score change is claimed.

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
