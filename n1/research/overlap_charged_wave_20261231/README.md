# A single charged sum for the running argument

Test the same sum $v=\phi+\bar\phi$ in both ordered slots. Only the **even** product of the two by two charged blocks is then needed. An upper bound on a short run of measurements and a positive lower bound at its first offset suffice. This route uses neither a relative bound on the odd product nor the limiting change of chiral basis.

[Group 5 claim](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8257633615) · [Follow-up](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8258329179) · [Proof and physical scope](PROOF.md) · [Verification](RECEIPT.md)

## What to prove on one interacting family

Write $F_m(v,w)$ for the connected lattice integral of the two named insertions at fixed ordered profiles dilated by $r_m=\exp(-hm)$ and multiplied by $r_m^{-2}$, with $h>0$. Every comparison below uses the same finite lattice, normalization and history in the two slots. The [exact determinant identity](ChargedWave/Sum.lean) also gives the test before division by the vacuum.

One sufficient estimate has particularly simple quantifiers. At each sufficiently late $m$, at sufficiently large periods and then sufficiently large cutoffs, find a real $u$ satisfying
$$
 a(m+1)\le u\le A(m+1),\qquad b\le |F_m(uv,uv)|\le B.
$$
Here $a,b>0$, all four constants are fixed, and one pair of profiles works throughout. This is [SumSource](ChargedWave/Even.lean). It implies the required input for every selection. The [sparser test](ChargedWave/SumBlock.lean) only needs arbitrarily late blocks along each relevant selection, an arbitrarily large common lower cutoff for $u$, and polynomial cost and a nonzero response at the start. The step and profiles can depend on the selected theory.

| Available input | What it supplies |
| --- | --- |
| [Even product and one finite response](ChargedWave/OnePrice.lean) | The preceding linear bounds at each scale |
| [One separated free comparison](ChargedWave/Sample.lean) | The same conclusion, allowing a fixed relative error strictly below one |
| [Two transported columns](ChargedWave/Blocks.lean) | The original ordered mixed pair of [#2673](../overlap_sparse_running_20261231/) |
| [Previous estimate records](ChargedWave/Previous.lean) | Both new records on the very same theories |

The [control](ChargedWave/Separation.lean) has both ordered mixed readings equal to zero and constant unit response on the transported sum. It is an example for bilinear forms and numerical transports.

## Construction and gap

[Pair](ChargedWave/Direction.lean) allows any two fixed directions in the plane of the original names, including equal directions. [Eligible fields](ChargedWave/Exclude.lean) are tested against the full dilation operator. The argument requires no invariant line. The length of a block depends on the selected theory, with the same maximum of 21 as before.

[WaveData](ChargedWave/Inputs.lean) replaces `onePair` with `charged` under the same `Theories` quantifier. All other estimates remain in place. Each [construction](ChargedWave/Existence.lean) first concludes `LatticeGap.Existence`. The [gap corollaries](ChargedWave/Final.lean) invoke the existing implication separately.

| Construction theorem in `ChargedWave` | Mass | Estimate fields | Data conditions |
| --- | --- | ---: | ---: |
| `existence_of_massless_wave` | exact zero | 24 → 24 | 69 → 69 |
| `existence_of_massless_averaged_wave` | exact zero | 24 → 24 | 68 → 68 |
| `existence_of_open_wave` | small residual | 25 → 25 | 65 → 65 |
| `existence_of_open_averaged_wave` | small residual | 25 → 25 | 64 → 64 |

The sum response still needs a proof for the actual interacting trajectory in the chosen normalization. The matrix products and the finite free comparison used as sufficient conditions must also come from that trajectory if this route is used. Neither the anomaly nor a consequence of its nonvanishing can supply this input. All remaining physical conditions are retained. No score change is requested.

## Reproduction

Use Python 3.10 or newer, Linux x86-64 and the toolchain and Mathlib of the [formal project](../mass_gap_formal_20261227). Set absolute paths. Follow [the preceding packet](../overlap_sparse_running_20261231/README.md#reproduction) through the verification of #2673. Name its verified output directory `$RUNNING`, retain all its inputs including `$TRIAL`, `$MATCHING`, `$SHARE` and `$PRESSURE`, and use two new output directories here. Verified dependency trees can be reused.

```sh
PACKET="$PWD"
python3 -I -B -u verify.py --lean "$LEAN" --jobs 4 \
  --objects "$INPUTS" --selection "$ENERGY" --square "$SQUARE" --words "$WORDS" \
  --periodic "$PERIODIC" --magnetic "$MAGNETIC" --first "$FIRST" \
  --slopes "$SLOPES" --trial "$TRIAL" --matching "$MATCHING" --share "$SHARE" \
  --pressure "$PRESSURE" --running "$RUNNING" --out "$RUN"
(cd "$RUN" && sha256sum -c "$PACKET/MODULES.sha256")
cmp "$RUN/axioms.json" axioms.json
python3 -I -B -u repeat.py "$RUN" "$COLD" "$LEAN"
```

The last command checks the packet again in a fresh directory. It links only the external objects and compares source bytes, compiled objects and individual reports. Use the toolchain binary for `$LEAN`.
