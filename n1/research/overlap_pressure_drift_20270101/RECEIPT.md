# PressureDrift verification

[Release base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/9a76a011ea03d9699d0d7903a64efdbc8f6264f7) `9a76a011ea03d9699d0d7903a64efdbc8f6264f7` contains the reviewed [#2850](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2850) at `18b96ef2695164f759c6c57842af747bf489e0d4` with package tree `2bc04b83fd8b97b16027f46e74b7896ca097df4c`. Platform Linux x86-64, Lean 4.19.0, commit `6caaee842e94`.

| Reused project inputs | Modules | Evidence |
| --- | ---: | --- |
| Inputs of SignedPressure | 4,980 | [SignedPressure receipt](../overlap_signed_pressure_20270101/RECEIPT.md) |
| SignedPressure | 23 | [MODULES.sha256](../overlap_signed_pressure_20270101/MODULES.sha256) `41a72fa18000d45cd534bcbb90255f1bf1848e8e9a2edd747f4f5dc3660ade94` |

All 5,003 external project modules were checked against the upstream inventories. [verify.py](verify.py) compiled 26 new modules in an empty directory with `-j1 --trust=0 -DwarningAsError=true` per process. It compared all 49 named theorem reports with those of a joint import and compiled [the consumer examples](Audit.lean.in). [repeat.py](repeat.py) rebuilt every new module serially, starting from a separate empty directory and visiting files in reverse order subject to imports. The individual sources, objects and axiom reports agree byte for byte. The recorded runs are author-side. During development the comparison in Scope initially lowered the de Bruijn indices incorrectly when removing a block of unused hypotheses. The correction instantiates the unused binders after verifying absence, then compares the two tails. The first build and joint import had passed. I retained those objects, repeated their axiom comparison, reran the corrected Scope and roster, and ran the kernel stage below. The invocation in the README performs these steps in one pass. The [log](VERIFIED.txt) contains the successful build, resumed checks and serial comparison, with the phases marked.

[replay.py](replay.py) uses the repository checker and the selector of @chidafenxiaogui-alt from #2302. It checks dependencies and sends the union of theorem closures to an empty kernel. All 49 roots passed. The only axioms were `propext`, `Classical.choice` and `Quot.sound`.

| Group | Constants | Dependency check |
| --- | ---: | --- |
| Guarded slope | 47,934 | Local sign, two floors and clipped slope. Excludes pressure preparation and the negative-part argument. |
| Original trials | 40,042 | Inspects both actual finite trial predictions and the original match. No transport estimate or boundary example. |
| Positive to full area | 48,113 | Preparation, control, finite returns and final area. Does not use the trial theorem or the signed estimate. |
| Fixed trial comparison | 48,317 | Both the displacement from the trials and the finite count. No signed negative-part input or boundary example. |
| Four families | 85,522 | Full pressure from the new argument followed by the original extraction and magnetic signal. |
| Almost everywhere | 99,196 | Original applications to the almost-everywhere target. |
| Union | 99,270 | Joint closure with common dependencies counted once. |

## Conditions before and after

The [type audit](Audit.lean.in) compares all four statements with #2847. It checks the common prefix, removes the single interval test and its six replacements in the two signatures respectively, checks independence of the remaining inputs from the removed binders, and compares the remaining telescopes. It checks the four applications to `LatticeGap.FinalAE` and retains the earlier comparisons including #2850. The [roster](roster.py) keeps the pinned upstream inventories. Shared leaves are **23 → 23** in the massless branches and **24 → 24** for general masses. The averaged data counts stay **69/65** and the direct ones **70/66**, including `turn`. Under `EnergyNonneg` and the strictly positive displacement, the earlier positive-area and full-area pressure tests are equivalent. The displacement follows from the two original trial readings. Neither those readings nor the energy sign is inferred from a lower bound on the comparison alone. No data, scores or statements on the common lists have changed.

## Evidence digests

[VERIFIED.txt](VERIFIED.txt) combines the first build and kernel log with the final serial comparison. Joint.log and Scope.log are files in the first verification directory. See [reproduction](README.md#reproduction).

```text
6ab9166dafe37221720c9a9546069604f679b943e3f16623ddce0339c0b18e6c  MODULES.sha256
ca87a09a4d1d9e32f0d665245fd6286595e9fccf289791e840673873466419ba  axioms.json
92a30c034c9c332adc2451129eb75624cdbd3c120c5fc74d7b28a4a613653ede  VERIFIED.txt
d5095d6b5b0459a3b6071cb29e7b977d8bebb08eb24e85b4c1d6008bff653710  Joint.log
c226e572a5bf4091ba063d394ca53956c223632b1de76bbc143964bf903936b7  Scope.log
```
