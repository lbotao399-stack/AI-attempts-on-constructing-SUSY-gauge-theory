# SplitIndex verification

## Inputs

Linux x86-64, Lean 4.19.0 (commit `6caaee842e94`). Release [base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/5dc458ccd9126c55316a1816a931d01753cc75f9) `5dc458ccd9126c55316a1816a931d01753cc75f9`. The [#2808](../overlap_wilson_comparison_20270101/) tree is `ee786ddf57c04292d9607cb9cca06f41d39a516a`.

| External project modules | Count | Lock |
| --- | ---: | --- |
| Inputs of WilsonCompare | 4,403 | [WilsonCompare receipt](../overlap_wilson_comparison_20270101/RECEIPT.md) |
| WilsonCompare | 19 | [MODULES.sha256](../overlap_wilson_comparison_20270101/MODULES.sha256) `d25288595f858ea3205dae4b82ea81592b4797293a4d0cab3e8fe7784f6307d2` |

The 4,422 external project modules were reused after input checks.

## Checks

[verify.py](verify.py) compiled 19 modules with `-j1 --trust=0 -DwarningAsError=true` per process. It compared all 96 individual axiom reports to one joint import and checked the application signatures. [repeat.py](repeat.py) independently traversed imports in reverse file order and rebuilt the entire packet serially in a separate fresh directory. The source, object and individual report bytes agree in every case. The allowed axioms are `propext`, `Classical.choice`, `Quot.sound`.

[Audit.lean.in](Audit.lean.in) checks an arbitrary finite permutation and the three-child physical application. [roster.py](roster.py) checks the estimate and data counts. No new estimate or data field is eliminated here. The inherited counts are 24 and 25 estimates, 68 and 64 averaged data fields or 69 and 65 direct data fields, respectively.

## Proof dependencies

[replay.py](replay.py) uses the repository empty-kernel checker and the selector from @chidafenxiaogui-alt in #2302. Six checks distinguish padding, blocks, rotation, permutation, trisection and physical identification. The exact permutation result excludes the perturbative transfer theorem. The last group requires the original phase comparison and excludes the earlier divisibility test. The rows overlap.

| Group | Constants in proof closure |
| --- | ---: |
| `padding` | 30,353 |
| `blocks` | 29,626 |
| `rotation` | 30,245 |
| `permutation` | 30,440 |
| `trisection` | 30,533 |
| `physical` | 35,156 |
| All 96 roots with literal support | 35,180 |

The empty-kernel check accepted all 96 roots. The last line of the [log](VERIFIED.txt) records the result of the separate serial run.

## Evidence digests

The joint import and signature logs are generated in the first verification directory.

```text
2d10a6f8d87c0191f3ba196feefdc8e80f2fb62091130af75e1404baa774bb71  MODULES.sha256
8292bd86161bf20ce5e90a5150e33e7c37726dc8e77ed821a4fc0c986e7c50d8  axioms.json
0508adfac209e10f656ed8f39df3134a8a8b962f58b8fe7fd187784616f41c01  VERIFIED.txt
c14188dcbb02e453a106e3965319879f39966a991da73f56df92f67c4853c1cb  Joint.log
c6b726491c117c544bf91cb0fbfa3b2b01c0a1dc939dcd9a178f6f93557e212d  Scope.log
```
