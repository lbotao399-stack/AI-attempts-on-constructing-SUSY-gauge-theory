# ReadingFit verification

## Inputs

Linux x86-64, Lean 4.19.0 (commit `6caaee842e94`). Release [base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/0a8295e5eb3473089a36b667adbc871e75fa0ad1) `0a8295e5eb3473089a36b667adbc871e75fa0ad1`. The [#2825](../overlap_column_twist_20270101/) tree is `86d31313184ab11cac8150e713ab7b9d7f3725ca`.

| External project modules | Count | Lock |
| --- | ---: | --- |
| Inputs of ColumnTwist | 4,578 | [ColumnTwist receipt](../overlap_column_twist_20270101/RECEIPT.md) |
| ColumnTwist | 60 | [MODULES.sha256](../overlap_column_twist_20270101/MODULES.sha256) `61f0a75908df138ad81bcea874244b78a4ca1270c2a70dacf7a3f81dd37c5fe8` |

The 4,638 external project modules were reused after input checks.

## Checks

[verify.py](verify.py) compiled 71 modules with `-j1 --trust=0 -DwarningAsError=true` per process. It compared all 273 individual axiom reports to one joint import and checked the application signatures. [repeat.py](repeat.py) independently traversed imports in reverse file order and rebuilt the entire packet serially in a separate fresh directory. The source, object and individual report bytes agree in every case. The allowed axioms are `propext`, `Classical.choice`, `Quot.sound`.

[Audit.lean.in](Audit.lean.in) checks the free column, finite stencil, common fit and transfer signatures and retains the earlier examples. [roster.py](roster.py) checks the estimate and data counts. No new estimate or data field is eliminated here. The historical consumers checked by that script have 24 and 25 estimates, 68 and 64 averaged data fields or 69 and 65 direct data fields, respectively.

The [live consumers](../lattice_gap_open_20261230/) from [#2817](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2817) have 23 and 24 estimates respectively and ask for `turn` on the physical field map in the data. Their data counts are 69 and 65 or 70 and 66. This packet does not remove that condition.

## Proof dependencies

[replay.py](replay.py) uses the repository empty-kernel checker and the selector from @chidafenxiaogui-alt in #2302. Five tests inspect both required and excluded declarations. The finite stencil uses the donor spin matrix and the covariant path identity. The fit uses the joint kernel equivalence and the computed inverse. The last test uses the averaged projection and uniqueness without the index divisibility proof, a selection rule or a turn hypothesis on the chosen map. The rows overlap.

| Group | Constants in proof closure |
| --- | ---: |
| `symbol` | 26,174 |
| `finite support` | 28,836 |
| `joint fit` | 14,611 |
| `recursion` | 17,109 |
| `regular start` | 33,611 |
| All 273 roots with literal support | 36,905 |

The empty-kernel check accepted all 273 roots. The last line of the [log](VERIFIED.txt) records the result of the separate serial run.

## Evidence digests

The joint import and signature logs are generated in the first verification directory.

```text
70de5857c72f5ec5464b6cc1351b0cf287a35be5bba57d4d339d7b294b6ebfbc  MODULES.sha256
39bea0b765196d463decfbc7f7d33c15f4f30990a5eb763185d7766eaf70eeca  axioms.json
ac2d0832e6a773f4a46093d54e51271a57d3adc8c9f7ac67bb1235a9447eb6e4  VERIFIED.txt
c91df04c992df50ac317cc47b757ea872e3ac55a7cc64a3924e8df9e00119fbc  Joint.log
c6b726491c117c544bf91cb0fbfa3b2b01c0a1dc939dcd9a178f6f93557e212d  Scope.log
```
