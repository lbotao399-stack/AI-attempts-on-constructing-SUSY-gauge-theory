# WeightTurn verification

## Inputs

Linux x86-64, Lean 4.19.0 (commit `6caaee842e94`). Proof [base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/eb9950d4bad17d25c5210bfaafd91014e652c73e) `eb9950d4bad17d25c5210bfaafd91014e652c73e`. The [#2820](../overlap_null_twist_20270101/) tree is `afa7590b9a14332b184861e67160fe2137e15c1a`.

| External project modules | Count | Lock |
| --- | ---: | --- |
| Inputs of NullTwist | 4,486 | [NullTwist receipt](../overlap_null_twist_20270101/RECEIPT.md) |
| NullTwist | 39 | [MODULES.sha256](../overlap_null_twist_20270101/MODULES.sha256) `6be714122a76ff99c384c38f6dbbf190720d7d75c8a9a9dc08857d650af36855` |

The release branch advanced to [62cf1a413](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/62cf1a413f2887a213cfb3caed4d915e1e5f9db8) for the generated index. The only intervening changes were the index and a separate archive in #2821. All compiled inputs are unchanged.

The 4,525 external project modules were reused after input checks.

## Checks

[verify.py](verify.py) compiled 53 modules with `-j1 --trust=0 -DwarningAsError=true` per process. It compared all 211 individual axiom reports to one joint import and checked the application signatures. [repeat.py](repeat.py) independently traversed imports in reverse file order and rebuilt the entire packet serially in a separate fresh directory. The source, object and individual report bytes agree in every case. The allowed axioms are `propext`, `Classical.choice`, `Quot.sound`.

[Audit.lean.in](Audit.lean.in) checks the switched construction and both charge tests on the original ordered map. The earlier examples lock the consumer signatures used by #2820. [roster.py](roster.py) checks the estimate and data counts. No new estimate or data field is eliminated here. The inherited counts are 24 and 25 estimates, 68 and 64 averaged data fields or 69 and 65 direct data fields, respectively.

A separate [root revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2817) at `bb4c19d4862cf65587ab3105e257ffe77f10cfa6` replaces the old charge estimate with the condition `turn`. It counts 23 and 24 estimates plus 69 and 65 averaged data fields or 70 and 66 direct data fields. Our tests can supply the same charge conclusion. They leave the obligation to justify the chosen field data. The historical scan above does not recount the revised lists.

## Proof dependencies

[replay.py](replay.py) uses the repository empty-kernel checker and the selector from @chidafenxiaogui-alt in #2302. Six groups check the upper and lower bounds on the proof dependencies. The active-row test uses the bare construction and the actual degree bounds. The separated argument uses the four-divisibility theorem and the one-slot test. Neither a hypothesis of exact active charge nor the exterior test is used in that argument. The rows overlap.

| Group | Constants in proof closure |
| --- | ---: |
| `homogeneous quotient` | 29,080 |
| `bare map` | 29,886 |
| `lower blocks` | 30,593 |
| `counterexample` | 30,847 |
| `active rows` | 30,872 |
| `selection` | 51,565 |
| All 211 roots with literal support | 51,825 |

The empty-kernel check accepted all 211 roots. The last line of the [log](VERIFIED.txt) records the result of the separate serial run.

## Evidence digests

The joint import and signature logs are generated in the first verification directory.

```text
ad6098bee5f7a2a2d16bc608a4d19ee3d496b62aadc75030ca358f252defc999  MODULES.sha256
2c508a653c1c5887d8a3ea6d4cf2710ea1b8d4b6a284b22fb7b31769c85e47f0  axioms.json
d7084c7a9ab33c04b8aa37b7fd75f549546fa1e61a7a358e387bb25d14a00671  VERIFIED.txt
e098e2186dc139cccc617ee7167309e3f9e4aec73e782407ff9e066ad6c36f55  Joint.log
c6b726491c117c544bf91cb0fbfa3b2b01c0a1dc939dcd9a178f6f93557e212d  Scope.log
```
