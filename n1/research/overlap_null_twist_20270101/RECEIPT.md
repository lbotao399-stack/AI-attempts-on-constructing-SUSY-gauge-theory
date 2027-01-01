# NullTwist verification

## Inputs

Linux x86-64, Lean 4.19.0 (commit `6caaee842e94`). Release [base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e3a5ab1a3704ecea3eb37d7471c8772f1b804b98) `e3a5ab1a3704ecea3eb37d7471c8772f1b804b98`. The [#2815](../overlap_lattice_links_20270101/) tree is `3d996329991448effdabe65d013cc61bd4b8f58f`.

| External project modules | Count | Lock |
| --- | ---: | --- |
| Inputs of LatticeLinks | 4,467 | [LatticeLinks receipt](../overlap_lattice_links_20270101/RECEIPT.md) |
| LatticeLinks | 19 | [MODULES.sha256](../overlap_lattice_links_20270101/MODULES.sha256) `552f86227444a4b6831acca7b01ec2f11a128f0a1293af9b7c66534c9f78824a` |

The 4,486 external project modules were reused after input checks. Work started from `110d0b4c3588725fdbbb04c891930642f22ca5c6`. The release fast-forward adds only material outside these inputs.

## Checks

[verify.py](verify.py) compiled 39 modules with `-j1 --trust=0 -DwarningAsError=true` per process. It compared all 157 individual axiom reports to one joint import and checked the application signatures. [repeat.py](repeat.py) independently traversed imports in reverse file order and rebuilt the entire packet serially in a separate fresh directory. The source, object and individual report bytes agree in every case. The allowed axioms are `propext`, `Classical.choice`, `Quot.sound`.

[Audit.lean.in](Audit.lean.in) checks that the original and alternate terms supply the previous charge consumer at exactly the same ordered map. Its other comparisons are the historical signatures that #2815 locks. [roster.py](roster.py) checks the estimate and data counts. No new estimate or data field is eliminated here. The inherited counts are 24 and 25 estimates, 68 and 64 averaged data fields or 69 and 65 direct data fields, respectively.

A separate [root revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2817) at `bb4c19d4862cf65587ab3105e257ffe77f10cfa6` replaces the old charge estimate with the condition `turn`. It counts 23 and 24 estimates plus 69 and 65 averaged data fields or 70 and 66 direct data fields. Our tests can supply the same charge conclusion. They leave the obligation to justify the chosen field data. The historical scan above does not recount the revised lists.

## Proof dependencies

[replay.py](replay.py) uses the repository empty-kernel checker and the selector from @chidafenxiaogui-alt in #2302. Six groups enforce positive and negative dependency tests. In particular the separated argument uses the finite index theorem and the one-slot test, without assuming raw alignment or the stronger exterior hypothesis. The rows overlap.

| Group | Constants in proof closure |
| --- | ---: |
| `all masses` | 32,501 |
| `gluing` | 31,911 |
| `representatives` | 43,174 |
| `selection` | 50,226 |
| `contacts` | 51,455 |
| `data` | 53,458 |
| All 157 roots with literal support | 54,340 |

The empty-kernel check accepted all 157 roots. The last line of the [log](VERIFIED.txt) records the result of the separate serial run.

## Evidence digests

The joint import and signature logs are generated in the first verification directory.

```text
6be714122a76ff99c384c38f6dbbf190720d7d75c8a9a9dc08857d650af36855  MODULES.sha256
3e07d8837b34fb0a445e3b5a76c2d60c9a5a5762d12491ea59dd3ec64fa8d084  axioms.json
35fb43344a62d9d6734786cf76fb2ffb5f8868149b5dfd07695d81747c9529d7  VERIFIED.txt
e3a19bd10de42e53efa453a771ffa29c6e6934f838e2d14dc940ddfbf6072e4c  Joint.log
c6b726491c117c544bf91cb0fbfa3b2b01c0a1dc939dcd9a178f6f93557e212d  Scope.log
```
