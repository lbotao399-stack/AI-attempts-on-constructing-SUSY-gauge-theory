# WilsonCompare verification

## Inputs

Linux x86-64, Lean 4.19.0 (commit `6caaee842e94`). Release [base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6771eb060ea423aeefe360e81ebec9cfbb274d06) `6771eb060ea423aeefe360e81ebec9cfbb274d06`. The [#2805](../overlap_index_transport_20270101/) tree is `de0cc3da4bd8516720a848f1e0a3e7ea2caf5067`.

| External project modules | Count | Lock |
| --- | ---: | --- |
| Through OrderedIndex including the finite-measure extension | 4,387 | [IndexTransport receipt](../overlap_index_transport_20270101/RECEIPT.md) |
| IndexTransport | 16 | [MODULES.sha256](../overlap_index_transport_20270101/MODULES.sha256) `17ac8250c12d26bed8a4e956bbe7298a720ffb15e710cab3263d2af1ea0a7fbe` |

The 4,403 external project modules were reused after input checks. An initial input check stopped before compilation because the remote source mirror lacked the #2805 manifest. We supplied the file from the base commit, checked its digest above and used a fresh output directory.

## Checks

[verify.py](verify.py) compiled 19 modules with `-j1 --trust=0 -DwarningAsError=true` per process. It compared all 86 individual axiom reports to one joint import and checked the application signatures. [repeat.py](repeat.py) independently traversed imports in reverse file order and rebuilt the entire packet serially in a separate fresh directory. The source, object and individual report bytes agree in every case. The allowed axioms are `propext`, `Classical.choice`, `Quot.sound`.

[Audit.lean.in](Audit.lean.in) checks the rectangular increment and four-divisibility statements together with the earlier physical comparison. [roster.py](roster.py) checks the estimate and data counts. No new estimate or data field is eliminated here. The inherited counts are 24 and 25 estimates, 68 and 64 averaged data fields or 69 and 65 direct data fields, respectively.

## Proof dependencies

[replay.py](replay.py) uses the repository empty-kernel checker and the selector from @chidafenxiaogui-alt in #2302. Six proof closures separate the segment, transport, colour, admission, forward and physical statements. The first five exclude the physical index. The last requires the original holonomy result and excludes the four-divisibility criterion from #2805 as a premise. The rows overlap.

| Group | Constants in proof closure |
| --- | ---: |
| `segment` | 29,970 |
| `transport` | 30,116 |
| `colour` | 25,567 |
| `admission` | 30,812 |
| `forward` | 30,153 |
| `physical` | 34,972 |
| All 86 roots with literal support | 35,000 |

The empty-kernel check accepted all 86 roots. The last line of the [log](VERIFIED.txt) records the result of the separate serial run.

## Evidence digests

The joint import and signature logs are generated in the first verification directory.

```text
d25288595f858ea3205dae4b82ea81592b4797293a4d0cab3e8fe7784f6307d2  MODULES.sha256
7ab213d75682b24d8b69704c6d2efd3675bf2fd926cc7035949bb568e0bfa490  axioms.json
788c9874216bb78f0a15f2195a21b920e56f3a0262b688d4bc9d5c7a157228e3  VERIFIED.txt
46181991f65b188d589b7041ce3e245a56a2995266c1f19f7d61941c5721434c  Joint.log
c6b726491c117c544bf91cb0fbfa3b2b01c0a1dc939dcd9a178f6f93557e212d  Scope.log
```
