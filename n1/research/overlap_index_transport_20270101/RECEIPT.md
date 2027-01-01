# IndexTransport verification

## Inputs

Linux x86-64, Lean 4.19.0 (commit `6caaee842e94`). The working pin was `078b499f5cfc57113e11782b6823b91c3411a3b2`. The release [base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f6bc763ed669d83dbba7849abb14caa36ec9c257) is `f6bc763ed669d83dbba7849abb14caa36ec9c257`. The U01 and U02 sources, and the OrderedIndex tree `f07ec9a89fcea99f0068fa0584278530c61d41b1`, agree at both commits.

| External project modules | Count | Lock |
| --- | ---: | --- |
| Through LatticeCharacter and the finite-measure extension | 4,335 | [OrderedIndex receipt](../overlap_ordered_index_20270101/RECEIPT.md) |
| OrderedIndex | 52 | [MODULES.sha256](../overlap_ordered_index_20270101/MODULES.sha256) `d95930f1d0b0efbf3c4dd67471c9b8673c8658a1a8ee871c5c9c1fdfa0f5f2a5` |

The 4,387 external modules were reused after input checks. This run has no dependency on the two subsequent vacuum-coefficient packets.

## Checks

[verify.py](verify.py) compiled 16 modules with `-j1 --trust=0 -DwarningAsError=true` per process. It compared all 57 individual axiom reports to one joint import and checked the application signatures. [repeat.py](repeat.py) independently traversed imports in reverse file order and rebuilt the entire packet serially in a fresh directory. The source, object and individual report bytes agree in every case. The allowed axioms are `propext`, `Classical.choice`, `Quot.sound`.

[Audit.lean.in](Audit.lean.in) fixes the original trace and the thermal application at the indicated types. [roster.py](roster.py) checks that the earlier #2789 signed-test substitution is the only change relative to the character input. No new estimate or data field is eliminated here. The inherited counts are 24 and 25 estimates, 68 and 64 averaged data fields or 69 and 65 direct data fields, respectively.

## Proof dependencies

[replay.py](replay.py) uses the repository empty-kernel checker and the selector from @chidafenxiaogui-alt in #2302. Six checks enforce the separation of spectral rank, arbitrary phases, the gap, physical trace, support and charge. In particular the holonomy and gap proofs do not call the physical index, and the original trace calculation does not depend on the support test. The rows overlap.

| Group | Constants in proof closure |
| --- | ---: |
| `rank` | 29,862 |
| `holonomy` | 34,708 |
| `gap` | 34,106 |
| `original` | 34,860 |
| `support` | 34,884 |
| `charge` | 43,269 |
| All 57 roots with literal support | 43,303 |

The empty-kernel check accepted all 57 roots. The last line of the [log](VERIFIED.txt) records the result of the separate serial run.

## Evidence digests

The joint import and signature logs are generated in the first verification directory.

```text
17ac8250c12d26bed8a4e956bbe7298a720ffb15e710cab3263d2af1ea0a7fbe  MODULES.sha256
9bc6e23e759a903b7f8316355a0ea96fb4854753fcf3f819714ce3bcfab35f53  axioms.json
eebacdb67961bd2822d62678014cfe5f7896afa57aa36f4a9961321f68606bc8  VERIFIED.txt
ae9d90e5311c130d7d5554c45af0ae069c359ba43465fb13651df301c03684a6  Joint.log
c6b726491c117c544bf91cb0fbfa3b2b01c0a1dc939dcd9a178f6f93557e212d  Scope.log
```
