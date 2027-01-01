# ColumnTwist verification

## Inputs

Linux x86-64, Lean 4.19.0 (commit `6caaee842e94`). Release [base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/fff6188f55af173a6e5998d275715ac5a556e800) `fff6188f55af173a6e5998d275715ac5a556e800`. The [#2822](../overlap_weight_turn_20270101/) tree is `7f007968542f72eadae050692d39d23e1fe114c4`.

| External project modules | Count | Lock |
| --- | ---: | --- |
| Inputs of WeightTurn | 4,525 | [WeightTurn receipt](../overlap_weight_turn_20270101/RECEIPT.md) |
| WeightTurn | 53 | [MODULES.sha256](../overlap_weight_turn_20270101/MODULES.sha256) `ad6098bee5f7a2a2d16bc608a4d19ee3d496b62aadc75030ca358f252defc999` |

The proof build was made at [facd31fb3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/facd31fb310f6c5fbb0ed2883741d062142b6951). The release base includes #2817 and a separate archival directory. The two changed Lean files in the shared list after #2817 are outside the imported closure. The 3,065-source loader reproduced its original digest at the release base.

The 4,578 external project modules were reused after input checks.

## Checks

[verify.py](verify.py) compiled 60 modules with `-j1 --trust=0 -DwarningAsError=true` per process. It compared all 202 individual axiom reports to one joint import and checked the application signatures. [repeat.py](repeat.py) independently traversed imports in reverse file order and rebuilt the entire packet serially in a separate fresh directory. The source, object and individual report bytes agree in every case. The allowed axioms are `propext`, `Classical.choice`, `Quot.sound`.

[Audit.lean.in](Audit.lean.in) checks the actual site reading and signed rank equation. Its earlier examples keep the signatures up to #2822 fixed. [roster.py](roster.py) checks the estimate and data counts. No new estimate or data field is eliminated here. The inherited counts are 24 and 25 estimates, 68 and 64 averaged data fields or 69 and 65 direct data fields, respectively.

These are the two historical consumers checked in the replay. The [live consumers](../lattice_gap_open_20261230/) from [#2817](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2817) have 23 and 24 estimates respectively and ask for `turn` on the physical field map in the data. Their data counts are 69 and 65 or 70 and 66. This packet does not remove that condition.

## Proof dependencies

[replay.py](replay.py) uses the repository empty-kernel checker and the selector from @chidafenxiaogui-alt in #2302. Six tests require specific pre-existing and new lemmas and exclude downstream assumptions. In particular the rank proof uses the supported Wilson index, the flat reading uses the CAR and graph calculation, the Wick calculation is independent of the spectral theory, and the occupied-site statement uses neither a condition on the fitted map nor a selection rule as input. The rows overlap.

| Group | Constants in proof closure |
| --- | ---: |
| `occupied rank` | 46,402 |
| `ordered reading` | 46,888 |
| `flat ket` | 24,532 |
| `Wick inverse` | 15,734 |
| `nonempty excess` | 31,073 |
| `site` | 48,076 |
| All 202 roots with literal support | 48,963 |

The empty-kernel check accepted all 202 roots. The last line of the [log](VERIFIED.txt) records the result of the separate serial run.

## Evidence digests

The joint import and signature logs are generated in the first verification directory.

```text
61f0a75908df138ad81bcea874244b78a4ca1270c2a70dacf7a3f81dd37c5fe8  MODULES.sha256
5246526e1b55e25171148b97ebb79ec4492e2d89fc8ec4584bd30d6e0a899725  axioms.json
29979632b402137bd23c8ffd6584fcc43d19db68acfd77250ccac7f892a941c6  VERIFIED.txt
56e99ce7ea373ecfc1c5022655bc42d9b35ace690740494f99ceb49e4c518d38  Joint.log
c6b726491c117c544bf91cb0fbfa3b2b01c0a1dc939dcd9a178f6f93557e212d  Scope.log
```
