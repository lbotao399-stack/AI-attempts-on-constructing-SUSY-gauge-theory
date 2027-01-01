# LatticeLinks verification

## Inputs

Linux x86-64, Lean 4.19.0 (commit `6caaee842e94`). Release [base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/75ee3fccd1cc5f578921f4d1e1d281d73ab8ab48) `75ee3fccd1cc5f578921f4d1e1d281d73ab8ab48`. The [#2813](../overlap_affine_links_20270101/) tree is `121f5f7b396e71e30aa6406fd319d4bb17ef568e`.

| External project modules | Count | Lock |
| --- | ---: | --- |
| Inputs of AffineLinks | 4,441 | [AffineLinks receipt](../overlap_affine_links_20270101/RECEIPT.md) |
| AffineLinks | 11 | [MODULES.sha256](../overlap_affine_links_20270101/MODULES.sha256) `d3ec2d709be734df66cb189d471ffa7cba726e882adc302d99881c94d6ede690` |
| IndexFour | 15 | [FOUR.sha256](FOUR.sha256) `c2f580758f60d0fd7cb93b2de260e7cd8378a81bc097562ab3d58a8a109e7f78` |

The 4,467 external project modules were reused after input checks. For `--four` this run used the [independent replay of #2811](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2811#pullrequestreview-6580072256) at `2b7c878ab5d720a71068beb31a5ed2d839ba0af4`. The checked-in source tree `b5b2802838d3b3600b0e6dea3034dc78b0825b5b` is unchanged on main. All fifteen pairs were rechecked against the manifest.

## Checks

[verify.py](verify.py) compiled 19 modules with `-j1 --trust=0 -DwarningAsError=true` per process. It compared all 81 individual axiom reports to one joint import and checked the application signatures. [repeat.py](repeat.py) independently traversed imports in reverse file order and rebuilt the entire packet serially in a separate fresh directory. The source, object and individual report bytes agree in every case. The allowed axioms are `propext`, `Classical.choice`, `Quot.sound`.

[Audit.lean.in](Audit.lean.in) checks the original Tower signature, integer four-divisibility, each cutoff and the ordered map under its original Late condition. [roster.py](roster.py) checks the estimate and data counts. No new estimate or data field is eliminated here. The inherited counts are 24 and 25 estimates, 68 and 64 averaged data fields or 69 and 65 direct data fields, respectively.

The first signature check omitted `noncomputable` on the example that constructs a tower. After adding the modifier, the check resumed at the signature test with all 81 individual and joint reports verified again. The proof sources and objects are unchanged.

## Proof dependencies

[replay.py](replay.py) uses the repository empty-kernel checker and the selector from @chidafenxiaogui-alt in #2302. Six groups test the geometric induction, transport, integer theorem, spin and trajectory formulas, density and mismatch, and ordered applications. The integer proof must reach the original plaquette admission, subdivision, four-copy and physical index theorems. It excludes the downstream charge, matching and final existence assumptions. The rows overlap.

| Group | Constants in proof closure |
| --- | ---: |
| `all levels` | 25,759 |
| `transport` | 44,991 |
| `integer` | 45,843 |
| `trace` | 45,869 |
| `original units` | 50,279 |
| `ordered` | 51,228 |
| All 81 roots with literal support | 51,271 |

The empty-kernel check accepted all 81 roots. The last line of the [log](VERIFIED.txt) records the result of the separate serial run.

## Evidence digests

The joint import and signature logs are generated in the first verification directory.

```text
552f86227444a4b6831acca7b01ec2f11a128f0a1293af9b7c66534c9f78824a  MODULES.sha256
aa9133c084c9c02a5df2a00e0d92c79e8be9ab59c23836006f020dc66e24a85a  axioms.json
afe7b2a6e54cc7877a36a3a535fa8c0fc5609f3285b21be31e3680dd7ca7d335  VERIFIED.txt
b94f62ad9b1637694844727b702d035bb536e2e18582f74ce121025ac98a5552  Joint.log
c6b726491c117c544bf91cb0fbfa3b2b01c0a1dc939dcd9a178f6f93557e212d  Scope.log
```
