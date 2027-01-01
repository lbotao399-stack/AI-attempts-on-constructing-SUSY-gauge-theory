# AffineLinks verification

## Inputs

Linux x86-64, Lean 4.19.0 (commit `6caaee842e94`). Release [base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c36c96b8e8a653ca29dabfe808efec0cac66c264) `c36c96b8e8a653ca29dabfe808efec0cac66c264`. The [#2810](../overlap_split_index_20270101/) tree is `a4403c71cddbdf3f215d560534dffce7f3860f84`.

| External project modules | Count | Lock |
| --- | ---: | --- |
| Inputs of SplitIndex | 4,422 | [SplitIndex receipt](../overlap_split_index_20270101/RECEIPT.md) |
| SplitIndex | 19 | [MODULES.sha256](../overlap_split_index_20270101/MODULES.sha256) `2d10a6f8d87c0191f3ba196feefdc8e80f2fb62091130af75e1404baa774bb71` |

The 4,441 external project modules were reused after input checks.

## Checks

[verify.py](verify.py) compiled 11 modules with `-j1 --trust=0 -DwarningAsError=true` per process. It compared all 53 individual axiom reports to one joint import and checked the application signatures. [repeat.py](repeat.py) independently traversed imports in reverse file order and rebuilt the entire packet serially in a separate fresh directory. The source, object and individual report bytes agree in every case. The allowed axioms are `propext`, `Classical.choice`, `Quot.sound`.

[Audit.lean.in](Audit.lean.in) checks the third longitudinal face and the two ordered paths in a transverse face alongside the inherited signatures. [roster.py](roster.py) checks the estimate and data counts. No new estimate or data field is eliminated here. The inherited counts are 24 and 25 estimates, 68 and 64 averaged data fields or 69 and 65 direct data fields, respectively.

The first joint signature test stopped at the ambiguous name `cross`. We qualified `AffineLinks.cross` in the test only, checked the same source bytes and all individual and joint reports again, then ran the corrected signature test and kernel replay. The log identifies the resumption point.

## Proof dependencies

[replay.py](replay.py) uses the repository empty-kernel checker and the selector from @chidafenxiaogui-alt in #2302. The six checks require the normalization, endpoints, transported products and all three quantitative bounds. They exclude the downstream split, sign transport and final theorems from these local arguments. The rows overlap.

| Group | Constants in proof closure |
| --- | ---: |
| `normalization` | 25,540 |
| `endpoints` | 25,544 |
| `transport` | 25,040 |
| `edges` | 25,560 |
| `vertical` | 25,559 |
| `transverse` | 25,566 |
| All 53 roots with literal support | 25,649 |

The empty-kernel check accepted all 53 roots. The last line of the [log](VERIFIED.txt) records the result of the separate serial run.

## Evidence digests

The joint import and signature logs are generated in the first verification directory.

```text
d3ec2d709be734df66cb189d471ffa7cba726e882adc302d99881c94d6ede690  MODULES.sha256
720b2ecc0ba75582134416514d86a6f9378be8da1c46b8430f3ce33ce1772360  axioms.json
cc1918dfd7ec3d69444b104c96fb0c5fbbc81319a69e102daf70abadb1c22c4b  VERIFIED.txt
b3ae63801cfe04c1535c7a2fc178ec87b733ff900b444499533a122c70d32904  Joint.log
c6b726491c117c544bf91cb0fbfa3b2b01c0a1dc939dcd9a178f6f93557e212d  Scope.log
```
