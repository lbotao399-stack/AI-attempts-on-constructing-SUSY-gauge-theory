# FittedMoments verification

## Inputs

Linux x86-64, Lean 4.19.0 (commit `6caaee842e94`). Work began on `f901250bff746cd629f90c0b21d69abad4bc5ce5`. The #2798 prerequisite was then integrated on main. The verified source set includes its exact tree. The branch was fast-forwarded from `078b499f5cfc57113e11782b6823b91c3411a3b2` to [`cc1709d6997cf0c64171e01cd6f258a10b9429eb`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/cc1709d6997cf0c64171e01cd6f258a10b9429eb) with no changes to those inputs.

| External project modules | Count | Lock |
| --- | ---: | --- |
| Through OrderedIndex, including the finite extension | 4,387 | [Prior receipt](../overlap_ordered_index_20270101/RECEIPT.md) and [OrderedIndex object list](../overlap_ordered_index_20270101/MODULES.sha256) |
| Additional sea and word modules | 456 | [SEA.tsv](../overlap_odd_vacuum_20270101/SEA.tsv) `89a53f8e001861443fff935159dc744b4e9d7fc88c3ef369f2bf202535751379` |
| OddVacuum | 41 | [MODULES.sha256](../overlap_odd_vacuum_20270101/MODULES.sha256) `26405b5148f80a5e152bb3ebe1c5ccb26d04106bd5f3f834befcc5a2ef988862` |

The [OddVacuum tree](../overlap_odd_vacuum_20270101/) is `9e6ca2aa9d3cbb8089e9cc844dbfc20c390f0710` at #2798 head `77e65b5ae6670f2ab46353fe150b7f5aac975ec9`, merge `6bb0378f910b076b50ba31d8bb9957f2d2378ca4` and the branch base. The 4,884 external modules were reused after checking sources and objects.

## Two compilations and a proof replay

[verify.py](verify.py) compiled 35 new modules with `-j1 --trust=0 -DwarningAsError=true`, checked the 119 individual reports against one joint import and ran the interface tests. [repeat.py](repeat.py) independently traversed imports in reverse file order and compiled serially into a fresh directory. The first invocation of that driver stopped at its input count before compiling any module. Its expected 4,843 omitted the 41 inputs of #2798. I corrected the count to 4,884 after checking the new lock. All 35 triples of source, object and declaration log then matched byte for byte. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Audit.lean.in](Audit.lean.in) checks the consumer types. [roster.py](roster.py) compares the inherited exact and residual interfaces. The signed-test substitution was introduced in #2789. This packet supplies conditional tests for that slot, leaving 24 and 25 estimates, 68 and 64 averaged data fields or 69 and 65 direct data fields, respectively.

## Proof dependencies

[replay.py](replay.py) uses the repository empty-kernel checker and the selector from @chidafenxiaogui-alt in #2302. Each group has its own dependency checks. The rows overlap.

| Group | Constants in proof closure |
| --- | ---: |
| `finite` | 50,756 |
| `cutoff` | 50,838 |
| `probability` | 47,819 |
| `spacing` | 48,044 |
| `cofinal` | 51,877 |
| `reference` | 48,050 |
| `charge` | 51,955 |
| `leakage` | 51,947 |
| All 119 roots with literal support | 52,051 |

The empty-kernel check accepted all 119 roots. The last line of the [log](VERIFIED.txt) records the result of the separate serial run.

## Evidence digests

The joint import and signature logs are generated in the first verification directory.

```text
15ab4d8fccee33a00915d5178eb354b9fd4ecc6373bfae27c9d5eda0fefbb57a  MODULES.sha256
5ae587ca3e950ff462cb350f6a900a2955525c8c13a3a790b5b984051e13883c  axioms.json
24130f5293a73cf21a2064703790f8c9fe6915f3537d0b8680134adac9d982f2  VERIFIED.txt
75570297ab1c48af56b80dbc45a1dc156e9757e64a8ce3b1abc94d86c4821aaa  Joint.log
c6b726491c117c544bf91cb0fbfa3b2b01c0a1dc939dcd9a178f6f93557e212d  Scope.log
```
