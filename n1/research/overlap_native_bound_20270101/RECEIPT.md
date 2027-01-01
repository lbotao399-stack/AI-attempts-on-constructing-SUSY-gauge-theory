# NativeBound verification

[Release base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2504d3b983630ae4fed0f682b6d75be4c38ab7bc) `2504d3b983630ae4fed0f682b6d75be4c38ab7bc` contains the reviewed [#2838](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2838) at `4ba2d9386afcabd71c3ca9c014fc6645c9ade350` with package tree `ffd713fe93141c79a7523458c79fe8b078c40419`. The verification base was `1e8af9ecc8642948fbc10b0b31e0eaa212dffd87`. The delta to release consists of #2839 and the generated research index, both outside the proof inputs. Platform Linux x86-64, Lean 4.19.0, commit `6caaee842e94`.

| Reused project inputs | Modules | Evidence |
| --- | ---: | --- |
| Inputs of NativeFlow | 4,777 | [NativeFlow receipt](../overlap_native_flow_20270101/RECEIPT.md) |
| NativeFlow | 28 | [MODULES.sha256](../overlap_native_flow_20270101/MODULES.sha256) `86fce0c5601798cbdd5d0be2a8cbcc8255fcc3d90c42aa76c85d579c3f6c689e` |

All 4,805 external project modules were checked against the upstream inventories. [verify.py](verify.py) compiled 33 new modules in an empty directory with `-j1 --trust=0 -DwarningAsError=true` per process. It compared all 101 named theorem reports with those of a joint import and compiled [the consumer examples](Audit.lean.in). [repeat.py](repeat.py) rebuilt every new module serially, starting from a separate empty directory and visiting files in reverse order subject to imports. The individual sources, objects and axiom reports agree byte for byte. The recorded runs are author-side.

[replay.py](replay.py) uses the repository checker and the selector of @chidafenxiaogui-alt from #2302. It checks dependencies and sends the union of theorem closures to an empty kernel. All 101 roots passed. The only axioms were `propext`, `Classical.choice` and `Quot.sound`.

| Group | Constants | Dependency check |
| --- | ---: | --- |
| Coefficient bound | 35,661 | From the local five-sector inverse, starting block sum, finite solve and actual word price. No physical turn or final existence theorem. |
| Schedule | 36,083 | Logarithmic width, late plateau factor, stencil cost, grading and basis tests. |
| Map | 38,069 | Active prices, bare extension, exact smearing, initial scalar and exterior test, before the supported index or charge deduction. |
| Inactive cells | 35,265 | Agreement on full filtrations, correlation transfer and the trajectory counterexample. No schedule or full map construction in this group. |
| Charge | 52,597 | Native rotation, the exterior test and the supported index theorem on the specified fields. |
| Union | 53,070 | All proof roots, counting overlapping dependencies once. |

## Conditions before and after

The historical [roster.py](roster.py) check in [the log](VERIFIED.txt) tracks the older 24/25 list. The [current four lists](../overlap_level_flow_20270101/RECEIPT.md#four-final-consumers) have **23/24** estimates and **69/65** averaged or **70/66** direct data fields. We compared the IndexRoot and LatticeOpen source directories with [the earlier joint check](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/4ec3f643f0c83b6310152b92878b442fc33a2fda). No Lean source in either changed. The present signature tests apply the new map construction, charge implication and limit equivalence at their actual types. This package leaves all four lists unchanged. The data needed to apply the construction, including the physical choice of the map, are external.

## Evidence digests

[VERIFIED.txt](VERIFIED.txt) combines the first build and kernel log with the final serial comparison. Joint.log and Scope.log are files in the first verification directory. See [reproduction](README.md#reproduction).

```text
06765d0cb5e446bf0c9b2131d7c5658b2f95c8b105d760c6e14d7957af65362b  MODULES.sha256
5f62181f649d5492bcfbc3d6b173840c3bd09da9ee45a308f752c5b9931cbc3c  axioms.json
6ca4d3fc6d7edca71abf2b66d2e6e895f5dcd30307f47c8bd2e8d22af512d44d  VERIFIED.txt
b23251c29ef41b23260ed290cfd4b877657522afcc4bcdb572885763af0275f4  Joint.log
c6b726491c117c544bf91cb0fbfa3b2b01c0a1dc939dcd9a178f6f93557e212d  Scope.log
```
