# VisibleFlow verification

Linux x86-64, Lean 4.19.0 (commit `6caaee842e94`). Release [base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/4ec3f643f0c83b6310152b92878b442fc33a2fda) `4ec3f643f0c83b6310152b92878b442fc33a2fda`. The [#2831](../overlap_level_flow_20270101/) tree is `7711d8001416312b946aca4323ae6d7899b85fe9`.

| Reused project inputs | Modules | Evidence |
| --- | ---: | --- |
| Inputs of LevelFlow | 4,709 | [LevelFlow receipt](../overlap_level_flow_20270101/RECEIPT.md) |
| LevelFlow | 37 | [MODULES.sha256](../overlap_level_flow_20270101/MODULES.sha256) `e5f9af34605217ae6ae86ba33aeb22aace36e31d04efd9b083fdd6824cf0a510` |

This uses 4,746 pinned external modules, with no dependence on the separate LevelRoot consumer build.

[verify.py](verify.py) compiled **31 new modules** with `-j1 --trust=0 -DwarningAsError=true` per process, then compared the 136 axiom reports with the joint import and checked [the signatures](Audit.lean.in). [repeat.py](repeat.py) used another fresh directory, reverse file traversal and serial compilation. All 31 source files, objects and individual reports agree byte for byte. The empty-kernel replay accepted all 136 theorem roots. The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`.

[replay.py](replay.py) reuses the repository checker and the selector of @chidafenxiaogui-alt from #2302. It also checks the presence and absence of selected declarations in the actual proof closures.

| Group | Constants | Check |
| --- | ---: | --- |
| Retained rows | 14,747 | The column recursion, periodic action and equality of the matrices and local estimates, without the lattice chart |
| Chart | 36,462 | The Wick input, retained basis tests, representatives and unique solution, without charge selection or the index result |
| Scope example | 14,946 | Actual box symbols and the computed invertible pivot without a physical chart |
| Application | 52,243 | The exterior comparison and supported index proof without invoking final consumers |
| Combined with literal support | 52,450 | All 136 roots, with overlaps counted once |

[roster.py](roster.py) and the first part of the signature file retain the historical comparisons, with 24/25 estimates and 68/64 averaged or 69/65 direct data fields. The [current lists](../lattice_gap_open_20261230/) have **23/24 estimates**, **69/65 averaged** or **70/66 direct** data fields as in [#2831](../overlap_level_flow_20270101/RECEIPT.md#four-final-consumers). The retained sample test applies through `Checked.supply`. No estimate, data field or physical realization is removed by this packet. These checks are author-side, including the separate build.

## Evidence digests

The joint import and signature logs are generated in the first verification directory.

```text
0e6428f1c9e799b38b042deca6d8ea45b56769aa2d28c880d572c3ea50f8ad8f  MODULES.sha256
75ebf50918136346766240d970ad62fe7481d2dcc0656f97edd9499bc587fb9a  axioms.json
63b851643d084aa594cda790e84be700a9bc042f9e10bdee79d6f692c4f21353  VERIFIED.txt
840b7eb79e9461ba301d740c11d4be9035f41130f4a04ee013679270b2ec11a2  Joint.log
c6b726491c117c544bf91cb0fbfa3b2b01c0a1dc939dcd9a178f6f93557e212d  Scope.log
```
