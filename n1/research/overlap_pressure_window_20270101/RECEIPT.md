# PressureWindow verification

[Release base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/85af54abab53d00d479fbf3de162ac8f8786f11e) `85af54abab53d00d479fbf3de162ac8f8786f11e` contains the reviewed [#2845](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2845) at `bcc882cd86675d4c53586394ffc736b1b29ddbd0` with package tree `80058349b1bd1b82b5c48cd074aa9798ed873174`. Platform Linux x86-64, Lean 4.19.0, commit `6caaee842e94`.

| Reused project inputs | Modules | Evidence |
| --- | ---: | --- |
| Inputs of SelectedVacua | 4,927 | [SelectedVacua receipt](../overlap_selected_vacua_20270101/RECEIPT.md) |
| SelectedVacua | 33 | [MODULES.sha256](../overlap_selected_vacua_20270101/MODULES.sha256) `9f75b5bfc01552a694ca41601705a2a53534112dea5b4965099f4b6a65f55bee` |

All 4,960 external project modules were checked against the upstream inventories. [verify.py](verify.py) compiled 20 new modules in an empty directory with `-j1 --trust=0 -DwarningAsError=true` per process. It compared all 52 named theorem reports with those of a joint import and compiled [the consumer examples](Audit.lean.in). [repeat.py](repeat.py) rebuilt every new module serially, starting from a separate empty directory and visiting files in reverse order subject to imports. The individual sources, objects and axiom reports agree byte for byte. The recorded runs are author-side.

[replay.py](replay.py) uses the repository checker and the selector of @chidafenxiaogui-alt from #2302. It checks dependencies and sends the union of theorem closures to an empty kernel. All 52 roots passed. The only axioms were `propext`, `Classical.choice` and `Quot.sound`.

| Group | Constants | Dependency check |
| --- | ---: | --- |
| Common pressure weight | 42,069 | Both conversions, the sign rescaling and the slow diagonal. No use of the twist comparison. |
| Unweighted areas | 42,095 | The sublevel characterization and the original sign, independent of the twist bound. |
| Original comparison | 47,652 | The uniform additive comparison and the magnetic exponential moment on the same disk. |
| Trajectory extension | 35,875 | Both axes, agreement off the grid and stability under thinning. No pressure test. |
| Exact area | 43,273 | Measurable union, extension and the almost-everywhere conclusion before the gap theorem. |
| Four families | 85,284 | Both stages, common extractions, the magnetic signal and the finite index. No gap conclusion or reliance on the weaker existence theorem. |
| Almost everywhere | 98,959 | Four applications to the original target using the same witnesses and the conditional gap theorem. |
| Union | 99,023 | All roots with shared dependencies counted once. |

## Conditions before and after

The [type audit](Audit.lean.in) compares all four interval statements to #2845, replacing exactly `PressureWindow.FullPressure` by `PressureRatio.PressureFive` for the input comparison. It checks the output mode and the four applications to `LatticeGap.FinalAE` and repeats the #2845 comparisons. The [roster](roster.py) checks the earlier input lists against IndexRoot. The estimate counts remain **23 → 23** for the massless branches and **24 → 24** for general masses. The averaged data counts remain **69/65** and the direct ones **70/66**, including `turn`. The strengthened comparison is one analytical requirement in place of the previous comparison, with the same sign witness. This upgrade strengthens the input and the conclusion together. It does not discharge an existing physical estimate and makes no change to the common lists.

## Evidence digests

[VERIFIED.txt](VERIFIED.txt) combines the first build and kernel log with the final serial comparison. Joint.log and Scope.log are files in the first verification directory. See [reproduction](README.md#reproduction).

```text
b0bfff4b23118b16c1df2ec8a7d2c1efc3e4f29edef97b3ae9a714a01baccdf2  MODULES.sha256
4fd36615ad4411bd7fc42e326b3139f09cc37c8228914dbd24495ad3b6331586  axioms.json
572959a2e9156aad9cf87b955801bd4240f6d6d9506bd574e033ac881aec0427  VERIFIED.txt
f1919b71adda74b281c899254add8d57105a97a1b691eb7e75e0e5787c640af4  Joint.log
5b23f19624365289b03870973014fdfce6fbf7859af1e0f1e59188f3cad33190  Scope.log
```
