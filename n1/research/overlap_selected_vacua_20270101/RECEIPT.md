# SelectedVacua verification

[Release base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/bf46735512cdf9006add96e01a032e548d3d587d) `bf46735512cdf9006add96e01a032e548d3d587d` contains the reviewed [#2844](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2844) at `63ed7e5d3d5e2d86c9cbc85934a4b8aad7dbd879` with package tree `0457cbc29f185a6580b77911868ac92bf0a19dbd`. Platform Linux x86-64, Lean 4.19.0, commit `6caaee842e94`.

| Reused project inputs | Modules | Evidence |
| --- | ---: | --- |
| Inputs of NativeStages | 4,898 | [NativeStages receipt](../overlap_native_stages_20270101/RECEIPT.md) |
| NativeStages | 29 | [MODULES.sha256](../overlap_native_stages_20270101/MODULES.sha256) `ca3fd71e6aee9af85c09d515139a3207372cc0d78dab5902fe513c7bbab04b42` |

All 4,927 external project modules were checked against the upstream inventories. [verify.py](verify.py) compiled 33 new modules in an empty directory with `-j1 --trust=0 -DwarningAsError=true` per process. It compared all 57 named theorem reports with those of a joint import and compiled [the consumer examples](Audit.lean.in). [repeat.py](repeat.py) rebuilt every new module serially, starting from a separate empty directory and visiting files in reverse order subject to imports. The individual sources, objects and axiom reports agree byte for byte. The recorded runs are author-side.

[replay.py](replay.py) uses the repository checker and the selector of @chidafenxiaogui-alt from #2302. It checks dependencies and sends the union of theorem closures to an empty kernel. All 57 roots passed. The only axioms were `propext`, `Classical.choice` and `Quot.sound`.

| Group | Constants | Dependency check |
| --- | ---: | --- |
| Measurable recurrence | 28,764 | The crossing, exclusion and common set lemmas. Independent of the construction and the pressure selector. |
| Coupling set | 49,078 | Original subsequences on the common set and the preserved integral floor. No stage or family assumption. |
| Specified selection | 83,962 | The measured square, ordered readout, magnetic detection, finite index, stage transport and return to the original representatives. |
| Whole families | 85,209 | Four paths from pressure to the selected programmes. No use of the weaker existence target or of a gap implication. |
| Same vacua | 35,888 | Subsequence stability, detection and the identity of the zero-mass trajectory, independent of the area proof. |
| Strict mass | 98,877 | Both exact-zero applications use the massless trajectory and the gap theorem directly. They avoid the general final target and its existence implication. |
| Rejections | 98,894 | Uses the outer-measure argument directly, without passing through the null-rejection case. |
| Union | 98,935 | All roots with shared dependencies counted once. |

## Conditions before and after

The [audit](Audit.lean.in) checks the four coverage statements against #2844. It compares every binder domain and binder kind, checks the output mode and verifies that just replacing `FinalMassless` by `Final` in the two massless applications gives the two old types. It repeats the comparison of #2823 and #2844 in the same environment. The [comparison](roster.py) checks all four #2823 applications against their replacements and then compares the four new existence statements with those replacements up to the target. Its lists agree with the IndexRoot classification. The exact-zero branch keeps **23 → 23** estimates, the general branch **24 → 24**. The data counts stay **69/65** for the averaged input and **70/66** for the direct input, in that order. The exterior test `turn` is a condition on the data, still required on the same ordered map at zero mass. The separate budget result permits a positive outer measure of failures below the integral floor. Its change to the side tests is outside this comparison. No numerical change to the ledger is proposed.

## Evidence digests

[VERIFIED.txt](VERIFIED.txt) combines the first build and kernel log with the final serial comparison. Joint.log and Scope.log are files in the first verification directory. See [reproduction](README.md#reproduction).

```text
9f75b5bfc01552a694ca41601705a2a53534112dea5b4965099f4b6a65f55bee  MODULES.sha256
2b9159efe28b9e464c28a3d121cedd5392ea0aa9c12ce0859be221eba3e4b2af  axioms.json
7e1ab9aa624820bc0582ae8c0dcad61f95dca75e5359a05aae8365217e38cebe  VERIFIED.txt
e4a45982f3d28909f0a6192202ec73e3af906af5e60b39a1ab08d11bee6e775e  Joint.log
ab9c985e94579d70b61e3c6e2ab2c5cccd63659ce9a9e9ee1b7998f599017c17  Scope.log
```
