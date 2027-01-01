# SignedPressure verification

[Release base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/99add2fe70cc9f824a4bd40660829f4126097e05) `99add2fe70cc9f824a4bd40660829f4126097e05` contains the reviewed [#2847](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2847) at `0da0cc9277de85229e50b2e967b66a9eabc7bc62` with package tree `cc3bd8e2b1d8175d98b1be1c935cd381a0b3163d`. Platform Linux x86-64, Lean 4.19.0, commit `6caaee842e94`.

| Reused project inputs | Modules | Evidence |
| --- | ---: | --- |
| Inputs of PressureWindow | 4,960 | [PressureWindow receipt](../overlap_pressure_window_20270101/RECEIPT.md) |
| PressureWindow | 20 | [MODULES.sha256](../overlap_pressure_window_20270101/MODULES.sha256) `b0bfff4b23118b16c1df2ec8a7d2c1efc3e4f29edef97b3ae9a714a01baccdf2` |

All 4,980 external project modules were checked against the upstream inventories. [verify.py](verify.py) compiled 23 new modules in an empty directory with `-j1 --trust=0 -DwarningAsError=true` per process. It compared all 52 named theorem reports with those of a joint import and compiled [the consumer examples](Audit.lean.in). [repeat.py](repeat.py) rebuilt every new module serially, starting from a separate empty directory and visiting files in reverse order subject to imports. The individual sources, objects and axiom reports agree byte for byte. The recorded runs are author-side.

[replay.py](replay.py) uses the repository checker and the selector of @chidafenxiaogui-alt from #2302. It checks dependencies and sends the union of theorem closures to an empty kernel. All 52 roots passed. The only axioms were `propext`, `Classical.choice` and `Quot.sound`.

| Group | Constants | Dependency check |
| --- | ---: | --- |
| Negative part before selection | 48,994 | The shifted history and original preparation. No signed mean, full floor, energy selection, sector signal or gap. |
| Joint point from signed integral | 47,184 | Uses only the magnetic exponential moment and the bound on the signed integral, independently of the earlier comparison and negative part. |
| Signed input to interval test | 49,070 | The joint witness, negative part, absolute value, positive sublevels and shared sign weight. No twist, A moment or old comparison argument. |
| Interval test to signed mean | 47,323 | Uses the A moment and the full area. No reliance on the proof of the negative part. |
| Four families | 85,374 | Original extraction, magnetic signal and index, before the gap conclusion. |
| Almost everywhere | 99,049 | Four applications to the original almost-everywhere target. |
| Union | 99,094 | All roots with common dependencies counted once. |

## Conditions before and after

The [type audit](Audit.lean.in) compares all four statements with #2847, substituting exactly `PressureWindow.FullPressure` for `SignedPressure.Source` in the input comparison. It checks the four applications to `LatticeGap.FinalAE` and repeats the earlier comparisons with #2845 and #2844. The [roster](roster.py) keeps the original pinned inventories. Counts are **23 → 23** for the massless branches and **24 → 24** for general masses. The averaged data counts stay **69/65** and the direct ones **70/66**, including `turn`. Size, the P lower witness and matching are unchanged. The signed integral and the exponential sign condition are the two new tests. In particular the signed integral test remains an independent physical input for going beyond the positive floor. The negative-part conclusion under the earlier five estimates makes no use of this input. No score or common list is changed.

## Evidence digests

[VERIFIED.txt](VERIFIED.txt) combines the first build and kernel log with the final serial comparison. Joint.log and Scope.log are files in the first verification directory. See [reproduction](README.md#reproduction).

```text
41a72fa18000d45cd534bcbb90255f1bf1848e8e9a2edd747f4f5dc3660ade94  MODULES.sha256
4bd8b5050319d6cb49b42af983c57dd7adb831790a2f16c564cb538a6a26d03e  axioms.json
62d1f9424c5c93ced38d4cbe1d843efb92d244b07dbffd07e2ef9c3d98b2d3e1  VERIFIED.txt
e6519437076828e9fcfb23492e5dc3cbc3af7ead4c6c95793cb8eb347ac51773  Joint.log
ee3d07076cb7d26315fcb8b2367208de4a7b164624e24f131b5c0d99feb169ab  Scope.log
```
