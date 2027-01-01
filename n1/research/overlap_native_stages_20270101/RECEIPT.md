# NativeStages verification

[Release base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/56d1334dec17fdbd59be8fca558cd1b53743c954) `56d1334dec17fdbd59be8fca558cd1b53743c954` contains the reviewed [#2843](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2843) at `a03abb636c84fcf8ceed1bdd8a3eab8c507500a7` with package tree `ce278a50764430d64a54ec925449e5268900eb58`. Platform Linux x86-64, Lean 4.19.0, commit `6caaee842e94`.

| Reused project inputs | Modules | Evidence |
| --- | ---: | --- |
| Inputs of NativeWindow | 4,869 | [NativeWindow receipt](../overlap_native_window_20270101/RECEIPT.md) |
| NativeWindow | 26 | [MODULES.sha256](../overlap_native_window_20270101/MODULES.sha256) `b1daacda665b5eafaaa0a7e7f4120a982736ce8a123f4d741569502302f7b896` |
| IndexRoot from #2823 | 3 | [INDEX.sha256](../overlap_level_flow_20270101/INDEX.sha256) `d636ae52522aa0721fe4f513a55a098aa41ccb343a52f266d9370eee99e13a43` |

All 4,898 external project modules were checked against the upstream inventories. The first pass used [verify.py](verify.py) with a local resume step for 26 modules already compiled in a clean directory. We compared their sources byte for byte and checked the resolved inputs before reuse. The three additions and all earlier modules were compiled with `-j1 --trust=0 -DwarningAsError=true` per process. The driver compared all 62 named theorem reports with those of a joint import and compiled [the consumer examples](Audit.lean.in). [repeat.py](repeat.py) rebuilt every new module serially, starting from a separate empty directory and visiting files in reverse order subject to imports. The individual sources, objects and axiom reports agree byte for byte. The recorded runs are author-side. During development the consumer lacked a namespace import. After correcting it we also added three files separating the tests from the other fields. The first audit treated the generated measure instance `LatticeGap.Final._proof_7` shared by `Existence` as an invocation of `Final`. Inspection showed that the helper returns `MeasureTheory.Measure.instOuterMeasureClass`. The checker now tests that target by exact name, keeping the prefix checks for the gap theorem and final implication. The old roster also classified `turn` as an estimate. We corrected the classification to match #2823. The revised audit used the identical 29 compiled modules, joint reports and inspected declarations. The log identifies the two stages.

[replay.py](replay.py) uses the repository checker and the selector of @chidafenxiaogui-alt from #2302. It checks dependencies and sends the union of theorem closures to an empty kernel. All 62 roots passed. The only axioms were `propext`, `Classical.choice` and `Quot.sound`.

| Group | Constants | Dependency check |
| --- | ---: | --- |
| Tests in isolation | 32,185 | Both directions use the original entrywise contact and matrix tests. No massless identity, comparison of masses or input record. |
| Transport below one cap | 44,948 | Both branches use the slowdown proof and the pullback of the other inputs before the character is calculated. |
| Period and cutoff | 42,910 | Ordinary and magnetic words, calibration, charged readings and observations. |
| Full programmes | 45,155 | Restrict and reconstruct both branches with either kind of scalar. No character derivation, conversion from averaged to direct, or final application. |
| Construction | 85,164 | Four existence results use the finite index theorem. They avoid the gap implication, final target and applications. |
| Four applications | 98,841 | Four paths through IndexRoot and the conditional gap theorem, separate from the new existence proofs. |
| Union | 98,910 | All named declarations, with shared constants counted once. |

## Conditions before and after

The [comparison](roster.py) checks all four #2823 applications against their replacements and then compares the four new existence statements with those replacements up to the target. Its lists agree with the IndexRoot classification. The exact-zero branch keeps **23 → 23** estimates, the general branch **24 → 24**. The data counts stay **69/65** for the averaged input and **70/66** for the direct input, in that order. The exterior test `turn` is a condition on the data, still required on the same ordered map at zero mass. Only the onset of reflection and the appropriate contact tests changes. The equivalences of attainable observations do not discard a physical hypothesis.

## Evidence digests

[VERIFIED.txt](VERIFIED.txt) combines the build and joint-check part of the assembly log and the successful audit log with the final serial comparison. Joint.log and Scope.log are files in the first verification directory. See [reproduction](README.md#reproduction).

```text
ca3fd71e6aee9af85c09d515139a3207372cc0d78dab5902fe513c7bbab04b42  MODULES.sha256
5721a2fb7aaf8108f36c1227362a8f8183f4cd1ce60eaab862a4f8493ed00581  axioms.json
a9049cdebde63f486f619949dd130c27526d1bba2612e0392347c799b9004a66  VERIFIED.txt
b7cf60ab64773359d43a3fa72d93732d06230f429cc49dcc7028b5097625aa1f  Joint.log
825e9b73c928fbe2172a2a8c61d90769017f6bb123d16654aa21a20ac27af1d5  Scope.log
```
