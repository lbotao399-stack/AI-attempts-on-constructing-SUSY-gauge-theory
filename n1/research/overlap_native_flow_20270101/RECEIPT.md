# NativeFlow verification

Linux x86-64, Lean 4.19.0 (commit `6caaee842e94`). Release [base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/088ac9ced708af2e64db12bfa5920f38d3596003) `088ac9ced708af2e64db12bfa5920f38d3596003`. The [#2833](../overlap_visible_flow_20270101/) tree is `c89f4a873a84832606071ec278b8094e526233fc`.

| Reused project inputs | Modules | Evidence |
| --- | ---: | --- |
| Inputs of VisibleFlow | 4,746 | [VisibleFlow receipt](../overlap_visible_flow_20270101/RECEIPT.md) |
| VisibleFlow | 31 | [MODULES.sha256](../overlap_visible_flow_20270101/MODULES.sha256) `0e6428f1c9e799b38b042deca6d8ea45b56769aa2d28c880d572c3ea50f8ad8f` |

We verified against 2da5c1c51cb4f81e8c350528488136a45413349e and checked the delta to the release base. It contains a generated index and two independent research directories outside the inputs. The 4,777 external modules are pinned. No LevelRoot consumer build is needed.

[verify.py](verify.py) checks all **28 new modules** with `-j1 --trust=0 -DwarningAsError=true` per process. The local run first needed the published VisibleFlow manifest alongside the upstream objects. A missing axiom query for `NativeFlow.commute` then stopped the individual checks. After adding it we retained 21 identical inputs from that pass with their corresponding objects and rechecked their reports. We compiled the changed file and the remaining modules, matched all 107 reports against a joint import and checked [the signatures](Audit.lean.in). [repeat.py](repeat.py) compiled all 28 from source serially in a second empty directory in reverse file traversal order. Sources, objects and individual reports agree byte for byte.

[replay.py](replay.py) uses the repository checker and the selector of @chidafenxiaogui-alt from #2302. It tests for required and forbidden dependencies in each proof closure before replaying the combined declarations from an empty kernel. All 107 roots passed. Axioms are limited to `propext`, `Classical.choice` and `Quot.sound`.

| Group | Constants | Check |
| --- | ---: | --- |
| Reference | 36,387 | Common ordered prefix and actual spacings, without rotation hypotheses or final consumers |
| Measurement | 39,050 | Stencil evaluation, actual smear, ordering, correlation and the placement factor |
| Native tests | 36,937 | Retained samples, raw grading, reference comparison and kernel stability, before the supported index theorem |
| Application | 52,477 | Exterior comparison and supported index on the very same map |
| Union | 52,611 | All roots, counting overlaps once |

[roster.py](roster.py) checks a historical comparison in the first part of [Audit.lean.in](Audit.lean.in) with 24/25 estimates and 68/64 averaged or 69/65 direct data fields. The [current lists](../lattice_gap_open_20261230/) retain **23/24 estimates**, **69/65 averaged** or **70/66 direct** data fields as in [#2831](../overlap_level_flow_20270101/RECEIPT.md#four-final-consumers). The final examples check `Fixed.exterior` and `Fixed.charge` at the consumer types. No new physical estimate or data field is discharged. All builds here are author-side.

## Evidence digests

The first verification directory contains the joint import and signature logs. [VERIFIED.txt](VERIFIED.txt) combines its input and audit summaries with the serial build log. This omits interleaved progress lines from the concurrent first pass.

```text
86fce0c5601798cbdd5d0be2a8cbcc8255fcc3d90c42aa76c85d579c3f6c689e  MODULES.sha256
1b1a1ce8e02fdda1d6efc183b805ed33fed57e8fe420f73c4be45073ce2170ed  axioms.json
b6af8403cc2c3506534e345cc23f9e5380c6427b493f48c03c86fa9e920932e0  VERIFIED.txt
7a64dcf63d905253251de15c822686e5470f35476b3f172921c6e9a7db412b4b  Joint.log
c6b726491c117c544bf91cb0fbfa3b2b01c0a1dc939dcd9a178f6f93557e212d  Scope.log
```
