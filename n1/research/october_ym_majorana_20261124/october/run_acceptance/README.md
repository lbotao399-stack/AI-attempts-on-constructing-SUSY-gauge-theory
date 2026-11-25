# Run selection and acceptance across the 19 October roots

| Theorem reached from a root | Submitted | 22 replacements | 24 replacements |
|---|---:|---:|---:|
| `YM.Independent.constructionRun` | 8 | 9 | 9 |
| `OctoberRecovery.source_run_selection` | 0 | 11 | 11 |
| Recovered selection along a path avoiding `constructionRun` | 0 | 11 | 11 |
| `YMReview.Acceptance.accepted_of_source` | 1 | 0 | 0 |
| `OctoberRecovery.accepted_from_source_witness` | 0 | 4 | 4 |
| Recovered acceptance along a path avoiding `accepted_of_source` | 0 | 4 | 4 |

The 19 roots consist of 17 submitted headlines and two committee theorems. In the submitted graph, only `YMReview.Acceptance.combined_acceptance` calls `accepted_of_source`. After the 22 replacements, nine roots still reach `constructionRun` and independently reach the recovered selection. Two further roots, `YangMills.constructed` and `YM.Nonperturbative.existence`, reach the recovered selection alone. The four readers of the recovered acceptance are `YangMills.jointExistence`, `YangMills.su2Theory`, `YMReview.Acceptance.combined_acceptance` and `YMReview.OPE.constructed`. Replacing the remaining selection body therefore affects nine roots. Replacing the remaining acceptance body affects zero. [Per-root paths](receipt.json)

For example, the 22-replacement graph contains both paths

```text
YangMills.jointExistence → OctoberRecovery.joint → OctoberRecovery.public_with_contacts
  → YM.Independent.fundedRun → YM.Independent.constructionRun

YangMills.jointExistence → OctoberRecovery.joint → OctoberRecovery.public_with_contacts
  → OctoberRecovery.from_construction_run → OctoberRecovery.source_run_selection
```

The check begins at `OctoberJointStationaryReplay` and follows serialized module imports to 9,537 project, committee and recovery objects. Lean's toolchain and pinned library packages form the same boundary as in the joint kernel replay. The header scan links modules sharing a declaration-name hash before taking the reverse import closure. A hash collision can only enlarge this set. The two substituted graphs use 107 pertinent modules. Among their 3,914 distinct declaration names, three occur twice. Each copy has the same target-relevant references in its type and its full declaration. [Object audit](audit.py) · [Joint source build and 22-body kernel replay](../source_object_comparison.md)

The Lean reader uses the kernel replay's dependency fold, including types, opaque bodies, projection heads, inductives and recursor rules. For a substituted theorem the graph keeps its original type and records the recovered proof as its body. Both added theorem types agree under Lean's expression equality after universe parameters are aligned. Equality including binder metadata also holds for acceptance. Each recovered proof avoids its own original. The 24-replacement column records direct-object reachability. [Lean reader](ReadRoutes.lean)

## Reproduce

Run from the October packet with Python 3.11 or later and the pinned Lean 4.32.0 executable on `PATH`. Supply the built submission directory, freshly compiled committee objects and the directory produced by the source joint replay through `OctoberJointStationaryReplay`. The receipt stores all 342 presence or absence checks and 33 distinct shortest witness paths. Index zero denotes absence. [Build commands](../source_object_comparison.md#joint-kernel-replay-from-source)

```sh
python3 run_acceptance/audit.py "$SUBMISSION" "$REVIEW_OBJECTS" "$RECOVERY_OBJECTS" run-acceptance.json
cmp run-acceptance.json run_acceptance/receipt.json
```
