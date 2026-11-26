# The public proof paths to the compact gauge supplier

Each original October public root reaches the submitted scalar supplier `YM.PhysicalNext.Repeat.Rain.glazing`. After the 36-body kernel replay, all three roots use its replacement `OctoberRecovery.interval_offering` in the same namespace and, through it, `OctoberRecovery.compact_offering`. The public calls specialize the compact-set result to closed real intervals. [Exact declaration paths](joint36_dependency_routes.json) · [Compact supplier](OctoberCompactOffering.lean) · [Joint kernel replay](OctoberJoint36Replay.lean)

| Public root | Submitted to glazing | After 35 to glazing | After 36 to glazing | After 36 to interval offering | After 36 to compact offering |
|---|---:|---:|---:|---:|---:|
| `YangMills.jointExistence` | 11 | 11 | 11 | 12 | 13 |
| `YMReview.Acceptance.combined_acceptance` | 11 | 10 | 10 | 11 | 12 |
| `YMReview.OPE.constructed` | 12 | 11 | 11 | 12 | 13 |

The entries are shortest lengths in edges of the compiled declaration graph. All three displayed 36-body routes share the suffix `FullVolume.rodB → Roost.Factor.worksNow → Roost.Factor.offering → Rain.glazing → interval_offering → compact_offering`. Removing `Rain.glazing` disconnects both replacements from all three roots. Removing `interval_offering` disconnects `compact_offering`. The submitted and 35-body graphs have no path from these roots to either new offering.

The checker inspected 9,551 compiled objects, 251,549 distinct project declarations and 3,105,293 first-record references. Among 497 duplicate names, seven had different sets of projected references. Taking the union and intersection across duplicate providers gave the same answers and shortest lengths for every reachability query. A second pass matched the full Lean names for 13, 15 and 17 distinct witness edges in the submitted, 35-body and 36-body graphs respectively. The 36-body transcript records 100,496 kernel-accepted declarations, 14,441 external dependencies and zero public aliases. [Checker](check_joint36_routes.py)

From the proof-packet directory with the Lean 4.32.0 native reader built as in the [35-body route audit](joint35_dependency_routes.md), the check is

```sh
python3 -B check_joint36_routes.py . "$submission" "$committee" "$joint36" "$PWD/read-geode" routes.json
```
