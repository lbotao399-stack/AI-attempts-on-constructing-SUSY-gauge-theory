# Public proof paths to the inverse shooting estimates

Each of the three public declarations reaches all three submitted inverse shooting theorems. After the 35-body substitution each also reaches all three reconstruction bodies. The entries give shortest path lengths in direct compiled project references, in the order `Contest.track`, `Contest.one`, `Rally.payable`. [Verified paths](joint35_dependency_routes.json) · [Joint kernel replay](OctoberJoint35Replay.lean)

| Public declaration | Submitted originals | Originals after 32 | Originals after 35 | Reconstructed bodies after 35 |
|---|---:|---:|---:|---:|
| `YangMills.jointExistence` | 10, 9, 11 | 11, 10, 12 | 12, 10, 12 | 13, 11, 13 |
| `YMReview.Acceptance.combined_acceptance` | 10, 9, 11 | 10, 9, 11 | 11, 9, 11 | 12, 10, 12 |
| `YMReview.OPE.constructed` | 11, 10, 12 | 11, 10, 12 | 12, 10, 12 | 13, 11, 13 |

Every public path to one of these three replacement declarations passes through its own original name. There is a second route to the stronger trial estimate `track_sharp` that avoids both `track` declarations. From `Campaign.finite_coupling_arc` it runs through the original `Contest.one`, the new `OctoberInverse.one` and `OctoberInverse.transported_residual`. Its shortest lengths from joint existence, combined acceptance and OPE are 13, 12 and 13 edges. The Picard error and convergence theorems are independently proved consequences. None of the three public roots reaches either `Rally.OctoberInverse.errors` or `Rally.OctoberInverse.picard` in any of the three graphs. [Trial uniqueness](OctoberInverseTrialUniqueness.lean) · [Picard bounds](OctoberRallyPicard.lean)

The native reader inspected 9,550 compiled modules, 251,547 distinct project declaration names and 3,105,136 first-record references. Seven of the 497 duplicate names had differing projected references. Intersecting and taking the union across duplicate providers gave identical reachability and shortest lengths for every query. Across the returned paths the reader rechecked 15, 18 and 23 distinct witness edges by exact Lean names in the three graphs. Each substituted body references its alternative while preserving its original type references. Both ordered replacement lists agree with their positive kernel logs. The 35-body kernel accepted 100,494 project declarations, 14,441 external dependencies and zero public aliases. [Checker](check_joint35_routes.py) · [Prior 32-body receipt](joint32_dependency_routes.json)

From the proof-packet directory, use the submitted Lean 4.32.0 toolchain and the built source and committee object directories.

```sh
python3 replay_october_endpoints.py "$submission" "$committee" "$joint35" --joint-35
lean -j1 -c ReadGeode.c absolute_integral_ancestry/ReadGeode.lean
leanc -O2 -o read-geode ReadGeode.c
python3 -B check_joint35_routes.py . "$submission" "$committee" "$joint35" "$PWD/read-geode" routes.json
```

For a split source build, pass `--source22 "$source22" --source25 "$source25"` to the last command. The 35-body directory supplies the three inverse modules and both positive kernel logs.
