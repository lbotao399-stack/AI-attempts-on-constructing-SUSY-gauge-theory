# Proof routes after the 32 simultaneous substitutions

The original public existence, combined acceptance and OPE declarations reach all seven original estimates. After simultaneous substitution each of these three public declarations reaches six original names and their six replacement bodies. The recovered axial elimination and the recovered numerator use the stronger exterior-weighted elimination. Its proof reaches the factorization for arbitrary distinct charged-face tests directly. This removes the homogeneous `charged_integral` wrapper from all 19 public proof graphs. [Declaration paths](joint32_dependency_routes.json) · [Axial factorization](OctoberAxialHaar.lean) · [Numerator](OctoberTreeHaarInputs.lean)

| Original declaration | Public roots reaching original before substitution | Public roots reaching original after substitution | Public roots reaching replacement after substitution | Shortest substituted path from joint existence to original, in edges |
|---|---:|---:|---:|---:|
| `YM.Next.Rank.integral_budget` | 12 | 12 | 12 | 9 |
| `YM.Next.Rank.Axial.charged_integral` | 12 | 0 | 0 | — |
| `YM.Next.Rank.Axial.elimination` | 12 | 11 | 11 | 11 |
| `YM.Next.Rank.numerator` | 12 | 12 | 12 | 19 |
| `YM.Next.Rank.vacuum_bound` | 12 | 12 | 12 | 16 |
| `YM.Next.Rank.determinant` | 12 | 12 | 12 | 16 |
| `YM.Holder.finite_lip` | 12 | 12 | 12 | 19 |

Twelve public roots reach `OctoberRecovery.Axial.weighted_elimination` while avoiding both original and recovered `elimination` declarations. The joint existence witness takes 22 edges and passes through `Rank.numerator_chord`. The same twelve roots reach `OctoberRecovery.Axial.charged_product` while avoiding both `charged_integral` declarations. The shortest such joint existence witness has 14 edges and passes through `FullVolume.ceiling` and the recovered axial elimination. The corresponding shortest lengths are 21 and 13 for combined acceptance, and 22 and 14 for OPE.

The additional root losing the original `elimination` is `YM.SharpGram.habitat`. For these seven specific replacement names every path from a public root to a replacement passes through its original declaration. The fresh kernel validates all 32 designated replacements, including the homogeneous charged integral when checked as a target itself. [Kernel replay](OctoberJoint32Replay.lean)

The native object reader inspected 9,546 module files containing 251,530 distinct project declarations. The first records gave 3,104,883 project references. Among 497 repeated declaration names, seven had different projected dependency sets. For every presence, absence, and shortest-path length in the table, intersecting the dependencies of duplicate providers and taking their union gave the same answer. Exact Lean names in 66 original and 84 substituted distinct witness edges were rechecked against every serializing provider. A substituted theorem retains its original type references and acquires one body reference to its replacement. The 32 ordered pairs were compared with the finished joint-kernel log. [Route checker](check_joint32_routes.py) · [Dependency reader](absolute_integral_ancestry/ReadGeode.lean)

To replay, use the submitted Lean 4.32.0 toolchain. Supply the proof packet directory, source project, committee object directory, the independently built 22-, 25-, and 32-body module directories, the native reader, and the desired JSON file. The 32-body directory contains `OctoberJoint32Replay.log`.

```sh
lean -j1 -c ReadGeode.c absolute_integral_ancestry/ReadGeode.lean
leanc -O2 -o read-geode ReadGeode.c
python3 -B check_joint32_routes.py . "$submission" "$committee" "$source22" "$source25" "$source32" "$PWD/read-geode" routes.json
```
