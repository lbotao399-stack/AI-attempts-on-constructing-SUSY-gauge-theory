# AxialCurrent verification

## Source versions

Linux x86-64, Lean 4.19.0 (commit `6caaee842e94`). [Branch base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/97246a547db7e74b3f8384909f36d0b0d330b29c) `97246a547db7e74b3f8384909f36d0b0d330b29c`. The initial builds started on `0a113e94441bde4bfe695de356649a4306f8d37b`. We added the early square at `86b04e553dcb5ae3953cb22c147a966a51e0076e` and repeated both standalone source checks at this base. [#2732](../overlap_trace_spin_20270101/) has commit `9aac49d72d5ac273c452ecb59f244a8dae2d3b25` and tree `3be6f7892525e57df6c91226bc309a4f4790ec7a`. The tree is identical at merge `50fe75a2f42b25e34306b432b4029057197fb82d` and at this base. The [#2334 directory](../overlap_lattice_symmetries_20261231/) has tree `602db254897084969dd0d0a80605ca7bca184242`. See [the prior verification](../overlap_trace_spin_20270101/RECEIPT.md).

The lock covers 3,065 base project modules and 5,678 project imports. The digest of the ordered module, source hash and repository path rows is `7a0f17ed638adf643dd882d7836d1287290b5369c73926c1136eb6b62a3a1ae6`. The module and source hash rows alone give `c9ddd02cc77bfea2882d6b08775b689cc31b9b5f77de3b441c1a8123d25a55d4`. See [the build history](../overlap_fixed_words_20261231/RECEIPT.md). The verifier checks this source digest and requires the corresponding objects. The additional fifteen inputs each have an exact source and object manifest.

| Input | Modules | SHA-256 of manifest |
| --- | ---: | --- |
| [#2368](../overlap_energy_selection_20261231/MODULES.sha256) | 53 | `c34d0cd23179c3c78be3be47e6e2ef760766305e82066435c1826e9c169272a5` |
| [#2414](../overlap_charge_square_20261231/MODULES.sha256) | 22 | `e5d6c73b39dff4eeff492fea88351f04e8f6a8937f5c72da6b00f6e8c934268e` |
| [#2463](../overlap_fixed_words_20261231/MODULES.sha256) | 47 | `d9775b55c21feb4a0365e807deb4ab6dc4423563b334dc64f7de32f738f866fb` |
| [#2510](../overlap_periodic_tests_20261231/MODULES.sha256) | 23 | `22bc168269186993a256d6b7184efcb6af4d66aeb28cafbcb411bde43696d948` |
| [#2528](../overlap_magnetic_vacuum_20261231/MODULES.sha256) | 31 | `ca3131d7639c679d9e402fb1d091f787176daea3433a66dc93c88f5654028486` |
| [#2545](../overlap_first_period_20261231/MODULES.sha256) | 20 | `760378c6e96f57591c11dee68bd21f5d092f92c354e4e034dbc2d3c62b36dd76` |
| [#2558](../overlap_real_slopes_20261231/MODULES.sha256) | 31 | `56e7b239f4eac7785bd0d04b4a85c9ff681a78df5b9d99108f9a8532f03947d4` |
| [#2591](../overlap_trial_shift_20261231/MODULES.sha256) | 41 | `499a0eac072a2194d9709c776d45c9ce6f1986df3ae2ad28e75bf6eea7d4e9ae` |
| [#2620](../overlap_vacuum_share_20261231/MODULES.sha256) | 32 | `b68d6f21433fa434a3443c0336a96283f8791e10ffe916293bbe6beb27e37d3c` |
| [#2651](../overlap_pressure_ratio_20261231/MODULES.sha256) | 36 | `6d98ad7a91d632918c489a322589306b5220cfbd5c22823354aeb25ecd427d2f` |
| [#2673](../overlap_sparse_running_20261231/MODULES.sha256) | 45 | `2e33db2cf8cdc263585313e59d4c022a4e69cd2746472c71700ddde7a1a36c92` |
| [#2691](../overlap_charged_wave_20261231/MODULES.sha256) | 42 | `2942472767ec8ff7acee76e251fadf74d32a3ed1e5d2e32409ecfc78194a9b8b` |
| [#2718](../overlap_mass_scalar_20270101/MODULES.sha256) | 25 | `d49684087b74c146df08dff423a29f7781b651b5db1d3b0dff2da90bdc891202` |
| [#2732](../overlap_trace_spin_20270101/MODULES.sha256) | 23 | `d436c38e365553971a89479cc47358a7b479026aa94d13db794cadcfd0e940b3` |
| [#2334](../overlap_lattice_symmetries_20261231/MODULES.sha256) | 17 | `cf3827ef9d9c3c4c98ebadc89f163cd5b20d3e5e2be79a8cc6a8483ac4d87165` |

There are 3,686 inherited project modules in total. The other 133 come from the [original fitted trajectory](../mass_gap_u03_actual_overlap_fitted_trajectory_20261229/) and [its local trial proof](../lattice_gap_fitted_coupling_20261230/). The latter includes @chidafenxiaogui-alt's [#2119](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2119) at `f2d69305ee07b126b2d09715b9dfd135f26ecd6e`, adopted in [#2122](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2122). [TRIAL.tsv](../overlap_trial_shift_20261231/TRIAL.tsv) has digest `4e5ce44a50afa70b593da7363fe9fec13b2ee1904aa52aab99c5c19673ad5463`.

The standalone source checks were `python3 -I -B ../overlap_fixed_words_20261231/upstream.py` and `python3 -I -B ../overlap_trial_shift_20261231/trial.py`. The latter verified all 133 additional sources and 185 project imports. The packet verifier checks those sources again with their objects and the fifteen preceding source and object manifests.

## Verification

The [reproduction commands](README.md#reproduction) use [verify.py](verify.py) for the first build and [repeat.py](repeat.py) in a separate directory with serial compilation in reverse topological traversal of the entry list. Both use `-j1 --trust=0 -DwarningAsError=true` and reuse the locked external modules. The commands give a full clean reproduction from the final sources.

The first version passed both clean builds and an empty-kernel replay (31 modules, 88 roots, 95,584 constants). The [discussion of #2737](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2737#issuecomment-8261853707) motivated a stronger statement. The final version separates the operator square from the frame and chirality in [Before](AxialCurrent/Before.lean) and [Early](AxialCurrent/Early.lean), with the latter used directly in [Restore](AxialCurrent/Restore.lean). To avoid duplicate work, each run retained its own 24 unchanged modules only where source bytes and the entire local import chain were unchanged. We compiled `Before`, `Early`, `Recovery`, `Restore`, `Previous`, `Programme`, `Existence` and `Final` in both directories, with at most two workers in the first and one in the second. The first dependency audit of `early` found an unused proof inside `LatticeOpen.small` which depended on `Frame.Free3` through `Recon.scalarStep`. We changed that call to use the individual proofs. Each build then reused its own 26 unchanged modules and recompiled `Early`, `Restore`, `Previous`, `Programme`, `Existence` and `Final`. Entries marked `new` in the log were compiled in this last pass. The 32 source, object and individual report triples agree byte for byte across the two builds. We regenerated the joint import and the signature audit. All 90 reports agree with their individual counterparts. Only `propext`, `Classical.choice` and `Quot.sound` occur.

[Audit.lean.in](Audit.lean.in) checks the two retained projections of `TraceSpin.ThreeT` and the exact energy, coefficient, level and selection quantifiers in both versions. It checks the `LatticeFacts` argument of `twoMultiplet` and then removes only this derived argument when comparing the programmes, names and limit witnesses. All other data projections and all four pairs of construction and gap consumers are compared. [roster.py](roster.py) verifies the reports, including each list of leaves and data fields.

## Proof dependencies

[replay.py](replay.py) uses the repository's empty-kernel checker and the #2302 selector by @chidafenxiaogui-alt. The algebra, transport, highest component, measurement, clover columns and recovery have separate checks. The first four exclude both `TraceSpin.ThreeT` and `MassScalar.LocalT`. Two further checks cover the new early entry and the one for the previous list. Both must reach the rotation comparison argument, the mixed identity and the square without the full frame, its variation convergence or the two-equation record. The measurement must reach the high test without using the full block equivalence. The column proof must reach the original lattice dimension and rotation theorems independently of recovery. Recovery must reach the frame, rotation, separation, algebra and nonvanishing steps without using the old axial variation, its trace consequence, the complete set of current variations or the final construction. Each of the four gap proofs must reach all three restorations and the original completion, without accepting the previous data records. Counts include transitive dependencies of types and proofs and overlap between groups.

| Group | Constants in proof closure |
| --- | ---: |
| `algebra` | 54,960 |
| `early` | 63,336 |
| `previous` | 63,347 |
| `transport` | 26,880 |
| `highest` | 37,703 |
| `measured` | 50,649 |
| `columns` | 69,135 |
| `axial` | 74,938 |
| `AxialCurrent.final_of_open_dotted` | 95,378 |
| `AxialCurrent.final_of_massless_dotted` | 95,400 |
| `AxialCurrent.final_of_open_averaged_dotted` | 95,421 |
| `AxialCurrent.final_of_massless_averaged_dotted` | 95,443 |
| All 90 roots with literal support | 95,589 |

The empty-kernel check accepted all 90 roots. The last line of the [log](VERIFIED.txt) records the result of the separate serial run.

## Evidence digests

The joint import and signature logs are generated in the first verification directory.

```text
6e884cd4cddfd6384bcc45636a7593587b1d70da146b9b0e3807b38dca4a6e63  MODULES.sha256
a74c634a40ecfef8ddb88adf731c8421375cb2399940a97d1bffeb30cb62b902  axioms.json
7d373883bae6945c41a1667cb0f0f3c6a74c3e9dfecf418e6490f703ee919d4d  VERIFIED.txt
cf2c9071efee01e3b27be344f21ac76f7a8f63062e93ad6018317600f0a6f652  Joint.log
1f09158ca623e002dcdff75d17d61c8b36884788436e02ae34e93679b460841f  Scope.log
```
