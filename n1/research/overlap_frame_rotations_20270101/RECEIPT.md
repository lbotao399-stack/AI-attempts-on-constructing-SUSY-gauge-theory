# FrameRotations verification

## Source versions

Linux x86-64, Lean 4.19.0 (commit `6caaee842e94`). [Branch base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c2240eef78e88f78cf4bd01b3be4f3888dab3fc2) `c2240eef78e88f78cf4bd01b3be4f3888dab3fc2`. [#2758](../overlap_chiral_alignment_20270101/) has commit `29318827eb31f4943d37628dc5dcb846021c8237` and tree `5d4f0b1db9bc490d300b8fcc5fb3ec55734525d5`. The tree is identical at merge `bee0cc63bf888f95123bdc0d615fa9a05d4fe8f0` and at this base. See [the prior verification](../overlap_chiral_alignment_20270101/RECEIPT.md).

The lock covers 3,065 base project modules and 5,678 project imports. The digest of the ordered module, source hash and repository path rows is `7a0f17ed638adf643dd882d7836d1287290b5369c73926c1136eb6b62a3a1ae6`. The module and source hash rows alone give `c9ddd02cc77bfea2882d6b08775b689cc31b9b5f77de3b441c1a8123d25a55d4`. See [the build history](../overlap_fixed_words_20261231/RECEIPT.md). The verifier checks this source digest and requires the corresponding objects. The additional seventeen inputs each have an exact source and object manifest.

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
| [#2746](../overlap_axial_current_20270101/MODULES.sha256) | 32 | `6e884cd4cddfd6384bcc45636a7593587b1d70da146b9b0e3807b38dca4a6e63` |
| [#2758](../overlap_chiral_alignment_20270101/MODULES.sha256) | 42 | `f78db59025c05ea398fde1eea1c125d8d189c7b66d3b7541e421958fe625acf2` |
| [#2334](../overlap_lattice_symmetries_20261231/MODULES.sha256) | 17 | `cf3827ef9d9c3c4c98ebadc89f163cd5b20d3e5e2be79a8cc6a8483ac4d87165` |

There are 3,760 inherited project modules in total. The other 133 come from the [original fitted trajectory](../mass_gap_u03_actual_overlap_fitted_trajectory_20261229/) and [its local trial proof](../lattice_gap_fitted_coupling_20261230/). The latter includes @chidafenxiaogui-alt's [#2119](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2119) at `f2d69305ee07b126b2d09715b9dfd135f26ecd6e`, adopted in [#2122](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2122). [TRIAL.tsv](../overlap_trial_shift_20261231/TRIAL.tsv) has digest `4e5ce44a50afa70b593da7363fe9fec13b2ee1904aa52aab99c5c19673ad5463`.

The standalone source checks were `python3 -I -B ../overlap_fixed_words_20261231/upstream.py` and `python3 -I -B ../overlap_trial_shift_20261231/trial.py`. The latter verified all 133 additional sources and 185 project imports. The packet verifier checks those sources again with their objects and the seventeen preceding source and object manifests.

## Verification

The [reproduction commands](README.md#reproduction) use [verify.py](verify.py) for the first build and [repeat.py](repeat.py) in a separate directory with serial compilation in reverse topological traversal of the entry list. Both use `-j1 --trust=0 -DwarningAsError=true` and reuse the locked external modules. The commands give a full clean reproduction from the final sources.

The first two passes compiled all 55 modules independently. The proof dependency check then rejected the forward use of a two-way theorem in `Stage.restore_frame`. It imported the reverse proof as well. I rewrote the forward proof to construct the frame directly. The final passes recompiled `Stage`, `Order`, `Inputs`, `Ordinary`, `Points`, `Programme`, `Equivalent`, `Existence`, `Final` in two independent directories, retaining the other 46 modules from the corresponding first passes after checking the unchanged inputs. Each of the two incremental drivers checked reuse independently. Their SHA-256 digests were `543910a5fc1bbeea51928b5c7843d76a9ae3031dd6420ff186eb30c64fe24da3` and `2fa701f4f10436c65c63353b43de66284237925f825391d332e2dce989f4d241`. The dependency checks were unchanged. The public drivers below the reproduction heading rebuild all 55 unconditionally.

The two builds agree byte for byte on all 55 triples of source, object and individual report. The first also rebuilt the joint import and checked all 160 reports against the individual ones. Only `propext`, `Classical.choice` and `Quot.sound` occur. Both runs compiled just this packet. We reused the inherited objects after checking the listed inputs.

[Audit.lean.in](Audit.lean.in) checks the two-stage quantifiers, the exact fields of the coordinates, the common later family, and the projection onto the new frame field on the given theory. It compares all three input records and eight consumer types to #2758. [roster.py](roster.py) compares the estimate and data conditions.

## Proof dependencies

[replay.py](replay.py) combines the repository's empty-kernel checker with the selector contributed by @chidafenxiaogui-alt in #2302. Twelve checks separate the early moving and two-rotation paths, the one-rotation counterexample, coherence, preservation, calibration, the opposite component, the charge square, the earlier algebra, restoration, the geometry argument and the massless equivalence. Four more check the final consumers. In particular, the early approximation cannot use a frame or the reverse argument. The earlier algebra cannot use the charge or shell limits. Restoration must go through the single-component argument. Each gap proof must reach the original construction through the forward path. Counts include transitive dependencies of types and proofs, with overlap between groups.

| Group | Constants in proof closure |
| --- | ---: |
| `moving` | 41,369 |
| `euclidean` | 47,044 |
| `minimal` | 43,590 |
| `tower` | 46,228 |
| `all_clauses` | 46,318 |
| `calibration` | 36,891 |
| `opposite` | 45,822 |
| `square` | 63,615 |
| `prior` | 63,631 |
| `restore` | 63,725 |
| `smooth` | 58,522 |
| `zero` | 67,121 |
| `FrameRotations.final_of_open_staged` | 95,732 |
| `FrameRotations.final_of_massless_staged` | 95,754 |
| `FrameRotations.final_of_open_averaged_staged` | 95,775 |
| `FrameRotations.final_of_massless_averaged_staged` | 95,797 |
| All 160 roots with literal support | 95,949 |

The empty-kernel check accepted all 160 roots. The last line of the [log](VERIFIED.txt) records the result of the separate serial run.

## Evidence digests

The joint import and signature logs are generated in the first verification directory.

```text
4752d4722785aeb05d076c959e3b8166950adf2766a52fe9ceb5968d42225924  MODULES.sha256
b8b0832e012fc7b990b99eb344043d76c3af3899e188be3462b86886015a6adc  axioms.json
fdf4d5ee0de444c856a8475e189b87963d87fe30c5678e32cf5687ef034a0321  VERIFIED.txt
0e95385215051387e29222277ab2c99cc7bb5801d84db78a87758de822a7f056  Joint.log
84fc7c7fb726e93fc10df9e6054de64ad2d6484e7d2349a1a15c7321512df522  Scope.log
```
