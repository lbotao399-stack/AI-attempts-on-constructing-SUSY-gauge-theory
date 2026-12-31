# Verification of the magnetic vacuum and subsequence tests

## Source revisions

The [finite geometry claim](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8251564010) began on `69bafa07e26dbae7a26820851980c32ae5cec016`. The [subsequence extension](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8251762581) includes all four existence theorems. Final verification used main `71225dd106308d33af38d9213b0f43b223536f5b`. The [#2510](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2510) tree `64fec6fb846c77231b9bc3558c793af36bd7f8df` is identical on this revision and the reviewed head `cb6aa541ae92cd0bc4e8f8ec87b2237772992cf1`. The [comparison list](original.txt) uses the [#2475](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2475) list with the #2510 replacement of `periodicEstimate` by the type `Pointwise`.

[Reproduction](README.md#reproduction) uses Lean 4.19.0 commit `6caaee842e94` on x86-64 Linux, CPU only. The #2463 checks of the base sources and import graph passed again. I used `-j1 --trust=0 -DwarningAsError=true` with up to four single-threaded processes during a fresh build.

## Reused inputs

The lock covers 3,065 base project modules and 5,678 project imports. The digest of the ordered module, source hash and repository path rows is `7a0f17ed638adf643dd882d7836d1287290b5369c73926c1136eb6b62a3a1ae6`. The module and source hash rows alone give `c9ddd02cc77bfea2882d6b08775b689cc31b9b5f77de3b441c1a8123d25a55d4`. See [the build history](../overlap_fixed_words_20261231/RECEIPT.md). The verifier checks this source digest and requires the corresponding objects. The additional four inputs each have an exact source and object manifest.

| Input | Modules | SHA-256 of manifest |
| --- | ---: | --- |
| [#2368](../overlap_energy_selection_20261231/MODULES.sha256) | 53 | `c34d0cd23179c3c78be3be47e6e2ef760766305e82066435c1826e9c169272a5` |
| [#2414](../overlap_charge_square_20261231/MODULES.sha256) | 22 | `e5d6c73b39dff4eeff492fea88351f04e8f6a8937f5c72da6b00f6e8c934268e` |
| [#2463](../overlap_fixed_words_20261231/MODULES.sha256) | 47 | `d9775b55c21feb4a0365e807deb4ab6dc4423563b334dc64f7de32f738f866fb` |
| [#2510](../overlap_periodic_tests_20261231/MODULES.sha256) | 23 | `22bc168269186993a256d6b7184efcb6af4d66aeb28cafbcb411bde43696d948` |

## New checks

There are 31 modules, 76 explicit theorems, 13 definitions and 4 structures. The development tree and the fresh output agree on all [62 source and object hashes](MODULES.sha256). All [76 axiom reports](axioms.json) matched the joint import. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Audit.lean.in](Audit.lean.in) and [roster.py](roster.py) compare the records, projection types and all four pairs of full signatures. The only changed projection is `twistedPair` replaced by `signal`. The counts of open estimates are 26 and 27 throughout. Direct data counts remain 73 and 69. Averaged data counts remain 72 and 68.

The [replay adapter](replay.py) uses the pinned [GoT checker](../gap_of_theory_20261227/Replay.lean) and [#2302 driver](../lattice_gap_charge_calibration_20261230/ReplayDriver.lean.in) from the charge calibration work of @chidafenxiaogui-alt. It checks four dependency closures. The vacuum proof is independent of the programme and of `Signal`. The tests, the four construction theorems and the four gap implications all avoid `TwistedPair` and the old programme records. Construction excludes `LatticeGap.final_of_existence` and `GoT.gapOfTheory`. The four final implications must use the former. The separate comparison from `TwistedPair` is included in the full replay.

| Group | Constants in dependency closure |
| --- | ---: |
| Strict magnetic positivity | 40,962 |
| Witness and finite weighted test | 45,474 |
| Four construction theorems | 81,182 |
| Four final implications | 94,881 |
| All 76 roots plus literal support | 94,965 |

The [replay from an empty kernel](VERIFIED.txt) accepted all 76 roots. The submitting operator ran both builds and the kernel check. Independent scientific review is requested for the seam calculation, the vacuum sign and the order of selection. Strict positivity at each cutoff supplies no uniform positive limit. A surviving separated pair is still required.

| Output | SHA-256 |
| --- | --- |
| Joint.log | `a9ebe3c8303371aa96dc57bce308c451a99e2b52922558dc8e881ea451b8ddcb` |
| Scope.log | `5f52f5d4f668e8ff4f1428f71acdcc6c9d44c6b5a5879d6f52ec7d994f480a02` |
| axioms.json | `a7944926918c87d8aca6dcd537b8cb585e2f80bca213aab88f215ca8572cc0ca` |
| MODULES.sha256 | `ca3131d7639c679d9e402fb1d091f787176daea3433a66dc93c88f5654028486` |
| VERIFIED.txt | `0e9c168045afd625e3705d0b8a5e610c5fed4a652014905a1e11f32e396a9899` |
