# Verification of the retained-period selection

## Source revisions

[Initial claim](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8252075714) and [extension](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8252443357). The comparison is against [#2528](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2528), head `31aec6985abccf1511bc2b38a007e41857ba0bc3`, merged at `7d82c0369d2bfd6b85c185d8cdad73914d56ebe9`. Its source tree `b41def699762ac10c70edc03bc3290a9ba324098` is identical on the submitting branch and main at `dcc569ca9d06701402c096b78fa05f287a197624`, the base of this submission. I reran the #2463 source and import checks at this revision.

## Reused inputs

The lock covers 3,065 base project modules and 5,678 project imports. The digest of the ordered module, source hash and repository path rows is `7a0f17ed638adf643dd882d7836d1287290b5369c73926c1136eb6b62a3a1ae6`. The module and source hash rows alone give `c9ddd02cc77bfea2882d6b08775b689cc31b9b5f77de3b441c1a8123d25a55d4`. See [the build history](../overlap_fixed_words_20261231/RECEIPT.md). The verifier checks this source digest and requires the corresponding objects. The additional five inputs each have an exact source and object manifest.

| Input | Modules | SHA-256 of manifest |
| --- | ---: | --- |
| [#2368](../overlap_energy_selection_20261231/MODULES.sha256) | 53 | `c34d0cd23179c3c78be3be47e6e2ef760766305e82066435c1826e9c169272a5` |
| [#2414](../overlap_charge_square_20261231/MODULES.sha256) | 22 | `e5d6c73b39dff4eeff492fea88351f04e8f6a8937f5c72da6b00f6e8c934268e` |
| [#2463](../overlap_fixed_words_20261231/MODULES.sha256) | 47 | `d9775b55c21feb4a0365e807deb4ab6dc4423563b334dc64f7de32f738f866fb` |
| [#2510](../overlap_periodic_tests_20261231/MODULES.sha256) | 23 | `22bc168269186993a256d6b7184efcb6af4d66aeb28cafbcb411bde43696d948` |
| [#2528](../overlap_magnetic_vacuum_20261231/MODULES.sha256) | 31 | `ca3131d7639c679d9e402fb1d091f787176daea3433a66dc93c88f5654028486` |

## New checks

I used Lean 4.19.0, commit `6caaee842e94`, on x86-64 Linux with CPU only, `-j1 --trust=0 -DwarningAsError=true` and up to four single-threaded processes. [Commands for a fresh run](README.md#reproduction) include the 3,241 imported project modules. I reused their verified objects.

The development build and a fresh build of all 20 modules agreed byte for byte on the 40 [source and object hashes](MODULES.sha256). All 53 individual and joint [axiom reports](axioms.json) agreed. The initial comparison script named records from a previous revision in its exclusions. I corrected the comparison and resumed from the verified build, checking source and object equality before reuse. Only the audit changed. [The resumed log](VERIFIED.txt) contains interleaved progress from the parallel workers. The public verifier always builds the new proofs afresh.

[The signature check](Audit.lean.in) compares the old and new fields and all eight dependent theorem types. [The inventory](roster.py) checks the complete projection lists. The scalar shift disappears and the lower bound changes to `PointFloor`. All other estimates and the four data inventories agree. The source of the former list is [the #2528 packet](../overlap_magnetic_vacuum_20261231). The [kernel check](replay.py) uses the repository replay and the #2302 packet selector by @chidafenxiaogui-alt.

| Group | Constants in dependency closure |
| --- | ---: |
| Direct selection | 48,979 |
| Family separation | 36,505 |
| Optional suppliers | 46,784 |
| Four construction theorems | 81,083 |
| Four final implications | 94,785 |
| All 53 roots with literal support | 94,954 |

An empty kernel accepted all roots using only `propext`, `Classical.choice` and `Quot.sound`. The submitting operator ran the builds and kernel replay. Independent review is requested for the eventual lower estimate, the auxiliary change of rows and the transfer to the original sequence. A uniform exponential floor on the retained periods still requires physical input.

| Output | SHA-256 |
| --- | --- |
| Joint.log | `4f5fac7e71f6d241065971c06664cece4b3e1332ee3c600b2a63392b0342bd70` |
| Scope.log | `45f1a2306c8e2a6e65ac312d8e8cf750908c29dd5915337e3ee0432ca21f55e8` |
| axioms.json | `657aed15b35f2a0562cea3627d316a0a5cffbe995469d9d4f4b79d42e04d8bd6` |
| MODULES.sha256 | `760378c6e96f57591c11dee68bd21f5d092f92c354e4e034dbc2d3c62b36dd76` |
| VERIFIED.txt | `ea4e4c717d6bccb6a44105a5fcda07c59e6b7b8c9c068e2f2efc987b8aeccab6` |
