# Real coupling slopes and the four construction inputs

## Source revisions

[Claim](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8252654094) · [order of selection](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8252769198). The comparison is against [#2545](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2545), head `557d6e73f8aa31d2a6fc4b14a342ada21eb63e54`, merge `b58dfe673de41ef7582db0fa548b75ce2b1120fb`. Its packet tree `75826e640102189e2217af659cf0beede8481e56` agrees with that at main `7d10f45c51b4ed47c7163a26c637c98f98bf462e`, the input revision. I reran the #2463 source and import checks at that revision.

## Reused inputs

The lock covers 3,065 base project modules and 5,678 project imports. The digest of the ordered module, source hash and repository path rows is `7a0f17ed638adf643dd882d7836d1287290b5369c73926c1136eb6b62a3a1ae6`. The module and source hash rows alone give `c9ddd02cc77bfea2882d6b08775b689cc31b9b5f77de3b441c1a8123d25a55d4`. See [the build history](../overlap_fixed_words_20261231/RECEIPT.md). The verifier checks this source digest and requires the corresponding objects. The additional six inputs each have an exact source and object manifest.

| Input | Modules | SHA-256 of manifest |
| --- | ---: | --- |
| [#2368](../overlap_energy_selection_20261231/MODULES.sha256) | 53 | `c34d0cd23179c3c78be3be47e6e2ef760766305e82066435c1826e9c169272a5` |
| [#2414](../overlap_charge_square_20261231/MODULES.sha256) | 22 | `e5d6c73b39dff4eeff492fea88351f04e8f6a8937f5c72da6b00f6e8c934268e` |
| [#2463](../overlap_fixed_words_20261231/MODULES.sha256) | 47 | `d9775b55c21feb4a0365e807deb4ab6dc4423563b334dc64f7de32f738f866fb` |
| [#2510](../overlap_periodic_tests_20261231/MODULES.sha256) | 23 | `22bc168269186993a256d6b7184efcb6af4d66aeb28cafbcb411bde43696d948` |
| [#2528](../overlap_magnetic_vacuum_20261231/MODULES.sha256) | 31 | `ca3131d7639c679d9e402fb1d091f787176daea3433a66dc93c88f5654028486` |
| [#2545](../overlap_first_period_20261231/MODULES.sha256) | 20 | `760378c6e96f57591c11dee68bd21f5d092f92c354e4e034dbc2d3c62b36dd76` |

## What was verified

The submitting operator used Lean 4.19.0, commit `6caaee842e94`, Linux x86-64, CPU only, with `-j1 --trust=0 -DwarningAsError=true` and up to four single-threaded processes. [Fresh build instructions](README.md#reproduction) cover all 3,261 input project modules. I reused the verified input objects and compiled all 31 new sources twice in separate output directories. The two builds had identical [source and object digests](MODULES.sha256) for all 62 files. The 83 individual [axiom reports](axioms.json) agreed with the joint import.

[The type audit](Audit.lean.in) checks the four retained projections and the explicit change of size field, plus all eight dependent theorem types after removing the complex scalar extension and its formula argument and changing the estimate record. [The inventory](roster.py) compares all four lists with [the initial data inventory](original.txt). Only the four fields of `LatticeDag.Energy.Formulas` disappear. The estimate counts and individual data counts are [listed separately](README.md#counts-at-the-four-entry-points). The strengthened size field includes both disk holomorphy hypotheses.

[The kernel replay](replay.py) uses the repository replay and the #2302 selector by @chidafenxiaogui-alt. It checks the named dependency restrictions on the direct selection separately from the old-to-new supplier. In particular `of_six` is an optional implication. It is absent from the selection proof.

| Group | Constants in dependency closure |
| --- | ---: |
| Direct selection | 48,909 |
| Separation | 41,143 |
| Optional suppliers | 46,780 |
| Four construction theorems | 81,068 |
| Four final implications | 94,770 |
| All 83 roots with literal support | 94,950 |

An empty kernel [accepted the 83 roots](VERIFIED.txt) with only `propext`, `Classical.choice` and `Quot.sound`. The submitting operator performed these computations. Independent scope review is requested for the real rate, the pointwise thinning across all periods and the assumptions on the normalized functions. No microscopic family or physical sign estimate is supplied by this check.

| Output | SHA-256 |
| --- | --- |
| Joint.log | `4f6657146c35a2f38215c6463809c9ec91c18dfabd2ac875ef6394ee9d08dc4b` |
| Scope.log | `649bc9e5a4a14b7cf5fc37bb2184888825b3f68a22ce174c2fd017ea33f2f9a9` |
| axioms.json | `31ca8f4486310b0d3768a3a69c49cf59d7a6817dbb2ba87f316736cd6219d650` |
| MODULES.sha256 | `56e7b239f4eac7785bd0d04b4a85c9ff681a78df5b9d99108f9a8532f03947d4` |
| VERIFIED.txt | `633026d1ec8e4ff8b497283f8a84fbcd0ccbde280497e59f0a180a04dbc447da` |
