# TrialShift verification

## Inputs

Tested on Linux x86-64 with Lean 4.19.0 (commit `6caaee842e94`) at repository base [`1c9349930b`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/1c9349930ba712e37bbda7d22f2b87b92ba753df). The [#2558 directory](../overlap_real_slopes_20261231/) has Git tree `14fba4b74357ad753c3d17aa2cbc9d28234abcf3`. See the [reproduction commands](README.md#reproduction).

The lock covers 3,065 base project modules and 5,678 project imports. The digest of the ordered module, source hash and repository path rows is `7a0f17ed638adf643dd882d7836d1287290b5369c73926c1136eb6b62a3a1ae6`. The module and source hash rows alone give `c9ddd02cc77bfea2882d6b08775b689cc31b9b5f77de3b441c1a8123d25a55d4`. See [the build history](../overlap_fixed_words_20261231/RECEIPT.md). The verifier checks this source digest and requires the corresponding objects. The additional seven inputs each have an exact source and object manifest.

| Input | Modules | SHA-256 of manifest |
| --- | ---: | --- |
| [#2368](../overlap_energy_selection_20261231/MODULES.sha256) | 53 | `c34d0cd23179c3c78be3be47e6e2ef760766305e82066435c1826e9c169272a5` |
| [#2414](../overlap_charge_square_20261231/MODULES.sha256) | 22 | `e5d6c73b39dff4eeff492fea88351f04e8f6a8937f5c72da6b00f6e8c934268e` |
| [#2463](../overlap_fixed_words_20261231/MODULES.sha256) | 47 | `d9775b55c21feb4a0365e807deb4ab6dc4423563b334dc64f7de32f738f866fb` |
| [#2510](../overlap_periodic_tests_20261231/MODULES.sha256) | 23 | `22bc168269186993a256d6b7184efcb6af4d66aeb28cafbcb411bde43696d948` |
| [#2528](../overlap_magnetic_vacuum_20261231/MODULES.sha256) | 31 | `ca3131d7639c679d9e402fb1d091f787176daea3433a66dc93c88f5654028486` |
| [#2545](../overlap_first_period_20261231/MODULES.sha256) | 20 | `760378c6e96f57591c11dee68bd21f5d092f92c354e4e034dbc2d3c62b36dd76` |
| [#2558](../overlap_real_slopes_20261231/MODULES.sha256) | 31 | `56e7b239f4eac7785bd0d04b4a85c9ff681a78df5b9d99108f9a8532f03947d4` |

There are 3,425 inherited project modules in total. The remaining 133 come from the [original fitted trajectory](../mass_gap_u03_actual_overlap_fitted_trajectory_20261229/) and [its local trial proof](../lattice_gap_fitted_coupling_20261230/). The latter includes @chidafenxiaogui-alt's [#2119](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2119) at `f2d69305ee07b126b2d09715b9dfd135f26ecd6e`, adopted in [#2122](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2122). [TRIAL.tsv](TRIAL.tsv) has digest `4e5ce44a50afa70b593da7363fe9fec13b2ee1904aa52aab99c5c19673ad5463`.

I reran the base source and import checks and checked the seven manifests. [trial.py](trial.py) checked all 133 trial sources and their 185 non-Mathlib import edges. Its reuse mode checked every source and object pair from earlier builds. The optional fresh build mode for those 133 inputs was not needed in this run. There are no imports from unmerged work.

## Two builds and a joint import

[verify.py](verify.py) built 41 new modules with up to four single-threaded Lean processes using `-j1 --trust=0 -DwarningAsError=true`. The first development check had a name parser which stopped at an apostrophe in a theorem name. I fixed it and ran the complete verification in a fresh directory. Reports for all 116 theorems matched a joint import exactly. [repeat.py](repeat.py) built them again serially in a separate directory. Both runs agreed byte for byte on the sources, objects and individual reports. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`.

[The type audit](Audit.lean.in) checks the eight entry points against #2558 after replacing the family estimate record. It also checks the unchanged projections in that record. [The inventory](roster.py) compares the four data lists. Exact-zero and small-residual constructions still require 24 and 25 estimates respectively. The change is in the quantifiers of one estimate. [Counts for each input list](README.md#construction-and-gap) exclude implementation declarations.

## Kernel and dependencies

[replay.py](replay.py) uses the repository replay and the #2302 selector by @chidafenxiaogui-alt. It checks separate dependency closures. In particular the new choice does not import an all-index matching proof into the argument, and the four constructions do not invoke the final mass gap theorem.

| Roots | Constants in dependency closure |
| --- | ---: |
| Selection | 48,930 |
| Relative separation | 40,881 |
| Optional suppliers | 42,317 |
| Four constructions | 81,094 |
| Four final implications | 94,796 |
| All 116 theorems, including literal support | 95,242 |

The independent, initially empty kernel [accepted all 116 roots](VERIFIED.txt) with the three axioms above. The submitting operator ran these checks. They verify the mathematical implications at the indicated inputs. They do not certify the physical matching estimate.

| Output | SHA-256 |
| --- | --- |
| Joint.log | `05ec273ca5c1a5635f28e170890f0bab24b5a9f80a6ffa3c0ce5f58cbae77185` |
| Scope.log | `f612c9c6992b43f7dc6b0ffecd3c81fd22a5cd071cd79f2beda80df50107010f` |
| axioms.json | `7815295c202a1f61c9e052c0b94710b64eaff9cd878b1f85d44c86dd744504ae` |
| MODULES.sha256 | `499a0eac072a2194d9709c776d45c9ce6f1986df3ae2ad28e75bf6eea7d4e9ae` |
| VERIFIED.txt | `fe636339640bd30a7eb25ef53072f7947e31a7dd1d51e3901a7bf7cf1320505b` |

## Integrated inputs

After [#2555](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2555) entered main at `03369f5c4a757c84e8e5237e61a4b337343ebf5c`, I reran the 3,065-source and 5,678-import checks, as well as the 133-source trial check. The locks were unchanged. The two updated modules `LatticeOpen.Selected` and `LatticeOpen.ConditionsLeft` are outside the inherited lock and match the versions in [my review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2555#issuecomment-8254392229).

For an additional compatibility test I used those two separately compiled objects. I put all import lines of `Joint.lean` before the check file produced by [the open-root verifier](../lattice_gap_open_20261230/verify.py), followed by the remaining lines of `Joint.lean`. The combined file had SHA-256 `0d5b87d6c90d3b2ce944ddfa123d730c60f3371bd03c5e034e4ce4b9760f69a6`. A single `-j1 --trust=0 -DwarningAsError=true` run reproduced the concatenation of the two independent outputs exactly, including the inventories and 29 + 116 axiom queries. The combined output digest was `f8484602d040b18bb8a1fdf8289356636afb5cc2f1f0676916c43f9b5dc2f58b`. The 29 checks are additional import checks and are outside the 116-root kernel count. Of the 145 queries, 141 report all three standard axioms, three use just `propext` and `Quot.sound`, and `TrialShift.translated_period` uses none.
