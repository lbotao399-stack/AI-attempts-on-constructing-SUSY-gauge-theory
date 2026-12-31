# VacuumShare verification

## Source versions

Linux x86-64, Lean 4.19.0 (commit `6caaee842e94`). [Input revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6c82330526a515f3a66f8c22d0b29a3ef354552c) `6c82330526a515f3a66f8c22d0b29a3ef354552c`. The [#2591 packet](../overlap_trial_shift_20261231/) has tree `abaa7a354cf1922c0d6ea834c7ecfb5c6b518e9a` at the input revision. Its one prose correction in this change has no effect on the source or object manifest.

The lock covers 3,065 base project modules and 5,678 project imports. The digest of the ordered module, source hash and repository path rows is `7a0f17ed638adf643dd882d7836d1287290b5369c73926c1136eb6b62a3a1ae6`. The module and source hash rows alone give `c9ddd02cc77bfea2882d6b08775b689cc31b9b5f77de3b441c1a8123d25a55d4`. See [the build history](../overlap_fixed_words_20261231/RECEIPT.md). The verifier checks this source digest and requires the corresponding objects. The additional eight inputs each have an exact source and object manifest.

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

There are 3,466 inherited project modules in total. The remaining 133 come from the [original fitted trajectory](../mass_gap_u03_actual_overlap_fitted_trajectory_20261229/) and [its local trial proof](../lattice_gap_fitted_coupling_20261230/). The latter includes @chidafenxiaogui-alt's [#2119](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2119) at `f2d69305ee07b126b2d09715b9dfd135f26ecd6e`, adopted in [#2122](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2122). [TRIAL.tsv](../overlap_trial_shift_20261231/TRIAL.tsv) has digest `4e5ce44a50afa70b593da7363fe9fec13b2ee1904aa52aab99c5c19673ad5463`.

The standalone source checks were `python3 -I -B ../overlap_fixed_words_20261231/upstream.py` and `python3 -I -B ../overlap_trial_shift_20261231/trial.py`. The latter verified all 133 additional sources and 185 project imports. The packet verifier checks those sources again with their objects and the eight preceding source and object manifests. In the first staging attempt the #2463 source for `Box.lean` in an old build directory failed its hash check. No module from this packet had been compiled in that attempt. The full check used the manifest-matched #2463 input directory from #2591, with the same expected hashes.

## Verification

[Reproduction commands](README.md#reproduction). [verify.py](verify.py) checks each new module with `-j1 --trust=0 -DwarningAsError=true`, with at most four processes. [repeat.py](repeat.py) recompiles serially in a fresh directory in a second topological order using only external input objects. The 32 new source files, objects and per-module reports agreed byte for byte across both runs. The joint import gave the same reports for all 76 theorems. The only axioms were `propext`, `Classical.choice` and `Quot.sound`.

[The type audit](Audit.lean.in) checks the three replacement projection types and their arguments, the two retained projections and all four pairs of theorem statements against the previous final implications. The audit substitutes the record name to isolate the outer signatures. [roster.py](roster.py) compares the complete estimate and data lists. Exact zero retains 24 estimates and a small residual retains 25. [The four data lists](README.md#construction-and-gap) are unchanged.

## Dependencies

[replay.py](replay.py) uses the original empty-kernel checker and the #2302 selector by @chidafenxiaogui-alt. The proof of selection must use the real share and the new sign and floor, together with the original magnetic positivity, analytic, matching and restoration results. It may not use the old twist, old sign assumption, old point floor or the implication from the old record. The implications from the old hypotheses and both kinds of counterexample are checked separately. The construction roots exclude the gap theorem.

| Group | Constants in proof closure |
| --- | ---: |
| Original selection | 49,002 |
| Change of normalization | 30,993 |
| Implication from #2591 | 47,581 |
| Analytic examples | 43,482 |
| Four construction proofs | 81,158 |
| Four gap implications | 94,860 |
| Full 76-root replay with literal support | 94,921 |

## SHA-256

The two raw logs are regenerated in the working directory by the verifier. Their hashes identify the joint import and the statement audit for this run.

```text
b68d6f21433fa434a3443c0336a96283f8791e10ffe916293bbe6beb27e37d3c  MODULES.sha256
1e8d8a9b302c4e2815aa254e6f60daf4ca5f3d71196adeb6ab57bbdfb0c9a39c  axioms.json
5345dec07f0f1997116f0c62103ce9338287d5930048932956461162e68ef268  VERIFIED.txt
2b9779603eacb5906246a16ff60d1ebf26a039e77c13df7ffffc9bdf3f4fcaaf  Joint.log
f7f4233f4b29821541e3d8344f35dd333aef5bf2dcaf825e52b9e343e9107dd1  Scope.log
```
