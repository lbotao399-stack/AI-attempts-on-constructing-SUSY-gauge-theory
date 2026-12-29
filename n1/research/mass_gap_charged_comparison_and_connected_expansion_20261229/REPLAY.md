# Fresh Lean replay

The input revision for the upstream files is `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`. The local modules live beside this file. [sources.json](sources.json) identifies every source by path, SHA-256, direct imports and number of axiom queries. The default dependency location is the sibling formal project with its locked Lake dependencies built for Lean 4.19.0. Run from the repository root.

```sh
p=n1/research/mass_gap_charged_comparison_and_connected_expansion_20261229
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --jobs 8 --out "$(mktemp -d)/proofs"
```

The recorded run used Linux x86-64, Python 3.10.12 and Lean 4.19.0 at `6caaee842e94`. It used an absolute `--lean` path and one `--library` per dependency build root from the same manifest, with one thread per Lean process and no prebuilt project objects. The verifier checks the dependency graph, rejects unexpected output, and uses `--trust=0`. A second file imports only `XuGap.ConnectedPressureBounds` and checks all 255 local names again. The allowed axiom set is `propext`, `Classical.choice` and `Quot.sound`.



```text
PASS 54 sources, 255 distinct checks, 255 new names rechecked from one import, standard axioms only.
Elapsed 176.0s
```

| Artifact | SHA-256 |
| --- | --- |
| Lean executable | `92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023` |
| Lake manifest | `ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936` |
| Source lock | `e51c32d406956363ce67b57c59e970d6a010417c6356c27d740ba1d389300019` |
| Verifier | `987d2f640fb45430837e38b1f63201851ef3be3f641abb78f710325745b57d2b` |
| Public check log | `50129b2f4254078c655fedd3424140f2ddf95a2709578904e2efa8c06943dccd` |
| Archived run input inventory | `952618d06b6632ef83adb3ea0266904338b78c7e08e79f872c19a0476aa98273` |
| Archived run receipt | `e6e642973029790f09eb8ce06af6c924a20f115b94ce6d8d9b95eb497d1c0fa3` |

The archive inventories include run-specific data such as timing and the execution wrapper. A fresh run can compare source hashes, names and axiom sets directly. Elapsed times can vary.
