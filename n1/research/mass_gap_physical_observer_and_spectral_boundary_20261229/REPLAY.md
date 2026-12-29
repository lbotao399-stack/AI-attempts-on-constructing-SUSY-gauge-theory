# Fresh Lean replay

The input revision for the upstream files is `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`. The local modules live beside this file. [sources.json](sources.json) identifies every source by path, SHA-256, direct imports and number of axiom queries. The default dependency location is the sibling formal project with its locked Lake dependencies built for Lean 4.19.0. Run from the repository root.

```sh
p=n1/research/mass_gap_physical_observer_and_spectral_boundary_20261229
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --jobs 8 --out "$(mktemp -d)/proofs"
```

The recorded run used Linux x86-64, Python 3.10.12 and Lean 4.19.0 at `6caaee842e94`. It used an absolute `--lean` path and one `--library` per dependency build root from the same manifest, with one thread per Lean process and no prebuilt project objects. The verifier checks the dependency graph, rejects unexpected output, and uses `--trust=0`. A second file imports only `XuGap.OverlapObserverBoundary` and checks all 239 local names again. The allowed axiom set is `propext`, `Classical.choice` and `Quot.sound`.



```text
PASS 36 sources, 257 distinct checks, 239 new names rechecked from one import, standard axioms only.
Elapsed 268.0s
```

| Artifact | SHA-256 |
| --- | --- |
| Lean executable | `92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023` |
| Lake manifest | `ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936` |
| Source lock | `533a074fd74fe420827826e371b13ad8b27e3ede524aa5571acfb69a0c3f99a0` |
| Verifier | `dd684dc18c8804d368412ffc488ab5d8597d106df1099674d2b1a91b7d4c5072` |
| Public check log | `c2bf834a93f4d31860ff7eaf75da53b946dacaa4206a8d2ab9da53b04904041d` |
| Archived run input inventory | `4d95bf122f4a5d9aab6c832845a664bef87e74c2a06000139f2c332e6646729f` |
| Archived run receipt | `c18cd42caf71d1f48de9b39bf4aac67f162d070035d381f88c031898bfdc4434` |

The archive inventories include run-specific data such as timing and the execution wrapper. A fresh run can compare source hashes, names and axiom sets directly. Elapsed times can vary.
