# Fresh Lean replay

The input revision for the upstream files is `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`. The local modules live beside this file. [sources.json](sources.json) identifies every source by path, SHA-256, direct imports and number of axiom queries. The default dependency location is the sibling formal project with its locked Lake dependencies built for Lean 4.19.0. Run from the repository root.

```sh
p=n1/research/mass_gap_local_insertions_and_contact_bounds_20261229
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --jobs 8 --out "$(mktemp -d)/proofs"
```

The recorded run used Linux x86-64, Python 3.10.12 and Lean 4.19.0 at `6caaee842e94`. It used an absolute `--lean` path and one `--library` per dependency build root from the same manifest, with one thread per Lean process and no prebuilt project objects. The verifier checks the dependency graph, rejects unexpected output, and uses `--trust=0`. A second file imports only `XuGap.LocalInsertionBounds` and checks all 274 local names again. The allowed axiom set is `propext`, `Classical.choice` and `Quot.sound`.



```text
PASS 44 sources, 274 distinct checks, 274 new names rechecked from one import, standard axioms only.
Elapsed 261.9s
```

| Artifact | SHA-256 |
| --- | --- |
| Lean executable | `92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023` |
| Lake manifest | `ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936` |
| Source lock | `ccbe12f0bab59210891798762c327796e289b480e3e7404c355cffc5d893fc43` |
| Verifier | `ed66534eb1bc9e729c37df36167e6f50f3a3817ba86e47952c998f35fab3c64a` |
| Public check log | `bef53bb70fc01ab838b2351c82dc9618571437a97dcef4a490821e79504b53c6` |
| Archived run input inventory | `5ed513edfa1d5796a6f0ed242019b6f92ee4a3c9a11423890eb64eb2a4216b3e` |
| Archived run receipt | `7b47129b253b2db3ea6981613b8a4ff4cb169572f2145470d30c7e74f4d9259e` |

The archive inventories include run-specific data such as timing and the execution wrapper. A fresh run can compare source hashes, names and axiom sets directly. Elapsed times can vary.
