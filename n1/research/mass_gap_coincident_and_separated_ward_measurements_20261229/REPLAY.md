# Fresh Lean replay

The input revision for the upstream files is `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`. The local modules live beside this file. [sources.json](sources.json) identifies every source by path, SHA-256, direct imports and number of axiom queries. The default dependency location is the sibling formal project with its locked Lake dependencies built for Lean 4.19.0. Run from the repository root.

```sh
p=n1/research/mass_gap_coincident_and_separated_ward_measurements_20261229
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --jobs 10 --out "$(mktemp -d)/proofs"
```

The recorded run used Linux x86-64, Python 3.10.12 and Lean 4.19.0 at `6caaee842e94`. It used an absolute `--lean` path and one `--library` per dependency build root from the same manifest, with one thread per Lean process and no prebuilt project objects. The verifier checks the dependency graph, rejects unexpected output, and uses `--trust=0`. A second file imports only `XuGap.PhysicalWardMeasurements` and checks all 478 local names again. The allowed axiom set is `propext`, `Classical.choice` and `Quot.sound`.



```text
PASS 203 sources, 1401 distinct checks, 478 new names rechecked from one import, standard axioms only.
Elapsed 1345.2s
```

| Artifact | SHA-256 |
| --- | --- |
| Lean executable | `92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023` |
| Lake manifest | `ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936` |
| Source lock | `8f1b769b4fc7a77dd6c7166a6cd40aa16935111629d5d56421a51a2718a422cc` |
| Verifier | `f162e73bd288785234a5db8d43d3208780d2d293e4788d7824afd904d98d54a1` |
| Public check log | `dc2b2c7564a756d97fc87c92186eb330973bb7aa30e14e227ac180c1715d0027` |
| Archived run input inventory | `5f9a9b4dad6957df57c14eda0a109a0a0008e8ef07c6c2b9e937f4cfc0b1a9c8` |
| Archived run receipt | `f2880a3299161821edd12d99ca3782ed2cebc466ca77e18b480616497756985e` |

The archive inventories include run-specific data such as timing and the execution wrapper. A fresh run can compare source hashes, names and axiom sets directly. Elapsed times can vary.
