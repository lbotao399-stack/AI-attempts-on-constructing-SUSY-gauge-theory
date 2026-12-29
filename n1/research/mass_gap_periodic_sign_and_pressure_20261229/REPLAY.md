# Fresh Lean replay

The input revision for the upstream files is `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`. The local modules live beside this file. [sources.json](sources.json) identifies every source by path, SHA-256, direct imports and number of axiom queries. The default dependency location is the sibling formal project with its locked Lake dependencies built for Lean 4.19.0. Run from the repository root.

```sh
p=n1/research/mass_gap_periodic_sign_and_pressure_20261229
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --jobs 6 --out "$(mktemp -d)/proofs"
```

The recorded run used Linux x86-64, Python 3.10.12 and Lean 4.19.0 at `6caaee842e94`. It used an absolute `--lean` path and one `--library` per dependency build root from the same manifest, with one thread per Lean process and no prebuilt project objects. The verifier checks the dependency graph, rejects unexpected output, and uses `--trust=0`. A second file imports only `XuGap.NativeHistoryBounds` and checks all 233 local names again. The allowed axiom set is `propext`, `Classical.choice` and `Quot.sound`.



```text
PASS 40 sources, 262 distinct checks, 233 new names rechecked from one import, standard axioms only.
Elapsed 224.1s
```

| Artifact | SHA-256 |
| --- | --- |
| Lean executable | `92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023` |
| Lake manifest | `ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936` |
| Source lock | `edcdd893d8928155e0559f9d24b59284ecb5b6d5d2c213ae286793d0b401f4c2` |
| Verifier | `5974f0c9dbc4851d0bca8ca012ccc660ee5fcd284a972455d5aaebbf5671d851` |
| Public check log | `398ef924a57480bb060509e0b8eca37daa0078f8a2bf255bbaa25f918cf6fb03` |
| Archived run input inventory | `42a4341aaaadfa48a015137c98f230440e71d854a5e24ea1c16fd34ea850e888` |
| Archived run receipt | `7888fb526b3f9ffa583185c4a36a7d7be26a7e58cc824a70b32efab45370c7ef` |

The archive inventories include run-specific data such as timing and the execution wrapper. A fresh run can compare source hashes, names and axiom sets directly. Elapsed times can vary.
