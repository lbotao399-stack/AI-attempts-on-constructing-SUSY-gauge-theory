# Fresh Lean replay

The input revision for the upstream files is `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`. The local modules live beside this file. [sources.json](sources.json) identifies every source by path, SHA-256, direct imports and number of axiom queries. The default dependency location is the sibling formal project with its locked Lake dependencies built for Lean 4.19.0. Run from the repository root.

```sh
p=n1/research/mass_gap_supercharge_domains_and_uniform_sectors_20261229
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --jobs 9 --out "$(mktemp -d)/proofs"
```

The recorded run used Linux x86-64, Python 3.10.12 and Lean 4.19.0 at `6caaee842e94`. It used an absolute `--lean` path and one `--library` per dependency build root from the same manifest, with one thread per Lean process and no prebuilt project objects. The verifier checks the dependency graph, rejects unexpected output, and uses `--trust=0`. A second file imports only `XuGap.SuperchargeUniform` and checks all 131 local names again. The allowed axiom set is `propext`, `Classical.choice` and `Quot.sound`.



```text
PASS 231 sources, 1346 distinct checks, 131 new names rechecked from one import, standard axioms only.
Elapsed 1162.8s
```

| Artifact | SHA-256 |
| --- | --- |
| Lean executable | `92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023` |
| Lake manifest | `ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936` |
| Source lock | `279caccca3e5a70987b1fb5f848cdd9f398ec491c91382f67992b60647c4145d` |
| Verifier | `a69fee1ba99f971cbd4cb9f757259388b0e7a9a164d0bc0f8f59b095779afe5e` |
| Public check log | `31c13c25d5779eaa039192422c2a52f0b9e8ca52301410c2638697994a22d0f8` |
| Archived run input inventory | `c58f24a9fbb532525b7d670a405c99eaf0ae5404c9ad46f7ae9dbc0b5381b1a3` |
| Archived run receipt | `b0f58600a9b676da87df38e30664033dbeb43f7fbde13d2e8eb7effabc201987` |

The archive inventories include run-specific data such as timing and the execution wrapper. A fresh run can compare source hashes, names and axiom sets directly. Elapsed times can vary.
