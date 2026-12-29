# Fresh Lean replay

The input revision for the upstream files is `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`. The local modules live beside this file. [sources.json](sources.json) identifies every source by path, SHA-256, direct imports and number of axiom queries. The default dependency location is the sibling formal project with its locked Lake dependencies built for Lean 4.19.0. Run from the repository root.

```sh
p=n1/research/mass_gap_signed_transport_and_local_variation_20261229
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --jobs 7 --out "$(mktemp -d)/proofs"
```

The recorded run used Linux x86-64, Python 3.10.12 and Lean 4.19.0 at `6caaee842e94`. It used an absolute `--lean` path and one `--library` per dependency build root from the same manifest, with one thread per Lean process and no prebuilt project objects. The verifier checks the dependency graph, rejects unexpected output, and uses `--trust=0`. A second file imports only `XuGap.SignedTransportAndVariation` and checks all 323 local names again. The allowed axiom set is `propext`, `Classical.choice` and `Quot.sound`.



```text
PASS 39 sources, 323 distinct checks, 323 new names rechecked from one import, standard axioms only.
Elapsed 438.7s
```

| Artifact | SHA-256 |
| --- | --- |
| Lean executable | `92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023` |
| Lake manifest | `ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936` |
| Source lock | `e938db220e761561420e84b127d3695f19c53efe22b55b52c522e07d339abc92` |
| Verifier | `4e2ce9b790e9e9e870f1ca8c1479494a5a7692873bffe61c94504e4ca8aef6a1` |
| Public check log | `74f249495c0861bc24da4d0a2d044cb459456aaef9e354d1e3c32c851e9016d3` |
| Archived run input inventory | `c14b3e90c4283c47e762dde578b6873fc5dc0ac4cf34098233ab9f5a838eb111` |
| Archived run receipt | `f0186b5339af225b5938ecad5400facec9736a49de258953b6a60158a1931846` |

The archive inventories include run-specific data such as timing and the execution wrapper. A fresh run can compare source hashes, names and axiom sets directly. Elapsed times can vary.
