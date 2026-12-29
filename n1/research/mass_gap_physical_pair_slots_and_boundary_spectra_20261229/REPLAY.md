# Fresh Lean replay

The input revision for the upstream files is `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`. The local modules live beside this file. [sources.json](sources.json) identifies every source by path, SHA-256, direct imports and number of axiom queries. The default dependency location is the sibling formal project with its locked Lake dependencies built for Lean 4.19.0. Run from the repository root.

```sh
p=n1/research/mass_gap_physical_pair_slots_and_boundary_spectra_20261229
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --jobs 12 --out "$(mktemp -d)/proofs"
```

The recorded run used Linux x86-64, Python 3.10.12 and Lean 4.19.0 at `6caaee842e94`. It used an absolute `--lean` path and one `--library` per dependency build root from the same manifest, with one thread per Lean process and no prebuilt project objects. The verifier checks the dependency graph, rejects unexpected output, and uses `--trust=0`. A second file imports only `XuGap.PhysicalSlotsAndBoundary` and checks all 247 local names again. The allowed axiom set is `propext`, `Classical.choice` and `Quot.sound`.



```text
PASS 849 sources, 4469 distinct checks, 247 new names rechecked from one import, standard axioms only.
Elapsed 4658.7s
```

| Artifact | SHA-256 |
| --- | --- |
| Lean executable | `92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023` |
| Lake manifest | `ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936` |
| Source lock | `70794fb40f80929077a48d312fe1831f9fdd9ecf438b69c2a3f65f068567366b` |
| Verifier | `05d5524fec740b85e9db7ef1f236cea2fba475885397842b81591a4277fe2580` |
| Public check log | `86c83d1e76ae587518fb6345555baff243ff3e5ba8931a441cdc0e9c95beca1d` |
| Archived run input inventory | `27414c5da6f3585c5d60de02efd4af1b175975d1a1a72b00a5b5e1b2064dd423` |
| Archived run receipt | `bdac0bd931bc1685f0d3ca1ba0026ba9a1b51a0afdd54e8e0f0a5754ad7dfdf5` |

The archive inventories include run-specific data such as timing and the execution wrapper. A fresh run can compare source hashes, names and axiom sets directly. Elapsed times can vary.
