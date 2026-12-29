# Fresh Lean replay

The input revision for the upstream files is `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`. The local modules live beside this file. [sources.json](sources.json) identifies every source by path, SHA-256, direct imports and number of axiom queries. The default dependency location is the sibling formal project with its locked Lake dependencies built for Lean 4.19.0. Run from the repository root.

```sh
p=n1/research/mass_gap_mass_flux_and_sharp_magnetic_readings_20261229
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --jobs 12 --out "$(mktemp -d)/proofs"
```

The recorded run used Linux x86-64, Python 3.10.12 and Lean 4.19.0 at `6caaee842e94`. It used an absolute `--lean` path and one `--library` per dependency build root from the same manifest, with one thread per Lean process and no prebuilt project objects. The verifier checks the dependency graph, rejects unexpected output, and uses `--trust=0`. A second file imports only `XuGap.SharpMagneticReadings` and checks all 111 local names again. The allowed axiom set is `propext`, `Classical.choice` and `Quot.sound`.



```text
PASS 635 sources, 3374 distinct checks, 111 new names rechecked from one import, standard axioms only.
Elapsed 2986.9s
```

| Artifact | SHA-256 |
| --- | --- |
| Lean executable | `92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023` |
| Lake manifest | `ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936` |
| Source lock | `dac214551f9b126fd4bb0a10f2e784b833714edaa8f990d5370a78c830c2f208` |
| Verifier | `a5c87a581f87e1c67f7477b928d75e5d338aa884dd98e6e939822868cfd116be` |
| Public check log | `34465323e68343bcd70abf88e139279161fd977c61f2b56df5790b567c459db6` |
| Archived run input inventory | `d4332f75c90e66bfcc70ec44754e0573c553405d2aa3234718b77d4569a800bf` |
| Archived run receipt | `57f6d758f70fb64df09d818aacf636153efc7edd6b953862d56abb0ad8973c3a` |

The archive inventories include run-specific data such as timing and the execution wrapper. A fresh run can compare source hashes, names and axiom sets directly. Elapsed times can vary.
