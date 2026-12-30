# Replay of vacuum identification

[Results](README.md) · [Driver](verify.py) · [Local sources](SHA256SUMS) · [Native build](../mass_gap_h1_native_point_transfer_20261228/REPLAY.md)

The source base was `3ad541d4a0b5b2c1bfcda6af96df9a204e37c218`. At integration base `2cdc8e8e4586dc96575e3bcca84f90811a6603f5` the 3,908 paths in the native lock, the parent packages and the dependency manifest were unchanged. The entry module is `VacuumTests.Gap`.

## Recorded verification

* Each of the 26 new modules was compiled with Lean 4.19.0, commit `6caaee842e94`, on Linux x86-64 CPU using `-j1 --trust=0`. The successful final individual invocations totaled 324.95 seconds. This excludes development attempts and the final combined query.
* The driver traversed the imports and matched the earlier staged sources, object presence and saved axiom reports for 2,035 native modules. It checked the 11 [stress sampling](../lean_h1_local_stress_sampling_20261230/REPLAY.md) modules separately and reused the retained objects. This incremental method assumes the integrity of existing objects and libraries.
* A fresh Lean process loaded just `VacuumTests.Gap` and queried all 108 new declarations (87 theorems and 21 definitions) plus all 57 sampling declarations. The individual and joint reports passed with only `propext`, `Classical.choice` and `Quot.sound` allowed.
* Isolated copies tested rejection of an edited file, a missing query, an unregistered native import, an extra axiom, a disconnected local dependency, a duplicate query and an unfinished proof. Isolated report tests checked a missing name, an unsupported axiom and an extra diagnostic.

| Item | SHA-256 |
|---|---|
| Local list | `f38424ddb8ac5a3cb22d533dd525813259b9ae33d7746adc7e77f994f9dab172` |
| Sampling driver | `aeda655592b7e14763f882f103e19f6ac8173d50d9eed4a828bfce484c36716d` |
| Sampling list | `3b7e9f4fc6d6c9712cc12be1d1f1c78a73dfd34bdd2da10b8757aaaf85dda993` |
| Combined query | `ce2615c69ed6794b7af76ba089fe2a0d04f79edbcde9f0ea0379194d24038f8f` |
| Combined output | `f45c78468f7b746e41264c73f54beea60043755ee9af353c342de87881a0eac9` |

## Reproduction

Run in Bash at the repository root. Set `lean` to the absolute path of a Lean 4.19.0 executable. Set `math` to the matching built Mathlib checkout with its pinned dependencies. The first Python invocation is a lightweight source check. The other two build the entire native lock and the two supplements in topological order.

```bash
set -euo pipefail
d=n1/research/lean_h1_vacuum_identification_20261230
p=n1/research/mass_gap_h1_native_point_transfer_20261228
python3 -I -B -W error "$d/verify.py"
scratch=$(mktemp -d)
args=(--lean "$lean" --library "$math/.lake/build/lib/lean")
for f in "$math"/.lake/packages/*/.lake/build/lib/lean
do
  if test -d "$f"
  then
    args+=(--library "$f")
  fi
done
python3 -I -B -W error "$p/verify.py" "${args[@]}" --jobs 1 --out "$scratch/native"
python3 -I -B -W error "$d/verify.py" "${args[@]}" --cache "$scratch/native" --out "$scratch/vacuum"
```

Set `native` and `sampling` to the existing output directories of successful native and sampling builds. This command compiles only the new modules and performs the combined audit.

```bash
python3 -I -B -W error "$d/verify.py" "${args[@]}" --cache "$native" \
  --sampling "$sampling" --out "$scratch/independent"
```

For the recorded check we additionally supplied `--recorded` with the existing build root, with a fresh audit destination. This reads the per-module source, object presence and log from the corresponding build trees, then runs the combined query. The existing sampling driver uses `Name.log` for individual modules. This driver writes `Namespace.Name.log` to distinguish the two `Gap` modules and accepts the older log layout for separate trees.
