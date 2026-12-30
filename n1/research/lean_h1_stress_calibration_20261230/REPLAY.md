# Replay of three-setting stress calibration

[Result](README.md) · [Driver](verify.py) · [Source digests](SHA256SUMS) · [Parent package](../lean_h1_vacuum_stress_20261230/REPLAY.md) · [Native build](../mass_gap_h1_native_point_transfer_20261228/REPLAY.md)

The entry is `Calibration.Gap`. The source base was `09821f4c64d034af0dd6ca2d9fd92458e719d9f6`. The three parent packages, the native driver and the 3,908 paths in its source list were unchanged at the integration base `2a30203e6715951677ac42b23f6f817a1c83bb24`.

## Verification on Linux x86-64 CPU

* The 22 new modules contain 76 theorems, 21 definitions, one structure and one abbreviation. All 99 queries passed individually under Lean 4.19.0, commit `6caaee842e94`, with `-j1 --trust=0`. The successful final individual invocations took 294.47 seconds in total with a maximum of 3,239,872 KiB RSS.
* The audit checked staged sources and recorded reports of 2,035 native dependencies. It reused those objects and the 11 local sampling, 26 vacuum identification and 17 vacuum stress modules, checking all three supplements against their sources and reports.
* A separate process imported only the entry and queried all 346 declarations in the four supplements. It took 524.38 seconds with peak RSS of 3,205,840 KiB. The reports contain only standard axioms from the set `propext`, `Classical.choice`, `Quot.sound`.
* Isolated copies rejected a modified file, a missing query, a missing native dependency, an extra axiom, a disconnected module, a duplicate query and an unfinished proof. Report checks rejected a missing name, an unexpected axiom and a warning.

| Artifact | SHA-256 |
|---|---|
| Local source list | `94fd44e82b8db84528dba5751c6929e35b511f24ac35e52cc824752e351433de` |
| Parent driver | `59a01c25ed5f9675ff6a310a47cd0442bc1d18512a6aa5e7caf7101d71f4c291` |
| Parent list | `92ed3e4036d3ad2377b5d6dee2f571f8e7bb577419dd5b185a1704649dc6011a` |
| Source, object and report manifest for 76 modules | `51ddd8c3663b884dc9a0ee30118df7b3b49b35f2db7d21c515be41b78cd7c767` |
| Combined query | `11a723808d66df193584fd9271d43f22bbc336f67103098cb2a3fd8df6eef017` |
| Combined log | `e4791c62a9d1e8ea5aa6bd7018532c7befc96ef3523e00c301e5545d0af44517` |

These digests identify this run. A source rebuild can produce different object bytes. The recorded mode hashes the files it actually uses. The fresh import checks the declarations in those objects.

## Reproduction

Run in Bash at the repository root. Set `lean` to the absolute path of a Lean 4.19.0 executable. Set `math` to the matching built Mathlib checkout with its pinned dependencies. The first Python invocation is a lightweight source check. The other two build the entire native lock and the four supplements in topological order.

```bash
set -euo pipefail
d=n1/research/lean_h1_stress_calibration_20261230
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
python3 -I -B -W error "$d/verify.py" "${args[@]}" --cache "$scratch/native" --out "$scratch/calibration"
```

Set `native`, `sampling`, `vacuum` and `stress` to the respective successful build trees for native point transfer, local sampling, vacuum identification and vacuum stress. This command compiles only the new modules and performs the combined audit.

```bash
python3 -I -B -W error "$d/verify.py" "${args[@]}" --cache "$native" \
  --sampling "$sampling" --vacuum "$vacuum" --stress "$stress" --out "$scratch/independent"
```

For the recorded check we additionally supplied `--recorded` with the existing build root, with a fresh audit destination. This reads the per-module source, object presence and log from the corresponding build trees, then runs the combined query. The existing sampling driver uses `Name.log` for individual modules. This driver writes `Namespace.Name.log` to distinguish the four `Gap` modules and accepts the older log layout for separate trees.
