# Replay of vacuum stress recognition

[Result](README.md) · [Driver](verify.py) · [Source digests](SHA256SUMS) · [Parent package](../lean_h1_vacuum_identification_20261230/REPLAY.md) · [Native build](../mass_gap_h1_native_point_transfer_20261228/REPLAY.md)

The entry is `VacuumStress.Gap`. The source base was `0549fd72677c5d98dece2409a19a43921983922f`. The two parent packages, the native driver and the 3,908 paths in its source list were unchanged at the integration base `bd9dfac973d48f06816c4630b7a06ebb4684dba9`.

## Verification on Linux x86-64 CPU

* The 17 new modules contain 61 theorems, 20 definitions and one abbreviation. All 82 queries passed individually under Lean 4.19.0, commit `6caaee842e94`, with `-j1 --trust=0`. The successful final individual invocations took 232.90 seconds in total with a maximum of 3,237,196 KiB RSS.
* The audit checked staged sources and recorded reports of 2,035 native dependencies. It reused those objects and the 11 local sampling and 26 vacuum identification modules, checking both supplements against their sources and reports.
* A separate process imported only the entry and queried all 247 declarations in the three supplements. It took 418.65 seconds with peak RSS of 3,201,652 KiB. The reports contain only standard axioms from the set `propext`, `Classical.choice`, `Quot.sound`.
* Isolated copies rejected a modified file, a missing query, a missing native dependency, an extra axiom, a disconnected module, a duplicate query and an unfinished proof. Report checks rejected a missing name, an unexpected axiom and a warning.

| Artifact | SHA-256 |
|---|---|
| Local source list | `92ed3e4036d3ad2377b5d6dee2f571f8e7bb577419dd5b185a1704649dc6011a` |
| Parent driver | `9ada81b9fea610a023de6d1726f87698bf4c44490841a698b53e72000bd6e071` |
| Parent list | `f38424ddb8ac5a3cb22d533dd525813259b9ae33d7746adc7e77f994f9dab172` |
| Combined query | `4bd1f969f19946a30026014ef1dcbb35f8dffa13744a7238c07c8f127542dfdd` |
| Combined log | `a764f22feaf01e16601c7db0f400af4085aa7e5565537d15cee427b2a85c3467` |

## Reproduction

Run in Bash at the repository root. Set `lean` to the absolute path of a Lean 4.19.0 executable. Set `math` to the matching built Mathlib checkout with its pinned dependencies. The first Python invocation is a lightweight source check. The other two build the entire native lock and the three supplements in topological order.

```bash
set -euo pipefail
d=n1/research/lean_h1_vacuum_stress_20261230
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
python3 -I -B -W error "$d/verify.py" "${args[@]}" --cache "$scratch/native" --out "$scratch/stress"
```

Set `native`, `sampling` and `vacuum` to the respective successful build trees for native point transfer, local sampling and vacuum identification. This command compiles only the new modules and performs the combined audit.

```bash
python3 -I -B -W error "$d/verify.py" "${args[@]}" --cache "$native" \
  --sampling "$sampling" --vacuum "$vacuum" --out "$scratch/independent"
```

For the recorded check we additionally supplied `--recorded` with the existing build root, with a fresh audit destination. This reads the per-module source, object presence and log from the corresponding build trees, then runs the combined query. The existing sampling driver uses `Name.log` for individual modules. This driver writes `Namespace.Name.log` to distinguish the three `Gap` modules and accepts the older log layout for separate trees.
