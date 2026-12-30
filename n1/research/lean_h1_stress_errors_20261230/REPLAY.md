# Replay of calibration with observation errors

[Result](README.md) · [Driver](verify.py) · [Source digests](SHA256SUMS) · [Parent package](../lean_h1_stress_calibration_20261230/REPLAY.md) · [Native build](../mass_gap_h1_native_point_transfer_20261228/REPLAY.md)

The entry is `StressNoise.Result`. The source base was `96ea1f0c5034886143a5879585b0c77b26ac118f`. The shared 3,968 dependency paths agreed with `59aa634163d79960ba1fa0b7b87b67da9df9ad9c`. The 24 calibration inputs (22 modules, source list and driver) come from the preceding commit of this workstream.

## Verification on Linux x86-64 CPU

* The 17 new modules contain 59 theorems, 31 definitions and one structure. All 91 queries passed individually under Lean 4.19.0, commit `6caaee842e94`, with `-j1 --trust=0`. The successful final invocations took 139.70 seconds in total and at most 3,241,320 KiB RSS.
* The audit checked the staged sources and reports of the 2,035 required native modules and reused their objects. The sources, objects and reports of the 11 sampling, 26 vacuum identification, 17 vacuum stress and 22 calibration modules matched the previous manifest. These 76 modules account for 346 earlier queries.
* A separate process imported the entry and queried all 91 new declarations. It took 51.67 seconds and 3,208,912 KiB peak RSS. Reports used only standard axioms from the set `propext`, `Classical.choice`, `Quot.sound`.
* Isolated copies rejected a modified file, a missing query, a missing native dependency, an extra axiom, a disconnected module, a duplicate query and an unfinished proof. Report checks rejected a missing name, an unexpected axiom and a warning.

| Artifact | SHA-256 |
|---|---|
| Local driver | `2cdf3d27156ba611e4473640b14cb275b326a603b26aa6a413bcc347fd31df6b` |
| Local source list | `2d9e5cc018e4e9992fa67f88a9f6a37a2f8e1acf39463fd1b157aec6a682f81b` |
| Parent driver | `0edcb5ff520ab1e8b4e61d46a4300d67b88f128d02680e18fe910d289fcb8880` |
| Parent list | `94fd44e82b8db84528dba5751c6929e35b511f24ac35e52cc824752e351433de` |
| Previous manifest for 76 modules | `51ddd8c3663b884dc9a0ee30118df7b3b49b35f2db7d21c515be41b78cd7c767` |
| Manifest for all 93 modules | `140755a9271921771f0839580a6570d34215f3f3831bd813cd1e1501bdae6fe6` |
| Combined query | `5a80ad6a1b016b7d5d072f811ee9fe7d396efb371f14b4c4c5d9610f2a7dc359` |
| Combined log | `e1c77cb744b6101157f2a561081d50827e29ee819a0e91fa6d3a2e96baff6745` |

These hashes identify the recorded run. Rebuilding elsewhere can change object bytes. The driver checks the optional parent manifest against the actual files used.

## Reproduction

Run in Bash at the repository root. Set `lean` to the absolute path of a Lean 4.19.0 executable. Set `math` to the matching built Mathlib checkout with its pinned dependencies. The first Python invocation is a lightweight source check. The other two build the entire native lock and the five supplements in topological order.

```bash
set -euo pipefail
d=n1/research/lean_h1_stress_errors_20261230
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
python3 -I -B -W error "$d/verify.py" "${args[@]}" --cache "$scratch/native" --out "$scratch/noise"
```

For an incremental run, set `native`, `sampling`, `vacuum`, `stress` and `calibration` to their successful build roots, and `calibrationAudit` to the calibration directory containing its verified manifest. The following command builds only the 17 new modules before the fresh import.

```bash
python3 -I -B -W error "$d/verify.py" "${args[@]}" --cache "$native" \
  --sampling "$sampling" --vacuum "$vacuum" --stress "$stress" \
  --calibration "$calibration" --parent-objects "$calibrationAudit/objects.tsv" \
  --out "$scratch/independent"
```

For the recorded check we also supplied `--recorded` with the existing noise build tree, with a fresh destination for the manifest and the import. The recorded mode validates the per-module sources and reports against their build trees, then runs the import. Separate old trees can use `Name.log`, while new builds use `Namespace.Name.log` to distinguish the different `Gap` modules.
