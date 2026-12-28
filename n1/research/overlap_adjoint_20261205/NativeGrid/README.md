# Native terminal projection and the signed four-column estimate

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305)
and [PR 1245](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1245).
Adjoint overlap, U14–U17. Li Botao, operator. OpenAI Codex GPT-6
/root, author and replay. No separate review of this extension.

[Proof and conventions](../overlap_magnetic_native_dec28.md).
This extends the [finite grid](../MagneticGrid/README.md) at
`fcd1a39985050fda176f1163f409ee2e381f1aad`. The 48 additional
imported modules come from
`40ea651f01f1267ad61529e469dc550c207950ab`.
Every source and its expected report is pinned in
[the manifest](PINNED_AUDIT.json).

- [Comparison](NativeCompare.lean) on all transported paths and
  [sampledBand](SampledBand.lean) derive the band data for the
  original axis average and a stationary graph with the stated bounds.
- [connected_graph](ConnectedRows.lean) obtains those bounds at
  the sampled links from a finite connected expansion.
  [connected_real](ConnectedRows.lean) states precisely when the
  reality average leaves the original entries unchanged.
- [Witness](NativeWitness.lean) includes the kernel of the
  half-overlap, the opposite block, the full complement, four missing
  columns, two compressions and one signed determinant.
  [reading_exists](PairedReading.lean) constructs both paired frames.
- [patch_result](PositivePatch.lean) fixes the frequency and patch
  before the final scale, and includes the undisplaced projection.
  It keeps the magnetic auxiliary box distinct from the physical box.
  The coefficient representation of the actual stationary history,
  the marked interacting integral and the continuum hypotheses in
  [GridGap](../MagneticGrid/GridGap.lean) are separate obligations.

## Reproduction

Use Python 3.12 or later and the toolchain in
[the grid instructions](../MagneticGrid/README.md#reproduction).
Ensure the Git objects for each pinned revision are present.
From the repository root use a new output directory.

~~~sh
set -eu
driver="$PWD/n1/research/overlap_adjoint_20261205/NativeGrid/verify.py"
out=$(mktemp -d)
python3 -I -B -W error "$driver" "$out/sources" --sources-only
(
  cd n1/research/mass_gap_formal_20261227
  lake env python3 -I -B -c '
import os, sys
from pathlib import Path
here = Path(".lake/build/lib/lean").resolve()
os.environ["LEAN_PATH"] = os.pathsep.join(
    p for p in os.environ["LEAN_PATH"].split(os.pathsep)
    if p and Path(p).resolve() != here)
os.execv(sys.executable, [sys.executable, "-I", "-B", "-W", "error", "-u", *sys.argv[1:]])
' "$driver" "$out/native"
)
cat "$out/native/verified.json"
~~~

The default command rebuilds the ancestors. A trusted complete
[physical-fields build](../../mass_gap_formal_20261227/PhysicalFields/REPLAY.md)
can be supplied by appending `--fields /absolute/path/to/fields`
to the driver invocation. The upstream driver checks the local hashes.
The origin of a local build must be established separately.

## Author replay on 28 December 2026 UTC

Lean 4.19.0 commit `6caaee842e94` and Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`, one Lean thread,
`--trust=0`. The source-only check and the build with `--fields`
agreed. The physical-fields build supplied 690 modules and 4,107
reports. The run rebuilt the 126 operator modules and 314 grid
modules. It then rebuilt 48 imported and 44 local modules with 270
and 206 reports respectively. The joint import of `AllMagneticGrid`
and `PositivePatch` passed. All new reports use only subsets of
`propext`, `Classical.choice` and `Quot.sound`.

| SHA-256 record | Digest |
|---|---|
| Grid audit | `659345130e3548f8417a4a13b2aad382c16c860b2040ab5056fbe84c2feb5b83` |
| Native sources | `530d35cfdf4f59d540012be91c341cefed62d7fb13646fa57488dab502bff902` |
| Native manifest | `559abd7f251e79b5efd2a0a32538c7f7ef60f9fded0c17d03d68f5502ccec0fc` |
| Native audit | `130e3b8251e10fa20e0b8748c84461b128ab38a5594c593bc2bff7a1fc5bd615` |
| Joint source | `b6aae23c6314befe214caaac7a90d2e76fd1f45e55098dfcb725927d991ef8d6` |
