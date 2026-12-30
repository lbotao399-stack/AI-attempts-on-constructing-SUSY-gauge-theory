# Smooth zero modes and the auxiliary Dirac resolvent

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305). Adjoint overlap, U14.
Li Botao, operator. OpenAI Codex GPT-6 /root, author and replay,
29 December 2026 UTC. No independent review of this extension.

[Derivation](../overlap_magnetic_regular_dec29.md). Input `ae3440635784d00782ff093777e9a56336aede50`.
The [manifest](PINNED_AUDIT.json) binds 51 files here and
`XuGap.NativeMagneticSmoothPerturb947` from the input.

- [RegularStrong](RegularStrong.lean) gives the smooth representative
  of a locally integrable weak solution on the cover.
  [RegularPeriodTest](RegularPeriodTest.lean) and
  [RegularWeak](RegularWeak.lean) use the actual edge transitions
  to transfer the cube equation to every compactly supported test.
- [RegularKernel](RegularKernel.lean) identifies the weak kernel
  with the range of the reference projection in
  [MagneticLimit](../MagneticLimit/README.md).
  [RegularFour](RegularFour.lean) proves that the smooth kernel
  and the twice continuously differentiable kernel coincide
  and have complex dimension four.
- [RegularClosure](RegularClosure.lean) proves equality of the
  closed graph on the smooth core and the maximal weak graph.
  [RegularReduced](RegularReduced.lean) and
  [RegularBound](RegularBound.lean) give the reduced inverse
  and the resolvent estimate for $0<|z|<\epsilon/96$.

These statements concern the fixed magnetic operator. The stationary
history and the interacting physical Hilbert space require separate
arguments.

## Reproduction

Use Python 3.12 or later, the pinned Lean and Mathlib environment
of [MagneticGrid](../MagneticGrid/README.md#reproduction) and the
Git objects for the pinned sources. The run below uses new output directories.

~~~sh
set -eu
driver="$PWD/n1/research/overlap_adjoint_20261205/MagneticRegular/verify.py"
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
' "$driver" "$out/regular"
)
cat "$out/regular/verified.json"
~~~

To reuse a trusted complete [physical-fields run](../../mass_gap_formal_20261227/PhysicalFields/REPLAY.md),
append `--fields /absolute/path/to/fields` to the invocation
ending in `"$out/regular"`. Check the provenance of the supplied
build independently. The default rebuilds the predecessors.

## Author replay

Lean 4.19.0, commit `6caaee842e94`. Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. The source-only pass and
the full build agreed. The trusted physical-fields input supplied
690 modules and 4,107 reports. The `--fields --sector --limit` build checked the full source chain
and a single digest of the compiled sector, limit and fields inputs.
It reused the author [sector](../MagneticSector/README.md) and
[limit](../MagneticLimit/README.md) builds and rebuilt
the 51 new modules and the pinned dependency with one thread and
`--trust=0`. All 200 reports
matched. The joint file imports `AllMagneticLimit` and `RegularBound`.
To use the same cached parent objects, supply both `--limit /path/to/limit`
and `--sector /path/to/sector` together with `--fields /path/to/fields`.
Omit both parent flags to rebuild the parents.
The reports use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. The joint import passed.

| SHA-256 record | Digest |
|---|---|
| Parent audit | `79f587b49df8f700bc8404b329eb04947897d0393e2256bf65b202215309237c` |
| Sources | `0fad42fced20bb060e07e4e3b66a294dec22e8982d6a97da73c992856dd82e15` |
| Manifest | `562682d7b198a9f9affc91a1a3ce215d06ffab6bd1c7a0b0a357662dec53a880` |
| Audit | `019af162399a175bd0ed04a83b6dede9bbda515173660b5bdec29d5c4c171a7e` |
| Joint source | `5086a5ea34a8426da8209a12d09be8ea5c23146dc4e194459bba6a82843d7c68` |
