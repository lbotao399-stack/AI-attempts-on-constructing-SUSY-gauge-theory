# Periodic Taylor matching and the four magnetic modes

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305). Task overlap-adjoint-20261205, C16–C17, U03 and U14.
Li Botao, operator. OpenAI Codex GPT-6 /root, proof and replay,
29 December 2026 UTC. No independent review of this extension.

[Derivation](../overlap_magnetic_history_dec29.md).
The [manifest](PINNED_AUDIT.json) binds the 26 local sources and ten
stationary modules at `6ee5a2038812bce0b781bab5b3d7a113ee52cf5d`.
The verifier adds the listed axiom queries to the imported sources
after checking their original bytes.

- [RegisteredHistory](RegisteredHistory.lean) specifies the free
  end envelopes, ordinary curl row, link derivative and two generated
  coefficient bounds. [GraphIteration](GraphIteration.lean) constructs
  both recurrences for every prefix and chooses the width and delays.
- [StationaryTaylor](StationaryTaylor.lean) states the inputs on the
  original residuals. [MovingInverse](MovingInverse.lean) and
  [FreeCompressionLimit](FreeCompressionLimit.lean) construct the
  moving inverse from the free inverse. [QuadraticCancellation](QuadraticCancellation.lean)
  eliminates the possible linear term in the second residual.
- [FittedMagneticPatch](FittedMagneticPatch.lean) gives
  `TaylorHistory.fitted`, `fitted_terminal` and `fitted_patch`.
  A single separated pair works on the admitted terminal magnetic
  patch, uniformly over histories satisfying the inputs. The estimates
  do not construct those histories from the interacting gauge law or
  bound the full normalized physical integral from below.

## Reproduction

Use Python 3.12 or later, the pinned Lean and Mathlib environment
of [MagneticGrid](../MagneticGrid/README.md#reproduction) and the
Git objects for the pinned sources. The run below uses new output directories.

~~~sh
set -eu
driver="$PWD/n1/research/overlap_adjoint_20261205/MagneticHistory/verify.py"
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
' "$driver" "$out/history"
)
cat "$out/history/verified.json"
~~~

To reuse a trusted complete [physical-fields run](../../mass_gap_formal_20261227/PhysicalFields/REPLAY.md),
append `--fields /absolute/path/to/fields` to the invocation
ending in `"$out/history"`. Check the provenance of the supplied
build independently. The default rebuilds the predecessors.

## Author replay

Lean 4.19.0, commit `6caaee842e94`. Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. The source-only pass and
the full build agreed. The trusted physical-fields input supplied
690 modules and 4,107 reports. The `--fields --sector --limit` build checked the full source chain
and a single digest of the compiled sector, limit and fields inputs.
It reused the author [sector](../MagneticSector/README.md) and
[limit](../MagneticLimit/README.md) builds and rebuilt
the 26 new modules and the ten pinned dependencies with one thread and
`--trust=0`. All 357 reports (305 local and 52 imported)
matched. The joint file imports `AllMagneticLimit` and `FittedMagneticPatch`.
To use the same cached parent objects, supply both `--limit /path/to/limit`
and `--sector /path/to/sector` together with `--fields /path/to/fields`.
Omit both parent flags to rebuild the parents.
The reports use only subsets of `propext`, `Classical.choice` and
`Quot.sound`. The joint import passed.

| SHA-256 record | Digest |
|---|---|
| Parent audit | `79f587b49df8f700bc8404b329eb04947897d0393e2256bf65b202215309237c` |
| Sources | `1cb19dad50944ee1e415d72c5f12dd88a438fcb62c04dd1be1d1b673469cd6c4` |
| Manifest | `97e15e39779c630867445574b6683e9219c544a30b24b988393ce05975fd6b46` |
| Audit | `010ce647206ec54ec03f87f2962b8c0dabd202fb559172ee5f7cd3d83963c019` |
| Joint source | `6af3c956ca3b84492a5c3a834de8369938c0307780283fadf42773728928800d` |
