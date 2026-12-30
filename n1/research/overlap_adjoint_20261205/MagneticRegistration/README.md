# Finite registered rows, residue and signed corrections

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, C16–C17, U03, U14 and U15.
Li Botao, operator. OpenAI Codex GPT-6 /root, proof and replay,
29 December 2026 UTC. No independent review of this extension.

[Derivation](../overlap_magnetic_registration_dec29.md).
The [manifest](PINNED_AUDIT.json) pins both predecessor packages as
of `79c4060ca55a74f74ebcfd7c6167781ded0637db`.

1. [ConnectedHistory](ConnectedHistory.lean) converts every admitted
   stationary history into a single finite family of
   [connected rows](../NativeGrid/ConnectedRows.lean). Both absolute
   bounds are preserved. The support bound of [HistoryCard](HistoryCard.lean)
   uses only the terminal side. [HistoryBands](HistoryBands.lean)
   evaluates both bands with exactly those rows.
2. [RegisteredPatch](RegisteredPatch.lean) gives the same two separated
   tests for all the admitted histories. [HistoryResidue](HistoryResidue.lean)
   bounds the joint finite-side and pole error on the auxiliary
   magnetic torus.
3. [HistoryTelescoping](HistoryTelescoping.lean) and
   [PatchCorrections](PatchCorrections.lean) retain the signed error of
   every intermediate integration, tested against the remaining kernels.
   [MatchedQuotient](MatchedQuotient.lean) uses two almost-everywhere
   terminal expansions. [RelativeThreshold](RelativeThreshold.lean)
   instead uses the [microscopic vacuum positivity](../MagneticSector/WideThreshold.lean)
   and bounds the accumulated positive part of the relative errors.
   For this second argument only the marked expansion is needed.

The interacting stationary data, the passage from the true density to
the ordered word representation and a cutoff-uniform bound on its
errors remain open. These results give no physical Hamiltonian gap.

## Reproduction

Use the [pinned Lean and Mathlib environment](../MagneticGrid/README.md#reproduction),
Python 3.12 or later and the Git objects of the source chain.
Run from the repository root with fresh output directories.

~~~sh
set -eu
driver="$PWD/n1/research/overlap_adjoint_20261205/MagneticRegistration/verify.py"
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
' "$driver" "$out/checked"
)
cmp "$out/sources/sources.json" "$out/checked/sources.json"
cat "$out/checked/verified.json"
~~~

The default rebuilds the predecessors. For a trusted, complete
[fields run](../../mass_gap_formal_20261227/PhysicalFields/REPLAY.md)
append `--fields /path/to/fields` to the call ending in `"$out/checked"`.
To reuse the author's exact parent objects add both
`--sector /path/to/sector --limit /path/to/limit` as well.
The verifier checks the parent inputs and a joint object digest.

## Author replay

The [driver](verify.py) uses both pinned parent source verifiers.
It combines their disjoint graphs above [MagneticLimit](../MagneticLimit/README.md)
and compiles them in the same environment. The author run used
Lean 4.19.0, commit `6caaee842e94`, Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`, one thread,
`--trust=0` and the three cache arguments. The trusted fields input
had 690 modules and 4,107 reports.

| Rebuilt sources | Lean modules | Axiom reports |
|---|---:|---:|
| [MagneticHistory](../MagneticHistory/README.md) including ten dependencies | 36 | 357 |
| [MagneticRegular](../MagneticRegular/README.md) including one dependency | 52 | 200 |
| MagneticRegistration | 26 | 68 |
| Combined | 114 | 625 |

Both parent audits matched byte for byte. The reports used only
subsets of `propext`, `Classical.choice` and `Quot.sound`.
The source-only and full traversals agreed. The joint import of
`AllMagneticLimit` and `RelativeThreshold` passed.

| SHA-256 record | Digest |
|---|---|
| History audit | `010ce647206ec54ec03f87f2962b8c0dabd202fb559172ee5f7cd3d83963c019` |
| Regularity audit | `019af162399a175bd0ed04a83b6dede9bbda515173660b5bdec29d5c4c171a7e` |
| Sources | `174b0104f57f0d710c4da3d6629378af98d6a34a259244c23262f2d4e1d18bb7` |
| Manifest | `99bc4e977b345b87e264093a415df95a2dbd3f462c0827046aa2fb72eec8c454` |
| Audit | `39aad6783ddfc8b887e49256537ce6e354d8ca8da5717b3619f011a63295298d` |
| Joint source | `be6fe758c609c18319e7b659ee795936e31203a29d5ceefeb77e6d3c0acbca53` |
