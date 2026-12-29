# One magnetic pair, finite rotation tests and a conditional gap

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, C16–C17 and XuGap U14–U18.
Li Botao, operator. OpenAI Codex GPT-6 /root, proof and replay,
29 December 2026 UTC. No independent review of this extension.

[Derivation](../overlap_magnetic_local_dec29.md).
The [manifest](PINNED_AUDIT.json) pins the registration inputs at
`bce718c60d71b846f010c6109ba862bd52e1c756`.

1. [MeshColumn](MeshColumn.lean), [MeshDelay](MeshDelay.lean)
   and [StableChoice](StableChoice.lean) fix two separated physical
   tests before the delay. [MeshError](MeshError.lean) and
   [MeshReading](MeshReading.lean) give the sign and the floor on
   each finite word truncation with one ordered frame.
2. [ExactBonds](ExactBonds.lean) and [MeshMatch](MeshMatch.lean)
   use the literal forward densities. The remaining marked input
   is one equality of patch integrals. [MeshQuotient](MeshQuotient.lean)
   and [MeshMass](MeshMass.lean) give the bound after division by
   the vacuum and both physical test integrals.
3. [FiniteOrbit](FiniteOrbit.lean) and [OrbitWeights](OrbitWeights.lean)
   recover the scalar with at most the dimension of the centered
   space plus one linear tests. [OrbitRows](OrbitRows.lean) and
   [OrbitLimit](OrbitLimit.lean) prove convergence from these
   comparisons, allowing unbounded contact coefficients.
4. [MeshScalar](MeshScalar.lean) and [MeshOrder](MeshOrder.lean)
   take the cutoff first, then the period. [LocalGap](LocalGap.lean)
   derives the real vacuum square, the vacuum projector and a
   common invariant-mass threshold in one sector. It assumes
   recurrent interacting expansions, the patch equality, the
   finite Ward comparisons and the stated physical continuum data.
   The [unconditional target](../../mass_gap_formal_20261227/COMPLETION.md)
   remains open.

## Reproduction

Use the [pinned Lean and Mathlib environment](../MagneticGrid/README.md#reproduction),
Python 3.12 or later and the Git objects of the source chain.
Run from the repository root with fresh output directories.

~~~sh
set -eu
driver="$PWD/n1/research/overlap_adjoint_20261205/MagneticLocal/verify.py"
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
To reuse the 114 [registration modules](../MagneticRegistration/README.md)
add `--registration /path/to/registration` after those three arguments.
The verifier checks the pinned inputs, objects, logs and parent audit.

## Author replay

The run used Python 3.13, Lean 4.19.0, commit `6caaee842e94`,
Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`,
`-j1 -DwarningAsError=true --trust=0` and all four cache arguments.

| Inputs | Lean modules | Axiom reports |
|---|---:|---:|
| MagneticRegistration, pinned replay | 114 | 625 |
| MagneticLocal, rebuilt | 16 | 50 |
| Combined | 130 | 675 |

The reports used only subsets of `propext`, `Classical.choice` and
`Quot.sound`. The source-only and full traversals agreed byte for byte.
The joint import of `AllMagneticLimit` and `LocalGap` passed.

| SHA-256 record | Digest |
|---|---|
| Registration audit | `39aad6783ddfc8b887e49256537ce6e354d8ca8da5717b3619f011a63295298d` |
| Sources | `44e9a860e654c9e5c0653f659c3aa63bd3bb8cf10a097e3940a117250c93d45d` |
| Manifest | `187d0e7cbe83d2d04868deac8a85eee71c912390bb2657b72540cb3374c757ac` |
| Audit | `e31c676d1e628d4a371dd16dca680917fc250e01204bed3b9cf488d360116c2e` |
| Joint source | `93c8661e3f3c77f45ed5df8538a36fcb769781df4094649b8fddb486993fed3e` |
