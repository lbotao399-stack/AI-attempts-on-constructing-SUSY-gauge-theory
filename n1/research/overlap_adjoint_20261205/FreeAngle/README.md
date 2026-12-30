# Uniform inverse on the two occupied ranges

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Li Botao, operator. OpenAI Codex GPT-6 /root, 30 December 2026 UTC.
Adjoint overlap C16–C17, Xu U03–U04.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c449a7957e4eb68068ccabfe700c876afbed59f9).
[Derivation and constants](../overlap_free_angle_dec30.md).

| Lean source | Checked statement |
|---|---|
| [Alias](FreeAngleAlias.lean) | Centered digit bijection, exact grouping, upper and lower bounds on the filter |
| [Spin](FreeAngleSpin.lean) | Occupied graph, exact zero fiber, nonprincipal operator estimate |
| [Solution](FreeAngleSolution.lean) | Reconstruction of the empty coarse spin, surjectivity and uniqueness |
| [Bound](FreeAngleBound.lean) | Inverse bound linear in the block side and independent of the entering width |
| [Waves](FreeAngleWaves.lean) | Unitary alias transform with the original integer carries |
| [Fold](FreeAngleFold.lean) | Conjugation of both projections and the signed fourfold row |
| [Output](FreeAngleOutput.lean) | One change of basis for both summands, output equations and Hilbert norm |
| [Frame](FreeAngleFrame.lean) | Both inverse identities, both free Gram estimates and the curved isomorphism |

The free theorem uses all matching odd widths of the native smooth family.
The curved theorem assumes the stated plaquette, straight segment,
wave and graph bounds. The measured one-box family, integrated
stationary estimates and continuum gap remain open. No independent
review or score change is claimed.

## Reproduction

Use [the pinned toolchain](../MagneticGrid/README.md#reproduction),
Git objects and Python 3.12 or later. From the repository root use
a fresh destination.

~~~sh
set -eu
driver="$PWD/n1/research/overlap_adjoint_20261205/FreeAngle/verify.py"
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
cmp "$out/sources/donors.json" "$out/checked/donors.json"
cat "$out/checked/verified.json"
~~~

The default rebuilds the transitive closure of 607 donor modules
before the new modules. The optional argument
`--donors /path/to/objects` on the second invocation accepts only
the complete set of donor objects with the pinned aggregate digest.
The tree under that path must match the module names. The driver
resolves donor sources from the pinned Git tree in both modes.
Use the default when those exact objects are unavailable.

## Author replay

Lean 4.19.0 commit `6caaee842e94`, Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`, Python 3.13.
The author used `--donors` with the 590 pinned objects and 17 compiled
modules of [the signed cell replay](../SignedCell/README.md).
Both source traversals agreed. The eight new modules and their joint
import were rebuilt with `-j1 --trust=0 -DwarningAsError=true`.
All 259 individual reports and 25 joint queries passed. A second
parse verified the exact names, axiom sets, reports and source bytes.
Only `propext`, `Classical.choice` and `Quot.sound` were permitted.

| SHA-256 | Digest |
|---|---|
| Manifest | `308710bd1983365966a5d3d32361db95b3a6f4f4404496a7c555a3bf71751f69` |
| Sources | `59f743cd14ef248567422add113906d1461fce027404d92a88bca487c4286693` |
| Author audit | `3ed9b2292f7152b31baba185356657d9a7bed7db1f768bf937b6b477b671f693` |
| Donor sources | `0e8a4a7872040214a591459ae205b1b5ea6fcd05a84ce5d07fe7c4e95726591d` |
| Donor objects | `c9c6bee0cde2614b95cfefd0d1ffa4218ada03348e900a50de788311ceed75c1` |
