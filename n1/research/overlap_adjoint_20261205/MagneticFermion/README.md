# Complete centered transfer and a one-field magnetic comparison

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, C16–C17, Xu U03–U04 and U14–U18.
Li Botao, operator. OpenAI Codex GPT-6 /root, author and replay,
29 December 2026 UTC. [Proof and hypotheses](../overlap_magnetic_fermion_dec29.md).
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2ca93fa6260d0a4f10d4a8a58a898a9644dbbbf).
No independent review of the extension or scoring request.

- [Exterior](FermionExterior.lean), [transfer](FermionTransfer.lean)
  and [paths](FermionSmooth.lean) give rectangular substitution,
  the signed spin convention and the degree norm after the four box averages.
- [Integration](FermionIntegrated.lean) and [shared draws](FermionDraw.lean)
  start from the two original microscopic insertions. The tag in each
  kernel also selects its fermion transport. All degrees are kept.
- [Graph](FermionGraph.lean), [words](FermionWords.lean) and
  [estimates](FermionEstimates.lean) fix the graph phase, invert the
  exterior basis change, pass bounds through vector limits and cancel
  the reduced determinant at a single field.
- [Noise](FermionNoise.lean) and [recovery](FermionRecovery.lean)
  prove the exact link-density comparison and both physical cell
  factors. The [sector application](FermionSector.lean) assumes the
  two interacting coefficient bounds at a recurrent set of cutoffs,
  the physical comparison and the stated continuum data. The actual
  [unconditional gate](../../mass_gap_formal_20261227/COMPLETION.md)
  remains open.

## Reproduction

Use the [pinned environment](../MagneticGrid/README.md#reproduction)
with Python 3.12 or later and Git objects available. From the repository root
run the following with fresh output directories.

~~~sh
set -eu
driver="$PWD/n1/research/overlap_adjoint_20261205/MagneticFermion/verify.py"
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
To reuse the exact author objects also supply
`--sector /path/to/sector --limit /path/to/limit --local /path/to/local`.
Use the [local run](../MagneticLocal/README.md) that rebuilt all 130 modules.
The verifier checks the parent sources, audits and object digests.

## Author replay

Python 3.13, Lean 4.19.0 commit `6caaee842e94`, Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`,
`-j1 -DwarningAsError=true --trust=0`.
The 130-module local run, 675 reports, rebuilt the registered rows
over pinned limit, sector and physical-field objects. The following
run used all four cache arguments. Both source traversals agreed.

| Rebuilt input | Modules | Axiom reports |
|---|---:|---:|
| [Link kernel and eligibility](../../mass_gap_u13_actual_native_real_bond_tags_dec29/README.md) | 5 | 17 |
| New transfer and application | 11 | 287 |
| Joint import, two further link theorems | 1 | 2 |
| Total | 17 | 306 |

The joint import checked the two link theorems absent from the
original print list. All reports used only subsets of `propext`,
`Classical.choice` and `Quot.sound`.

| SHA-256 record | Digest |
|---|---|
| Parent audit | `e31c676d1e628d4a371dd16dca680917fc250e01204bed3b9cf488d360116c2e` |
| Sources | `c219e9b92d70c2e6d7480d0674f6eae691b1c591d994f2b8a5e84af727149ffd` |
| [Manifest](PINNED_AUDIT.json) | `ffbb27b07b3351317f86ecfd6e110d2153067316728533e26df63fe0de6c9a90` |
| Audit | `c19c460509f9088f0fc229d5a85d2cd7f80f759d74d6995fd2e8ee85d2aa62e7` |
| Joint source | `cca518b459c149f5196c9e2bec01d7fb9c6b2d537bfaf6513c8b9abe4250b7ce` |
