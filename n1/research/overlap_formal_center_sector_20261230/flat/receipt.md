# Local execution and AI review receipt

Task `overlap-formal-center-sector-20261230`, Issue #1655, scoped directory
`n1/research/overlap_formal_center_sector_20261230/flat/`.
The input is the main pin in [README](README.md), confirmed by fetching main.
The preloaded local branch `work` prevented creating a nested `work/…`
ref, so the isolated local branch is `issue1655/flat`. The output commit
is recorded in the external archive receipt to avoid self-reference.
The working environment clock read 2026-12-29 UTC. The directory retains
the issue's stated date.

## What ran

The GitHub connector was used for live #1655, #907, #1639 and the
November #268 handoff. Local inspection used the original pinned main files
and a disposable donor/port tree. The relevant shell operations were
as follows, starting in the preloaded repository.

```sh
git fetch --no-tags origin main f16318c1a7f9c442db24e901d70bd5e6a54a14a5
git switch -c issue1655/flat 2132234d97c878a75827fbc268fe8642d228f42d
git worktree add --detach /tmp/flatport f16318c1a7f9c442db24e901d70bd5e6a54a14a5
git clone --quiet --no-checkout --depth 1 https://github.com/yang-mills-group/OpenAI-chiral-20261115.git /tmp/flatdon
git -C /tmp/flatdon checkout 986dd35e0c0c930b90b0cd5886fb066ff7126be0
python3 -I /tmp/flatport/formal/port.py assemble /tmp/flatdon /tmp/flatassembled
curl -fsSL https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst -o /tmp/lean419.tar.zst
sha256sum /tmp/lean419.tar.zst
tar -C /tmp --zstd -xf /tmp/lean419.tar.zst
export PATH=/tmp/lean-4.19.0-linux/bin:$PATH
cd n1/research/overlap_formal_center_sector_20261230/flat
python3 -I -B check_flat.py
python3 -I -B replay.py --sources ../../../.. /tmp/flatport /tmp/flatdon /tmp/flatassembled > replay.txt
```

For a future replay if the donor's tip moves, fetch the exact donor
revision before checkout. The observed Lean archive SHA-256 was
`6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe`.
[replay.txt](replay.txt) gives the actual compiler invocations with the
temporary directory abstracted. The two builds used `-DwarningAsError=true`.
[axioms.txt](axioms.txt) contains all 27 theorem reports. The only
dependencies reported were `propext` and `Quot.sound`. Both
`FlatOperator.lean` and `FlatClasses.lean` are original sources.
The source comparison confirms three input commits and trees, 63 blob
IDs with content rehashes, and 26 assembled SHA-256 values including
the donor dependency manifest. This did not run a donor or port build.

The finite computation checked 4,096 signed quaternion quadruples,
the toron formula on sides 2, 4 and 32, a polynomial symmetric-square
intertwiner and all 16 one-color side-two seam matrices. Their
1,024 spin states are a collection of test blocks. An individual side-two
field has three of those blocks and 192 spin-color-site states.
Each block checks the real-space Wilson action against the complete
Fourier basis, the Hermitian square and positive sign branch, the
singular square and the massive determinant factor. The Pfaffian sign
uses the orientation argument. The cut check covers 10 directed partitions
of sizes 1 and 2 for the seven unordered cuts, both sides 2 and 4,
16,320 corrected faces and 626 distinct phase/wrap patterns with equal
matrix actions collapsed. The Schur coefficient uses symbolic spin
matrices and reduction by the defining quadratic for the positive root.
Only the proof supplies the analytic radius, all-side estimates and the
integrated lower bound.

Development corrections included a reserved Lean identifier, replacing
a finite-axis arithmetic tactic by a kernel-checked enumeration,
expanding polynomial identities before comparing and forcing an exact
rational Fourier normalization instead of Python scalar division.
Early failing drafts are excluded from the successful replay.

## Attribution and separate adversarial check

All agents here were OpenAI Codex in the GPT-6 family under Renko6626.
This is same-family internal AI work. No human or cross-family sign-off
is implied. The flat-lane coordinator wrote the main argument, source
mapping, `FlatClasses`, exact tests and replay. The local `diagnostics`
agent developed the two-link transverse deformation, Schur computation,
constants and Pfaffian estimate. The `operator` agent wrote
`FlatOperator`. The `locate` agent traced donor dependencies and
independently checked the deformation and its source scope.

For the independent calculation, `locate` recomputed the Schur coefficient
from $\mathcal R^2=A^\dagger A$, checked the sign, gap constant, collar,
the $-B_2$ insertion and product exponents in (1)–(6), and ran
`python3 -I -B check_flat.py`. The reviewer also reported a separate
floating diagnostic from rebuilding the full 192-dimensional side-two
matrix with a spectral decomposition at $t=2^{-12}$. Its maximum
operator-norm discrepancy in $S/t^2$ across ten splits was below
$2.68\cdot10^{-8}$. This different amplitude is only a diagnostic,
excluded from the exact replay and from the proof. For reproducibility the
coordinator separately implemented [dense_check.py](dense_check.py) and ran
`OPENBLAS_NUM_THREADS=1 python3 -I -B dense_check.py` with NumPy 2.3.5,
observing a maximum error of `2.6709831885715765e-08`. The diagnostic
does not resolve the tiny final amplitude in floating point.

| Reviewed item | SHA-256 at review |
|---|---|
| `FlatOperator.lean` | `61a44cb8cfdec55d306d68d2ff11739c8812310d96b46f31ff4db29a09e06b18` |
| `FlatClasses.lean` | `551acdf5188c056c8a1c4759e518d2ecaa3149606b2d24941c4bc9580f3289dd` |
| `check_flat.py` | `589a404d858df3da80be79c00cdf042fbbed4b1b9e77b67b3b5edd852ad614c3` |
| `README.md` | `b8b97a136faadcd6d49e35590f860c0dfd57e92fb8f0e27f67db4438ae271e82` |
| `bridge.md` | `8c958c0be7869c4b267c1eec2a818cdbde00cd721c4347559974931f3142b529` |
| `deformation.md` | `3b875cc8fd898936d551a3f31fb54531cff6f59168a57f4f2d7cf4c15e25c4fd` |

The reviewer requested the qualification “up to simultaneous conjugation”
in the toron-to-seam comparison. It has been added to `bridge.md`.
This receipt resolves the previously pending link. The scope review
does not cover any other lane or certify a shared port change.

## Integration boundary

Use the standalone modules together, in import order as in the replay.
To integrate in the port, use the supplied color equivalence and specialize
the scalar operations and diagonalization to the actual `Lat.frame`.
Replace any call to `Span.gap` by a newly proved measure-level supplier
appropriate to the target law. The pointwise shift in the bridge cannot
fill that slot. A separate proof would have to control the full measure,
the source hierarchy and normalization on the same trajectory. None of
the local work changes the formal project, article, index, ledger or remote.
