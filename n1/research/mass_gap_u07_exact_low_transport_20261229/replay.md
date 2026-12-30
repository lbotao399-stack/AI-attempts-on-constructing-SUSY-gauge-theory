# Replaying the finite implications

[Proof map](README.md) · [Verifier](verify.py) · [Input manifest](inputs.json)

Run from the repository root with Lean 4.19.0, commit prefix
`6caaee842e94`, on `PATH`. Use the packages in the pinned
[XuGap manifest](../mass_gap_formal_20261227/lake-manifest.json)
including Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
Build the required Mathlib objects or install their matching cache.
The verifier can use an equivalent Lake project via `--project PATH`.

## Pinned inputs

| Group | Revision | Modules | Reports |
|---|---|---:|---:|
| Physical overlap observer and dependencies | `af6c3a31a418c3cb5db46b4435b4d54227b8d883` | 22 | 174 |
| Finite and measured-word inputs | `1b61978bdb2bf2f1efd9f28c349be5e62a922969` | 99 | 730 |
| [Original measured positive sea](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1665) | `18406fd028a7b05ea74ceade39e4985f20850085` | 39 | 290 |
| Local proof modules | 310 theorems | 83 | 375 |
| Joint import clients | Repeat every local name | 10 | 375 |

The measured group can be read at the pinned blob IDs when absent
from the current checkout. If its files are present the verifier
requires the actual bytes to match. For a shallow clone or a checkout
predating the relevant integration, obtain the pinned trees if needed.

```sh
git fetch --no-tags origin af6c3a31a418c3cb5db46b4435b4d54227b8d883
git fetch --no-tags origin 1b61978bdb2bf2f1efd9f28c349be5e62a922969
git fetch --no-tags origin 18406fd028a7b05ea74ceade39e4985f20850085
cd n1/research/mass_gap_u07_exact_low_transport_20261229
python3 -I -B -W error verify.py --git --sources-only
python3 -I -B -W error verify.py --git --finite-only
python3 -I -B -W error verify.py --git --lean-only --jobs 2
```

The full Lean run uses a new temporary source and object tree for
the 253 invocations. It checks pinned Git blobs and SHA-256 hashes,
the closed import graph, local declaration inventory, toolchain,
Lake manifest and package revisions. Each module and joint client is
checked with `lean -j1 --trust=0`. All 1,944 named reports must match,
allowing only `propext`, `Classical.choice` and `Quot.sound`.
The clients each import every local module. Their reports are divided
into consecutive blocks of at most 40 names. `LEAN_REPLAY_TIMEOUT`
sets the process timeout in seconds, default 14400. A source-only run
checks the inventory and cannot establish the proof.

## Independent finite calculations

The scripts use Python's standard library and exact arithmetic.

| Script | Checks | Contents |
|---|---:|---|
| [check_recovery.py](check_recovery.py) | 1,215 | Null rows, arbitrary small positive singular values, normalization before the cut, clamping, model error and noise |
| [check_flat.py](check_flat.py) | 8,063 | Four-dimensional antiperiodic side six, all aliases, seven smoothing schedules, finite Gram, optimal hidden mixture |
| [check_marks.py](check_marks.py) | 65,819 | Complex circle models, whole eigenspaces, paired endpoints, unit flag, signed and adaptive comparisons |
| [check_local.py](check_local.py) | 2,556 | Noncommuting updates, singular outputs, failed histories, step dependence, seam signs, propagation and integrated prices |

The finite suite has 77,653 checks. The rational experiments
illustrate the finite maps. They do not approximate the distribution
of original gauge fields. The flat calculation uses the actual free
kinematics at one finite side.

## Analytic boundary

The Lean assertions about the path budget, exact recovery, iteration,
range, measurability and signed costs are finite implications.
The use of the earlier estimates to select a physical trajectory in
[Measured §4](measured.md), the polynomial approximation argument in
[Finite range §§2–4](local.md) and the general Fourier and perturbation
bounds in [Flat §§1–2](flat.md) are written proofs. Neither these
scripts nor their dependency reports constitute an independent
scientific acceptance of those analytic inputs.
