# Full local Ward coefficient conditioning

**Issue 146 / Cliff40-12; Wilson–Majorana; frozen gate C15.**
26 November 2026 UTC. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, odd_calendar agent.
Input main: `aac65b7e7e20d09d761487254c62fb962c06301c`.
Branch: `work/146-148-ward-coercivity`.

This packet proves a bounded result for using supersymmetry in the same
complete local extraction step. It retains all **68** local channels:
six masses, forty kinetic coefficients, twenty-one gauge coefficients,
and the vacuum. All four spinor positions, all three adjoint colors,
and the entire physical source/remainder functional remain.

## Exact result

The prescribed leading full-spinor Ward map has the following exact data.

| Complete coefficient problem | Map size | Rank | Quantitative statement |
|---|---:|---:|---|
| Gauge plus kinetic | 640 by 61 | 59 | All anchored differences have squared norm at most `13/48` times the full response squared norm; every difference has bound `3/32` |
| All masses | 96 by 6 | 6 | Response Gram matrix is exactly `24 I_6` |
| All channels with full color replication | 6624 by 68 | 65 | Vacuum, canonical normalization, and orientation-odd coefficient remain explicit |

The squared response norm is the entire invariant-color squared norm divided
by three; no color is selected. The two coefficient anchors are the
existing coefficient of `gamma_0 nabla_0` and normalized `(01,23)`
curvature coefficient. They remain terms of the exact functional.

[The proof](full_ward_coefficient_conditioning.md) displays all analytic
Gram block types and their inverses. It also proves the nonlinear
gauge-covariant completion of both null lists, retaining the complete
Clifford Fierz identity and the finite-lattice defects.

Its equation (23) translates the result into **original** gauge and
fermionic activity norms, including every `g^(-2)` and `g^(-4)` price.
Equation (24) gives an explicit sufficient corrected Ward budget for
a prescribed local forcing budget. The complete remainder response,
induced-versus-prescribed variation, original-source contacts, and
current/thermal/cover comparison must satisfy their stated bounds.

## What the packet does not supply

It does not turn a small Ward expectation into a local action-density
bound. It does not supply a physical Ward norm, a physical mass root,
an irrelevant remainder contraction, actual next-input admission, or
an all-depth cover theorem. The inherited cover theorem is a first-step
input. Later depths require the corresponding actual comparison.

The finite C13 extraction uses twenty quadratic and one quartic gauge
probe; it is not the bulk engineering extraction. A new exact negative
control uses the full covariant operator (21a), of bulk engineering
degree six, whose first finite quadratic probe is `-45/4`. Its finite
extracted gauge coordinates have nonzero low-order Ward response,
cancelled by the full remainder. This proves why that remainder price
is essential. The inherited clover control is independently replayed
and gives the nonzero orientation-odd quartic response `-13/128`.

This bounded advance does not satisfy the entire Issue 146 acceptance,
complete C15, or change a score. No Lean proof is claimed.

## Files and exact replay

- [full_ward_coefficient_conditioning.md](full_ward_coefficient_conditioning.md): complete proof, physical normalization, admission interface, and limits.
- [verify_ward_coercivity.py](verify_ward_coercivity.py): exact reconstruction and all negative controls.
- [ward_matrix_data.json](ward_matrix_data.json): all map entries, full color replication, exact inverse blocks, and all finite-probe control coefficients.
- [ward_coercivity_certificate.json](ward_coercivity_certificate.json): compact results and matrix-data hash.
- [source_registry.json](source_registry.json): eight immutable inputs, independently compared with the pinned GitHub blob IDs, and local SHA-256 checks.
- [CONTINUE.md](CONTINUE.md): remaining estimate and handoff.

From the repository root, with Python and SymPy available:

```sh
python3 -I -B n1/research/cliff40_20261126/12/ward_coercivity/verify_ward_coercivity.py --check
```

The author used Python 3.12.14 and SymPy 1.14.0. The command recomputes
the exact matrices, all Clifford and inverse identities, all three
colors, and the actual clover/probe controls. It also verifies source
bytes and requires byte equality of both generated certificates.

For intentional certificate regeneration only, use `--write` in place
of `--check`. This changes no source premise. The finite replay certifies
its displayed algebra; it does not establish the missing uniform
physical estimates. A separately attributed AI scope review accompanies
the enclosing submission.
