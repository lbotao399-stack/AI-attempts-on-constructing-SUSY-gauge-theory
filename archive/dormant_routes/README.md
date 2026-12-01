# Archived Dormant Routes and Side Explorations

Isolated from the active workspace on **1 December 2026** at owner request (parent `main` commit `c926bd73b20bfa10a629bcedb10db691760f4741`) so active collaboration focuses exclusively on the **Wilson-Majorana** four-dimensional untwisted $\mathcal{N}=1$ $\mathrm{SU}(2)$ supersymmetric Yang-Mills construction (together with the [2026-12-01 November fermionic construction priority](../../NOVEMBER-CONSTRUCTION-PRIORITY.md) and [`lean/`](../../lean/README.md) formal verification).

Nothing was deleted: every file was moved via `git mv` with full Git history preserved, historical ledger scores (`native_original`: 25/100, `native_corners`: 26/100) remain intact in [`n1/milestones/ledger.json`](../../n1/milestones/ledger.json), and all commit-pinned URLs remain immutable. See [`docs/archive/2026-12-01/README.md`](../../docs/archive/2026-12-01/README.md) for the complete archive record (including archived GitHub Issues and branch tags).

## Directory layout

| Archived path | Former active path | Route / role | Status |
|---|---|---|---|
| [`native_25_26/based_one_loop`](native_25_26/based_one_loop) | `n1/research/based_one_loop` | Native original (25/100): angular one-loop coefficients of the based-plaquette action | Archived / frozen |
| [`native_25_26/compact_reflection`](native_25_26/compact_reflection) | `n1/research/compact_reflection` | Native four-corner (26/100) & native original (25/100): negative reflected local gauge expectation obstruction | Archived / frozen |
| [`native_25_26/winding_density`](native_25_26/winding_density) | `n1/research/winding_density` | Native four-corner (26/100): compact winding correction for rigid supersymmetry ghosts | Archived / frozen |
| [`native_25_26/milestone25_20261124`](native_25_26/milestone25_20261124) | `n1/research/milestone25_20261124` | Native original & native four-corner: 25-point obligations | Archived / frozen |
| [`native_25_26/stage25_20261124`](native_25_26/stage25_20261124) | `n1/research/stage25_20261124` | Stage 25 native fine-fermion locality and physical source transfer | Archived / frozen |
| [`native_25_26/e01_native`](native_25_26/e01_native) | `n1/research/team_20261124/e01_native` | Native original (25/100): `E01` anisotropic spinor mixing basis (PR #26) | Archived / frozen |
| [`continuum_flow_170/functional_20261126`](continuum_flow_170/functional_20261126) | `n1/research/functional_20261126` | Non-lattice continuum Wilsonian functional RG exploration (Issue #170) | Archived / frozen |
| [`later_targets/n4`](later_targets/n4) | `n4` | Twisted four-dimensional $\mathcal{N}=4$ SYM side target | Archived / deferred |
| [`later_targets/mssm`](later_targets/mssm) | `mssm` | Chiral MSSM field-content and top-Yukawa side target | Archived / deferred |

## Replaying archived calculations

From the repository root:

```sh
python3 -I -B archive/dormant_routes/verify_archived.py
```

(Or pass `--include-archived` to the root `python3 verify.py --include-archived`.)
