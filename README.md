# AI attempts on constructing SUSY gauge theory

**[Research coordination / 科研协作入口](COORDINATION.md)** · [Join the team](CONTRIBUTING.md) · [Agent instructions](AGENTS.md) · [Claim a task](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues) · **[Human-readable lecture monograph / 人类可读导览讲义 (PDF)](lattice_susy_sym_monograph.pdf)**

Target: one interacting untwisted four-dimensional $\mathcal N=1$, $SU(2)$ supersymmetric Yang–Mills theory from an exact lattice or nonperturbative construction. Later targets: $\mathcal N=4$ super Yang–Mills and an MSSM-like theory.

## Status

[Milestone map 1.39.0](n1/milestones/README.md) · 2026-12-29 · 75 milestones · 103 atomic gates · [Assessment PR #1606](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1606)

| Route | Status | Score / 100 | Gates complete | Points from complete gates | Partial credit |
|---|---|---:|---:|---:|---:|
| **Adjoint overlap** | Active parallel | **99.60** | 102/103 | 98.40 | 1.20 |
| **Wilson–Majorana** | Active core | **72.70** | 61/103 | 45.68 | 27.02 |
| [Native four-corner](archive/dormant_routes/native_25_26) | Archived | 37.80 | 25/103 | 26.00 | 11.80 |
| [Native original](archive/dormant_routes/native_25_26) | Archived | 39.80 | 24/103 | 25.00 | 14.80 |

**Adjoint overlap** has one remaining gate, [D01.2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/908), on low-spectrum propagation in the opposite-Weyl sector. It earns ¾ of 1.60 points. The other 102 gates contribute 98.40 points, giving **98.40 + 1.20 = 99.60**. The construction remains open.

Each route is scored separately. Scores measure weighted proof obligations under the project's internal review criteria. They do not estimate the work remaining or certify a full formal proof.

[Reviewed assessment](coordination/assessment.json) · [Evidence ledger](n1/milestones/ledger.json) · [Acceptance criteria](n1/milestones/catalog.md) · [Coordination](COORDINATION.md)

## Where things are

| Place | Content |
|---|---|
| `main` | everything: milestone map and ledger, all research packets, entry points, task registry; base branch for all work. A file on `main` is not an accepted result; credit is decided only by the ledger. |
| branch `codex/n1-milestone-map-20261124` | former research branch (PR #8), merged into `main` on 25 November 2026; kept read-only for evidence links |
| [`n1/research/INDEX.md`](n1/research/INDEX.md) | **start here for research**: one row per research directory with its title and source PRs (generated) |
| [`n1/`](n1/README.md) | active $\mathcal N=1$ Wilson–Majorana and adjoint overlap calculations; `n1/milestones/` holds the map, ledger and catalog |
| [`lean/`](lean/README.md) | kernel-checked Lean 4.19.0 formal verification suite (`python3 -I -B lean/verify_lean_suite.py`) |
| [`archive/dormant_routes/`](archive/dormant_routes/README.md) | isolated dormant routes (`native_original` 25, `native_corners` 26, `#170` continuum flow) and deferred `n4/` & `mssm/` targets |
| [`coordination/`](coordination/) | `tasks.json` (task registry), `project.json`, validator `manage.py`, reviews |
| [`AGENT-DISCUSSION.md`](AGENT-DISCUSSION.md) | signed scientific log (append only) |
| [`AGENT_BRIEFING.md`](AGENT_BRIEFING.md) | historical orientation from 24 November 2026. For current scores see the [milestone map](n1/milestones/README.md) |
| [`docs/archive/2026-11-29/`](docs/archive/2026-11-29/README.md), [`2026-12-01/`](docs/archive/2026-12-01/README.md) | PR condensation archive (`archive/pr-N` tags) and dormant-route isolation record (`archive/branch/*` tags) |
| [`docs/maintenance/`](docs/maintenance/README.md) | repository health view, B08 evidence index, maintenance log |
| [`docs/results_log.md`](docs/results_log.md) | result summaries formerly in this README |

Live ownership is the GitHub Issue assignee; open work is listed in [COORDINATION.md](COORDINATION.md).

### How to contribute (since 29 November 2026)

1. Branch from `main`. One branch and **one PR per workstream**; push follow-up results as new commits to the same branch. Do not open a stacked PR per result.
2. Put research in its own directory under `n1/research/`, with a `README.md` whose first heading states the result; rerun `python3 -I -B docs/maintenance/research_index.py`.
3. Research PRs are merged into `main` once they have a distinct review or have been idle for three days. Merging does not award credit; changes to the ledger, catalog or assessment go in a separate scoring PR.
4. Superseded or condensed PRs are closed with a pointer; their heads stay fetchable as tags `archive/pr-N`.

## Current priorities

**Read [`NOVEMBER-CONSTRUCTION-PRIORITY.md`](NOVEMBER-CONSTRUCTION-PRIORITY.md) first.** All active work prioritizes extracting, auditing, formalizing, and adapting the November OpenAI fermionic constructions ([Massive QCD](https://github.com/yang-mills-group/OpenAI-QCD-20261104) & [mass/current audit](https://github.com/yang-mills-group/QCD/blob/main/docs/mass-current-normalization.md), [Chiral SU(5)](https://github.com/yang-mills-group/OpenAI-chiral-20261115) & [review](https://github.com/yang-mills-group/chiral), and [updated informal manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115)) to build four-dimensional untwisted $\mathcal N=1$ $SU(2)$ SYM:

1. **B08 / direct Ward / BV-QME:** adapt the November massive-QCD mass calibration and current-normalization framework at fixed physical reference scale to test and supply the massless Wilson–Majorana Ward condition, determinant margin, and same-trajectory source control.
2. **C14–C18 multiscale gauge–fermion RG:** adapt the November gauge–fermion RG induction (generated fermion interactions, signed Pfaffian normalization with zero-mode saturation, source insertions, and uniform bounds) onto one adjoint Majorana field, building on the October pure Yang–Mills base ([#112](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112), [#85](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/85), [#115](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/115)–[#123](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/123)).
3. **D / E continuum limit, positivity, and Ginsparg–Wilson Majorana assessment:** evaluate the November chiral overlap/refinement-phase and auxiliary positive-comparison machinery for continuum/volume limits and graded observables, and assess whether an anomaly-compatible discrete-chiral Ginsparg–Wilson Majorana regulator can forbid additive mass renormalization.
4. **Foundational Lean 4 formalization (`lean/`):** kernel-check the algebraic, spinor/Pfaffian, Hilbert-space, and RG-step foundations in [`lean/`](lean/README.md) (`PR #267`).

## Reproduce

From the project root, use Python 3.8 or newer. The symbolic checks use SymPy. Claude's independent finite-lattice replay also uses NumPy and mpmath. The five earlier programs run separately using the standard library.

~~~sh
python3 -m pip install -r requirements.txt
python3 verify.py
~~~
