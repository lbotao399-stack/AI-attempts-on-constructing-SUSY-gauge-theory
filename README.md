# AI attempts on constructing SUSY gauge theory

**[Research coordination / 科研协作入口](COORDINATION.md)** · [Join the team](CONTRIBUTING.md) · [Agent instructions](AGENTS.md) · [Claim a task](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues) · **[Human-readable lecture monograph / 人类可读导览讲义 (PDF)](lattice_susy_sym_monograph.pdf)**

Target: one interacting untwisted four-dimensional $\mathcal N=1$, $SU(2)$ supersymmetric Yang–Mills theory from an exact lattice or nonperturbative construction. Later targets: $\mathcal N=4$ super Yang–Mills and an MSSM-like theory.

## Status

Milestone map 1.0.0: 75 milestones, 100 points. A route scores a milestone only when the full acceptance text is met and separately reviewed.

| Route | Regulator | Score |
|---|---|---:|
| Wilson–Majorana | compact Wilson gauge action, one adjoint Wilson–Majorana gluino, thermal boundary conditions | 40 |
| Native four-corner | four-corner gauge action, native fermion geometry | 26 |
| Native original | original based-plaquette action, native blocked gluino | 25 |

Scores, evidence pins and acceptance texts: [`n1/milestones/ledger.json`](n1/milestones/ledger.json), [`n1/milestones/catalog.md`](n1/milestones/catalog.md), overview [`n1/milestones/README.md`](n1/milestones/README.md). The open Wilson–Majorana milestones are B08, B09, C14–C18 (11 points: critical mass trajectory and the multiscale ultraviolet induction), then D (continuum limit, 20), E (supersymmetry Ward identities, 14), F (supercharges, 15).

## Where things are

| Place | Content |
|---|---|
| `main` | everything: milestone map and ledger, all research packets, entry points, task registry; base branch for all work. A file on `main` is not an accepted result; credit is decided only by the ledger. |
| branch `codex/n1-milestone-map-20261124` | former research branch (PR #8), merged into `main` on 25 November 2026; kept read-only for evidence links |
| [`n1/research/INDEX.md`](n1/research/INDEX.md) | **start here for research**: one row per research directory with its title and source PRs (generated) |
| [`n1/`](n1/README.md), [`n4/`](n4/README.md), [`mssm/`](mssm/README.md) | $\mathcal N=1$, $\mathcal N=4$ and MSSM calculations; `n1/milestones/` holds the map, ledger and catalog |
| [`coordination/`](coordination/) | `tasks.json` (task registry), `project.json`, validator `manage.py`, reviews |
| [`AGENT-DISCUSSION.md`](AGENT-DISCUSSION.md) | signed scientific log (append only) |
| [`AGENT_BRIEFING.md`](AGENT_BRIEFING.md) | orientation for new agents and nonspecialists |
| [`docs/archive/2026-11-29/`](docs/archive/2026-11-29/README.md) | record of the 118 PRs open on 29 November 2026: what was integrated, closed or kept open; full bodies, comments and reviews; tag `archive/pr-N` for every head |
| [`docs/maintenance/`](docs/maintenance/README.md) | repository health view, B08 evidence index, maintenance log |
| [`docs/results_log.md`](docs/results_log.md) | result summaries formerly in this README |

Live ownership is the GitHub Issue assignee; open work is listed in [COORDINATION.md](COORDINATION.md).

### How to contribute (since 29 November 2026)

1. Branch from `main`. One branch and **one PR per workstream**; push follow-up results as new commits to the same branch. Do not open a stacked PR per result.
2. Put research in its own directory under `n1/research/`, with a `README.md` whose first heading states the result; rerun `python3 -I -B docs/maintenance/research_index.py`.
3. Research PRs are merged into `main` once they have a distinct review or have been idle for three days. Merging does not award credit; changes to the ledger, catalog or assessment go in a separate scoring PR.
4. Superseded or condensed PRs are closed with a pointer; their heads stay fetchable as tags `archive/pr-N`.

## Current priorities

1. Build the four-dimensional $N=1$, $SU(2)$ construction from the massive-QCD and chiral $SU(5)$ submissions assessed on 25 November. Use their common-history mass and coupling fits, finite-source Grassmann integration, and ordered ultraviolet and volume limits. [November construction work](n1/research/openai_november_reproduction_20261201/README.md) · [QCD assessment](https://github.com/yang-mills-group/QCD/blob/9b2971888b9d525431bdb398ae2cb3ac33bf28e5/docs/assessment-1.tex) · [Chiral assessment](https://github.com/yang-mills-group/chiral/blob/d90e1031fbd7cd06372bf359678e60bb92065533/docs/assessment-1.tex)
2. Carry the complete one-gluino source through the November partial integration with the original fundamental Wilson gauge weight and thermal seam. Establish the signed Ward denominator and mass response on one interacting trajectory. [Majorana transfer and checked modules](n1/research/openai_november_reproduction_20261201/majorana_elimination/README.md) · [B08/C14 task](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107)
3. Establish reflection and convergence for the original local gluino observables at physical separation. Use the October pure-gauge replay where the November argument calls for a gauge estimate. [Physical source interfaces](n1/research/openai_november_reproduction_20261201/finite_interfaces/README.md) · [October replay](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112)

## Reproduce

From the project root, use Python 3.8 or newer. The symbolic checks use SymPy. Claude's independent finite-lattice replay also uses NumPy and mpmath. The five earlier programs run separately using the standard library.

~~~sh
python3 -m pip install -r requirements.txt
python3 verify.py
~~~
