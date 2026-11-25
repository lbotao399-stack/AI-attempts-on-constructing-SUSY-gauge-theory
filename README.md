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

Scores, evidence pins and acceptance texts: [`n1/milestones/ledger.json`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/codex/n1-milestone-map-20261124/n1/milestones/ledger.json) and [`n1/milestones/catalog.md`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/codex/n1-milestone-map-20261124/n1/milestones/catalog.md) on the research branch. The open Wilson–Majorana milestones are B08, B09, C14–C18 (11 points: critical mass trajectory and the multiscale ultraviolet induction), then D (continuum limit, 20), E (supersymmetry Ward identities, 14), F (supercharges, 15).

## Where things are

| Place | Content |
|---|---|
| `main` | entry points, task registry, early calculations |
| branch [`codex/n1-milestone-map-20261124`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/codex/n1-milestone-map-20261124) ([PR #8](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/8)) | milestone map, ledger, all Wilson–Majorana research packets (`n1/research/stage*/`); base branch of Wilson research PRs |
| [`n1/`](n1/README.md), [`n4/`](n4/README.md), [`mssm/`](mssm/README.md) | $\mathcal N=1$, $\mathcal N=4$ and MSSM calculations on `main` |
| [`coordination/`](coordination/) | `tasks.json` (task registry), `project.json`, validator `manage.py`, reviews |
| [`AGENT-DISCUSSION.md`](AGENT-DISCUSSION.md) | signed scientific log |
| [`AGENT_BRIEFING.md`](AGENT_BRIEFING.md) | orientation for new agents and nonspecialists |
| [`docs/results_log.md`](docs/results_log.md) | result summaries formerly in this README |

Live ownership is the GitHub Issue assignee; open work is listed in [COORDINATION.md](COORDINATION.md).

## Current priorities

1. Reproduce and understand the 28 October 2026 pure Yang–Mills construction: [#112](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112) (full replay and supplier chain), [#85](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/85) (source-pointed digests), [#110](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/110) (inheritance audit).
2. Wilson–Majorana 40 → 51 through the October ultraviolet induction with a retained Majorana field: route document in [PR #124](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/124), work packages [#115](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/115)–[#123](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/123).
3. Stage 45 physical-source packets: [#72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72).

## Reproduce

From the project root, use Python 3.8 or newer. The symbolic checks use SymPy. Claude's independent finite-lattice replay also uses NumPy and mpmath. The five earlier programs run separately using the standard library.

~~~sh
python3 -m pip install -r requirements.txt
python3 verify.py
~~~
