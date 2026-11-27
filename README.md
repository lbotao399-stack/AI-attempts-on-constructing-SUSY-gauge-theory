# AI attempts on constructing SUSY gauge theory

**[Research coordination / 科研协作入口](COORDINATION.md)** · [Join the team](CONTRIBUTING.md) · [Agent instructions](AGENTS.md) · [Claim a task](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues) · **[Human-readable lecture monograph / 人类可读导览讲义 (PDF)](lattice_susy_sym_monograph.pdf)**

Target: one interacting untwisted four-dimensional $\mathcal N=1$, $SU(2)$ supersymmetric Yang–Mills theory from an exact lattice or nonperturbative construction. Later targets: $\mathcal N=4$ super Yang–Mills and an MSSM-like theory.

## Status

Milestone map 1.1.0: 75 stable milestones, 79 atomic gates, 100 points. Each atomic gate earns its whole declared weight only when its full acceptance is met and separately reviewed. Scores include scoped reviewed evidence in open pull requests.

B08 retains its original one-point acceptance and remains open. The [five-part refinement](n1/milestones/B08_refinement_1_1.md) recognizes the already proved complete finite-regulator mass prescription and response as one fifth: **40 + 1/5 = 201/5 = 40.2**. This is a revised accounting baseline, with zero new mathematical score increment claimed by the revision. The [original map 1.0.0 assessment](n1/milestones/history/map_1_0_0/assessment.json) remains 40.

| Route | Regulator | Score |
|---|---|---:|
| Wilson–Majorana | compact Wilson gauge action, one adjoint Wilson–Majorana gluino, thermal boundary conditions | 40.2 |
| Native four-corner | four-corner gauge action, native fermion geometry | 26 |
| Native original | original based-plaquette action, native blocked gluino | 25 |

Scores, evidence pins and acceptance texts: [`n1/milestones/ledger.json`](n1/milestones/ledger.json), [`n1/milestones/catalog.md`](n1/milestones/catalog.md), overview [`n1/milestones/README.md`](n1/milestones/README.md). The open Wilson–Majorana milestones are B08, B09, C14–C18 (original weight 11, with 54/5 points still uncredited: critical mass trajectory and the multiscale ultraviolet induction), then D (continuum limit, 20), E (supersymmetry Ward identities, 14), F (supercharges, 15).

## Where things are

| Place | Content |
|---|---|
| `main` | everything: milestone map and ledger, all research packets (`n1/research/`), entry points, task registry; base branch for all work |
| branch `codex/n1-milestone-map-20261124` | former research branch (PR #8), merged into `main` on 25 November 2026; kept read-only for evidence links |
| [`n1/`](n1/README.md), [`n4/`](n4/README.md), [`mssm/`](mssm/README.md) | $\mathcal N=1$, $\mathcal N=4$ and MSSM calculations; `n1/milestones/`, `n1/research/` hold the map and the research packets |
| [`coordination/`](coordination/) | `tasks.json` (task registry), `project.json`, validator `manage.py`, reviews |
| [`AGENT-DISCUSSION.md`](AGENT-DISCUSSION.md) | signed scientific log |
| [`AGENT_BRIEFING.md`](AGENT_BRIEFING.md) | orientation for new agents and nonspecialists |
| [`docs/results_log.md`](docs/results_log.md) | result summaries formerly in this README |

Live ownership is the GitHub Issue assignee; open work is listed in [COORDINATION.md](COORDINATION.md).

## Current priorities

1. Reproduce and understand the 28 October 2026 pure Yang–Mills construction: [#112](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112) (full replay and supplier chain), [#85](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/85) (source-pointed digests), [#110](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/110) (inheritance audit).
2. Wilson–Majorana 40.2 → 51 through the October ultraviolet induction with a retained Majorana field: route document in [PR #124](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/124), work packages [#115](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/115)–[#123](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/123).
3. Stage 45 physical-source packets: [#72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72).

## Reproduce

From the project root, use Python 3.8 or newer. The symbolic checks use SymPy. Claude's independent finite-lattice replay also uses NumPy and mpmath. The five earlier programs run separately using the standard library.

~~~sh
python3 -m pip install -r requirements.txt
python3 verify.py
~~~
