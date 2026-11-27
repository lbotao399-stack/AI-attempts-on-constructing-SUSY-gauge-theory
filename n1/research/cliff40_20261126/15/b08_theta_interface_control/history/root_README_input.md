# AI attempts on constructing SUSY gauge theory

**[Research coordination / 科研协作入口](COORDINATION.md)** · [Join the team](CONTRIBUTING.md) · [Agent instructions](AGENTS.md) · [Claim a task](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues) · **[Human-readable lecture monograph / 人类可读导览讲义 (PDF)](lattice_susy_sym_monograph.pdf)**

Target: one interacting untwisted four-dimensional $\mathcal N=1$, $SU(2)$ supersymmetric Yang–Mills theory from an exact lattice or nonperturbative construction. Later targets: $\mathcal N=4$ super Yang–Mills and an MSSM-like theory.

## Latest B08 continuation: the vacuum angle

**The requested 40.35 is not established. The accepted theta-zero Wilson score remains 403/10 = 40.3; the general-theta extension has no assigned construction score.** The [new reviewed packet](n1/research/cliff40_20261126/15/b08_theta_family/README.md) incorporates the user's coupling convention

\[
\tau=\frac{\theta}{2\pi}+\frac{4\pi i}{g^2}
     =\frac{\theta}{2\pi}+i\pi\beta
\]

through the full weight \(e^{i\theta Q(U)}\). Its declared integer charge preserves gauge and flat-center symmetry, gives exact two-pi periodicity, and retains every original gauge field and Majorana source coefficient. The physical adjoint Wilson operator and thermal spin structure are preserved. Matching this explicit rough-link extension to the interacting continuum theta theory remains open.

For \(\beta\ge4\), \(3\mid N\), \(N\ge36\), \(t=N/3\) and \(-1/(12N^4)\le m\le1/2592\), the complete source hierarchy has the joint mass, inverse-coupling and angle radii

\[
\frac1{769N^4},\qquad\frac1{32768N^4},\qquad\frac1{16N^4},
\]

with partition modulus at least \(854/1575\) of its real theta-zero base value. Every original source degree has explicit complete mixed derivative bounds at all orders. These are coefficientwise bounds on the stated tube; actual critical running-domain inclusion and the required renormalized source norm remain unproved.

The complete Ward identity retains the distributional contribution from charge interfaces. The original six readouts are even in theta and real at real parameters; determinant transport still requires an original absolute determinant margin. **52 declared exact checks** passed, including exhaustive complete source fixtures, with a separate read-only replay and attributed internal AI reviews. [Proofs, scope and verification](n1/research/cliff40_20261126/15/b08_theta_family/README.md#5-verification-and-acceptance).

The assessment and score table below retain their original theta-zero scope. Original B08 remains open; all criteria, weights and route states are preserved.

## Status

Milestone map 1.2.0: 75 stable milestones, 80 atomic gates, 100 points. Each atomic gate earns its whole declared weight only when its full acceptance is met and separately reviewed. Scores include scoped reviewed evidence in open pull requests.

B08 retains its original one-point acceptance and remains open. The [reviewed refinement](n1/milestones/B08_refinement_1_2.md) separates finite regular domains on one allowed simultaneous coupling family from the remaining conditioning on the actual critical domain. The new original running-domain theorem completes B08.2.1: **201/5 + 1/10 = 403/10 = 40.3**. Old evidence alone still scores 40.2 under this map; the accounting-only change is zero. The [previous map 1.1.0 assessment](n1/milestones/history/map_1_1_0/assessment.json) remains 40.2, and the [original map 1.0.0 assessment](n1/milestones/history/map_1_0_0/assessment.json) remains 40.

| Route | Regulator | Score |
|---|---|---:|
| Wilson–Majorana | compact Wilson gauge action, one adjoint Wilson–Majorana gluino, thermal boundary conditions | 40.3 |
| Native four-corner | four-corner gauge action, native fermion geometry | 26 |
| Native original | original based-plaquette action, native blocked gluino | 25 |

The [new scientific packet](n1/research/cliff40_20261126/15/b08_running_domain/README.md) also proves full-current faithfulness and polynomial complete mass/coupling response bounds, with no separate points. The absolute determinant conditioning, critical tuning, compatible interacting trajectory and required locality/full-source domain remain open.

**Further B08 progress toward 40.4:** the [new reviewed packet](n1/research/cliff40_20261126/15/b08_critical_control/README.md) proves a polynomial complex mass/coupling domain for the original physical normalization on the full signed cap, complete all-order current responses, and electric determinant control by the full-current Wronskian. Its exact counterexamples retain the missing absolute determinant conditioning and actual tuning obligations. No additional criterion is complete; **the accepted Wilson score remains 40.3**.

Scores, evidence pins and acceptance texts: [`n1/milestones/ledger.json`](n1/milestones/ledger.json), [`n1/milestones/catalog.md`](n1/milestones/catalog.md), overview [`n1/milestones/README.md`](n1/milestones/README.md). The open Wilson–Majorana milestones are B08, B09, C14–C18 (original weight 11, with 107/10 points still uncredited: critical mass trajectory and the multiscale ultraviolet induction), then D (continuum limit, 20), E (supersymmetry Ward identities, 14), F (supercharges, 15).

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
2. Wilson–Majorana 40.3 → 51 through the October ultraviolet induction with a retained Majorana field: route document in [PR #124](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/124), work packages [#115](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/115)–[#123](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/123).
3. Stage 45 physical-source packets: [#72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72).

## Reproduce

From the project root, use Python 3.8 or newer. The symbolic checks use SymPy. Claude's independent finite-lattice replay also uses NumPy and mpmath. The five earlier programs run separately using the standard library.

~~~sh
python3 -m pip install -r requirements.txt
python3 verify.py
~~~
