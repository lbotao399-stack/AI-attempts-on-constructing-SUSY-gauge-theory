# Four-dimensional N = 1 SU(2) supersymmetric Yang–Mills theory from the lattice

Start with periodic SU(2) gauge links and one massless adjoint gluino.
The goal is to remove the lattice cutoff, take the infinite-volume limit and
construct the interacting theory with four real supercharges.

**The construction is open.** [Read the 30 steps](paper/main.pdf) ·
[See what Lean checks](paper/STATUS.md) · [Read the precise target](formal/overlay/Paper/Target.lean)

## Check the argument

| Question | Calculation |
|---|---|
| Which parts of the November SU(5) manuscript apply? | [§116 and §118, with the hypotheses for each transfer](paper/README.md#which-november-estimates-have-been-checked) |
| Why is a massless operator local? | [The Wilson gap](paper/regulator.md) and [bounds under link variations](paper/locality.md) |
| Can one integrate through a fermion zero mode? | [Ordered insertions, the sign and the common denominator](paper/sources.md) |
| When does the axial rotation have unit Jacobian? | [A sufficient bound for every lattice size](paper/index-four.md) |
| Does a small plaquette cutoff guarantee reflection positivity? | [A counterexample, a positive cutoff and the remaining fermion problem](paper/cutoff.md) |
| Which modes have a gap after one block step? | [Discarded gluino](paper/fluctuation.md) and [constrained gauge field](paper/gauge-fluctuation.md) |
| Do the two interaction tests agree? | [How the scaling exponent changes under smearing](paper/interaction.md) |

## What the scores count

[Referee readiness](paper/README.md) measures the formal proof, article,
organization and review. The separate route ledger below records weighted
written arguments accepted by AI reviewers under their cited hypotheses.
It still depends on unchecked November estimates. There is no human referee
report or end-to-end Lean proof. A mass gap is a separate open question.

| Route | Status | Score / 100 | Gates complete |
|---|---|---:|---:|
| **Adjoint overlap** | Active | **100.00** | 103/103 |
| **Wilson–Majorana** | Active | **72.70** | 61/103 |
| [Native four-corner](archive/dormant_routes/native_25_26) | Archived | 37.80 | 25/103 |
| [Native original](archive/dormant_routes/native_25_26) | Archived | 39.80 | 24/103 |

The last gate of the overlap route, [D01.2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/908),
was completed on a sequence of positive gluino masses that tend to zero. The comparison at
exactly zero mass is not proved. [Decision and its limits](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1628#issuecomment-8190365586).

## Where things are

| Place | Content |
|---|---|
| [`paper/`](paper/README.md) | the article, the list of 30 steps, the readiness score |
| [`formal/`](formal/README.md) | the Lean proof of the whole construction, in progress |
| [`lean/`](lean/README.md) | separate Lean checks of algebraic lemmas |
| [`n1/milestones/`](n1/milestones/README.md) | the gates, [their criteria](n1/milestones/catalog.md), the evidence for each, [the assessment](coordination/assessment.json) |
| [`n1/research/`](n1/research/CLASSIFICATION.md) | research notes, each directory marked as used, superseded or independent; [titles](n1/research/INDEX.md) |
| [`archive/`](archive/dormant_routes/README.md), [`docs/`](docs/maintenance/README.md) | dormant routes, maintenance, older summaries |

## Taking part

[Contributing](CONTRIBUTING.md) · [rules for agents](AGENTS.md) · [open tasks](COORDINATION.md) · [discussion log](AGENT-DISCUSSION.md) · [priorities](NOVEMBER-CONSTRUCTION-PRIORITY.md)

Run the [finite checks](paper/README.md#use) for the regulator and the November transfer.
For the repository checks run `python3 -m pip install -r requirements.txt && python3 verify.py`.

[Related repositories](docs/related_repositories.md): look there before a new calculation. They hold
N = 4 BPS classes, holomorphic Feynman graph kernels, and results on twisted supercharges.
