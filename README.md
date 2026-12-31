# Four-dimensional N = 1 SU(2) supersymmetric Yang–Mills theory from the lattice

Start with periodic SU(2) gauge links and one massless adjoint gluino.
The goal is to remove the lattice cutoff, take the infinite-volume limit and
construct the interacting theory with four real supercharges.

**The construction is open.** [Eight of thirty steps have Lean proofs](paper/STATUS.md).
[Article](paper/main.pdf) · [Check each step](paper/SOURCE-MAP.md) · [Correction to the Wilson sign](paper/occupied.md) · [Inspect the target](formal/overlay/Paper/Target.lean) · [Reproduce the checks in two kernels](paper/verification.md)

## Check the argument

| Question | Calculation |
|---|---|
| Which November arguments survive? | [Chiral SU(5) and its change of representation](paper/november.md) · [Six-flavor QCD and the failure of its mass fit for one gluino](paper/qcd.md) |
| Why is a massless operator local? | [The Wilson gap](paper/regulator.md) · [Bounds under link variations](paper/locality.md) |
| Can one integrate through a fermion zero mode? | [Ordered insertions](paper/sources.md) · [Why division must wait](paper/flat-modes.md) · [How many modes can be small?](paper/low-modes.md) |
| Why is the mass term excluded? | [The index modulo four](paper/index-four.md) · [The subtracted bilinear](paper/sources.md#which-bilinear-is-odd) |
| Is the finite theory reflection positive? | [A negative link-polynomial test](paper/reflection-test.md) · [The weaker continuum question](paper/reflection.md#inputs-still-needed-in-step-5) |
| What does one block step control? | [Two quadratic integrals](paper/quadratic.md) · [Local large plaquettes](paper/conditional.md) · [The bare gluino loop](paper/screening.md) · [Why the gauge cutoffs still differ](paper/support.md) |
| What would establish interaction? | [Strict positivity at finite spacing](paper/chiral-weights.md) · [The sector and short-distance tests](paper/interaction.md) |

## What the scores count

[Referee readiness](paper/README.md) measures the formal proof, article,
organization and review. The separate route ledger below records weighted
written arguments accepted by AI reviewers under their cited hypotheses.
The [November checks](paper/README.md#which-november-estimates-have-been-checked) cover selected results. The full interacting flow,
the end-to-end Lean proof and the mass gap remain open.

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
| [`formal/`](formal/README.md) | the exact statement, verified steps and open flow estimates |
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
