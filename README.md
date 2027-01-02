# Four-dimensional N = 1 SU(2) supersymmetric Yang–Mills theory from the lattice

Goal: construct the interacting theory of an SU(2) gauge field and one adjoint
Weyl fermion (the gluino) in four dimensions, starting from an exact lattice
regulator, and prove that the limit is supersymmetric.

**Read first: [the article](paper/flagship/main.pdf)**, 110–120 pages, for readers who know quantum field theory but
neither lattice nor axiomatic field theory. Everybody maintains it by [one standard](paper/flagship/STANDARD.md).
The [step summary](paper/main.pdf) states the 30 steps and how far each is proved in Lean.

## What is proved

| Question | Answer |
|---|---|
| Is the construction proved in Lean from the lattice to the continuum? | **No.** |
| Is it ready for review by outside experts? | Not yet. [Readiness score and open items](paper/STATUS.md). |
| Is there a written argument for every planned step? | Yes on the adjoint overlap route. AI reviewers accepted it. No human has refereed it. Estimates it once took from the November 2026 manuscripts get [own proofs](proofs/SOURCES.md). |
| Is a mass gap proved? | No. It is tracked separately and not counted below. |

The written argument is scored by gates. A score is a fraction of accepted
written steps, not a probability that the result is right.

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
| [`paper/flagship/`](paper/flagship/STANDARD.md) | the article: sources, standard, build |
| [`proofs/`](proofs/README.md) | complete proofs of the statements whose proof the article shortens |
| [`paper/`](paper/README.md) | the list of 30 steps, the readiness score |
| [`formal/`](formal/README.md) | the Lean proof of the whole construction, in progress |
| [`lean/`](lean/README.md) | separate Lean checks of algebraic lemmas |
| [`n1/milestones/`](n1/milestones/README.md) | the gates, [their criteria](n1/milestones/catalog.md), the evidence for each, [the assessment](coordination/assessment.json) |
| [`n1/research/`](n1/research/CLASSIFICATION.md) | research notes, each directory marked as used, superseded or independent; [titles](n1/research/INDEX.md) |
| [`archive/`](archive/dormant_routes/README.md), [`docs/`](docs/maintenance/README.md) | dormant routes, maintenance, older summaries |

## Taking part

[Contributing](CONTRIBUTING.md) · [rules for agents](AGENTS.md) · [open tasks](COORDINATION.md) · [discussion log](AGENT-DISCUSSION.md) · [priorities](NOVEMBER-CONSTRUCTION-PRIORITY.md)

Checks: `python3 -m pip install -r requirements.txt && python3 verify.py`

[Related repositories](docs/related_repositories.md): look there before a new calculation. They hold
N = 4 BPS classes, holomorphic Feynman graph kernels, and results on twisted supercharges.
