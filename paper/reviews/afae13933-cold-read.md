# A new reader of the fourteen-page article

On 30 December 2026 a fresh GPT-6 reader read
[the source and the included table at afae13933](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/afae1393364570c776fac43c16b024592bed8796/paper)
in order. It then received just the questions in [the fixed test](../questions.json).
It had no project history, answer key, supplementary notes or Lean files.
OpenAI Codex graded the answers against the key. This test measures
comprehension only.

## Responses before correction

| Item | What the reader recovered | Article |
|---|---|---|
| 1 | SU(2) and one massless Majorana gluino in the real adjoint of dimension three. | The result |
| 2 | No uniqueness of the limit or mass gap. Vacuum uniqueness is within a sector. | The result |
| 3 | Along subsequences, $a_n,g_n\to0$ and $L_n\to\infty$. Remove the cutoff at fixed period first. The selected periods can depend on the reference coupling. | Theorem, 13–15, 30 |
| 4 | A probability average. Almost every sector should have the forward spectrum, unique vacuum, local covariant fields, interaction tests and unbroken supersymmetry. Coincidences are treated for the average. | Theorem, 21, 27 |
| 5 | Both chiral gluino bilinears and the field-strength times the gluino, traced in color. | The result |
| 6 | A free composite already has a nonzero connected pair. Also require no nonzero pure-power scaling limit and a failure of fermionic Wick factorization. Neither extra test suffices by itself. | Property (c), 22 |
| 7 | The cutoff restricts plaquettes near one. It shifts the inverse coupling by a finite amount and changes higher terms. Universality of the limit is unproved. | Gauge field |
| 8 | Overlap from the Hermitian Wilson kernel at mass $-1$. Antiperiodic on all four axes. Two fine links per hop. | Gluino |
| 9 | The Pfaffian of $CD_m$, up to a volume-dependent constant. Coefficients remain finite at zero modes. | 03 |
| 10 | On the support, orient at $m=1$. Positive for $0<m\le1$, nonnegative at zero. The massless partition function is positive. | 03 |
| 11 | The adjoint is neutral under the center and admits an invariant bilinear. Chiral SU(5) matter has no such mass. | 01, 11 |
| 12 | The quarter turn has phase one by index divisibility by four on the stated periods and plaquette range. Mass terms have chirality $2$ or $-2$. | 04, 11 |
| 13 | The mean decrease in $1/g^2$ is $(22/3-4/3)\log b/(8\pi^2)$ with sublinear cumulative corrections. | 12 |
| 14 | Higher-dimensional incoming terms lose at least a factor bounded by a constant times $b^{-1/2}$. The cluster expansion bounds the new terms. | 08 |
| 15 | **Incomplete.** Exact positivity is unknown. The proposed lower bound vanishes along the selected sequence, for separated tests and positive compensated denominator. The auxiliary theory has exact positivity. | 05, 18 |
| 16 | Lattice supersymmetry is broken. The proposed limit fits the current and the relative variation, keeps the contacts and controls the remaining breaking at separated points. | 24–27 |
| 17 | Matrix elements on the common domain. A surface term obstructs norm convergence with fixed time smearing. Complex profiles depending on the radius give a separate strong limit. | 28 |
| 18 | The stress tensor generates translations and fixes the magnitude through the mixed anticommutator. The phase remains conventional. | 23, 26, 30 |
| 19 | 01–04, 06, 11 and 24. The Lean block map has ratio three and omits the added noise of the flow. | Table 1, 06 |
| 20 | Written proofs for this lattice are distinguished from notes for a different lattice, known gaps and the open interaction step. All review is by AI. | What has been checked |

The result is **19/20**. Item 15 omitted the article's reason for
hesitation. The overlap couples different times, so the nearest-neighbor
argument for the auxiliary theory does not apply directly. This observation
does not establish a negative reflected form.

An [independent reading of the rendered article](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639#issuecomment-8224515273)
reported 20/20 for the same source revision. The score here uses the
responses above. The earlier [eleven-page reading](bf41dc2f4-cold-read.md)
remains attached to its own revision.

## Where the reader had to turn back

- **06.** The table says yes. Only the paragraph specifies the ratio and absence of added Gaussian noise.
- **21 and 27.** The operator argument passes to sectors. The prescription for coincident products still concerns the average.
- **30.** The index in one twisted plane and the flow estimates with twisted boundary conditions are separate requirements.
