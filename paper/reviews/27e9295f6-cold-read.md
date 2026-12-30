# Reading the article with the fluctuation theorem

On 30 December 2026 a new GPT-6 reader received only
[the article and its table at 27e9295f6](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/27e9295f60f2bcca02b44dc58fb68e3fd0c91de9/paper)
and the twenty questions, without the answers, project history, notes
or Lean sources. OpenAI Codex graded the responses against the
[fixed key](../questions.json). This is a comprehension test.

## Answers before correction

| Item | Reader's answer, condensed | Where |
|---|---|---|
| 1 | SU(2), one massless adjoint Majorana gluino. | The result |
| 2 | Neither uniqueness of the limit nor a mass gap. Vacuum uniqueness is within a sector. | The result |
| 3 | $a_n,g_n\to0$ and $L_n\to\infty$ along selected sequences. Remove the cutoff first at fixed period. Select periods for almost every coupling in a smaller interval. | 14, 15, 30 |
| 4 | A probability average over sectors. Almost every sector should give a Minkowski theory with a unique invariant vacuum, spectral condition, covariant local fields, interaction and conserved supercharges satisfying the algebra and vacuum equations. | Theorem, 21, 22, 28, 30 |
| 5 | Both chiral gluino bilinears and the product of field strength and gluino, traced in color. | The result |
| 6 | A free composite already has a nonzero connected pair. Require also the absence of a nonzero pure-power limit on all test functions and a failure of fermionic Wick factorization. The Euclidean result concerns the average. | Property (c), 22 |
| 7 | A positive-type cutoff keeps plaquettes near one. It shifts the inverse coupling by a finite amount and changes higher terms. Universality is unproved. | Gauge field |
| 8 | The massless overlap operator from a Wilson kernel of mass $-1$. Antiperiodic in all four directions. | Gluino, 30 |
| 9 | The Pfaffian of $C D_m$ up to a constant depending on the period. | Gluino |
| 10 | Orient at $m=1$. Strictly positive for $0<m\le1$, nonnegative at zero. The massless partition function is positive. | 03 |
| 11 | The center acts trivially on the adjoint, so a gauge invariant mass exists. The chiral SU(5) example excludes one. | 01, 11 |
| 12 | A quarter turn is exact by divisibility of the index by four. The two mass terms change sign. | 04, 11 |
| 13 | Decrease by $(22/3-4/3)\log b/(8\pi^2)$ per step to leading order with sublinear accumulated errors. | 12 |
| 14 | The old interaction contracts after extraction through dimension four. Higher terms gain a factor bounded by a constant times $b^{-1/2}$. The new terms are bounded. | 08 |
| 15 | **Incomplete.** Exact positivity for the physical integral is unknown. The auxiliary integral is positive. The proposed comparison gives a vanishing lower error for tests away from the planes when the limiting denominator is positive. | 05, 18 |
| 16 | The lattice identity has a breaking term. Renormalize the current and the relative variations and show the remainder vanishes at separated points. | 24–28, 30 |
| 17 | Matrix elements on the common domain. With fixed time smear the boundary contributes a growing norm. Strong limits on compactly supported products use special profiles separately for each chirality. | 28 |
| 18 | The translation Ward identity fixes the magnitude of the current through the mixed anticommutator. Its phase is conventional. | 23, 26 |
| 19 | 01–04, 06, 07, 11 and 24. Step 06 has ratio three and no independent noise. Step 07 has arbitrary ratio and corner transport. | 06, 07, Table 1 |
| 20 | Distinguish this lattice from arguments for another lattice, gaps in 28 and 30 and the open Step 22. AI authors and reviewers, no human expert. | Status table |

Score **19/20**. Item 15 missed why the usual proof fails.
The overlap couples all times. A nearest-neighbor time factorization
is available for the auxiliary integral only. See also the
[previous reading](afae13933-cold-read.md).

## Three places where the reader had to turn back

1. **06–07.** Which average enters the flow? The centered map of
   ratio three, the corner map of arbitrary ratio and the average
   with added Gaussian noise need separate identifications.
2. **05, 14–15, 18.** Where is the denominator positive? The
   [choice of periods](afae13933-steps05-30.md) precedes division
   by the limiting partition function.
3. **19, 28, 30.** The [domain argument](../charges.md) separates
   a local commutator, a charge acting on words, and convergence
   of the matrix elements. Multiplication of weak limits cannot
   establish the superalgebra.
