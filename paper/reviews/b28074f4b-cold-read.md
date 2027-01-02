# Reading the 21-page version

On 30 December 2026 an independent GPT-6 reader saw only the
[article source and table at b28074f4b](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/b28074f4b86e95f47f00c28cc11098f62223bd4d/paper)
and the twenty [question](../questions.json) strings, without the
answers. OpenAI Codex graded the answers by the same key as in the
[preceding reading](f47e06da7-cold-read.md). The independent
[reading of the compiled article](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639#issuecomment-8230881215)
scored 20/20. This reading of the source scored 18/20.

## Answers before correction

| Item | Reader's answer, condensed | Where |
|---|---|---|
| 1 | SU(2), one massless Majorana gluino in the real adjoint. | 01 |
| 2 | Neither uniqueness of the continuum limit nor a mass gap. Uniqueness of the invariant vacuum within a sector is separate. | Theorem |
| 3 | $a_n\to0$, $L_n\to\infty$, $g_n\to0$, with renormalizations $Z_n$. Take the cutoff limit at fixed periods first, then increasing volumes and a diagonal sequence. | 13–15 |
| 4 | Probability average over vacuum sectors. Almost every sector should have positive-energy Poincaré covariance, a unique invariant vacuum, cyclic local fields, the interaction tests and conserved supercharges satisfying (d)–(e). | Theorem, 21 |
| 5 | $\operatorname{Tr}\lambda_L\lambda_L$, $\operatorname{Tr}\lambda_R\lambda_R$ and $\operatorname{Tr}F_{\rho\sigma}\lambda_\alpha$. | Theorem |
| 6 | A free gluino has a nonzero connected bilinear two-point function. Require no nonzero universal power limit and a violation of fermionic Wick factorization for the curvature–gluino four-point function. | 22 |
| 7 | The smooth positive-type cutoff bounds every plaquette deviation by $\varepsilon_0$. Perturbatively it shifts $\beta$ by a finite amount and changes operators above dimension four. Equality of limits with the pure Wilson action is unproved. | §2 |
| 8 | Overlap $D=(1+\gamma_5\operatorname{sign} H)/2$, Wilson mass $-1$, antiperiodic on all four axes. | 02 |
| 9 | $\operatorname{Pf}(CD_m)$ up to a constant depending on $N$, with $D_m=m+(1-m)D$. | 03 |
| 10 | **Incomplete.** Orient at $m=1$. Strict positivity for $0<m\le1$, nonnegativity at zero, allowing zero modes. The article is silent for $m>1$. | 03 |
| 11 | The center acts trivially on the SU(2) adjoint. The gluino mass is gauge invariant. The SU(5) center forbids all fermion masses in the comparison. | 01, 11 |
| 12 | $\alpha=\pi/2$ gives $e^{-\mathrm i\pi\nu/2}=1$ by index divisibility by four. The centered fields transform by $\mathrm i^{\gamma_5}$, reversing both masses. | 04, 11 |
| 13 | Per coarseward step the one-loop changes in $1/g^2$ are $-11\log b/(12\pi^2)$ and $\log b/(6\pi^2)$, totaling $-3\log b/(4\pi^2)$. Cumulative leading coefficient with errors. | 12 |
| 14 | After coupling and wave-function removal the inherited factor is $C_J/b+\epsilon_b(\widehat g)$. The quadratic term lacks an external $S_{s+1}$ and $p_s\widehat g\to0$. Choose large fixed $b$, then weak coupling. | 08 |
| 15 | **Incomplete.** Exact positivity is unknown at finite cutoff. An auxiliary integral has it. The comparison should give a vanishing negative error at fixed period and then positivity in both limits. | 05, 18 |
| 16 | The regulator breaks supersymmetry. Renormalize the current and variations, remove equations of motion at separated points and bound the higher terms by the marked flow. | 24–27 |
| 17 | Matrix elements on the Schwartz word domain. For fixed time smearing the vacuum norm can grow as $R^{1/2}$. Special complex time profiles concern a separate compact-word argument. | 28 |
| 18 | The mixed flux must generate translations with the factor two. Short-distance comparison and positivity fix a nonzero multiple and its sign. Stress normalization fixes the modulus. The phase is conventional. | 23, 26 |
| 19 | 01–04, 06, 07, 11 and 24. The text narrows the scope of 06 and 07. | Table |
| 20 | Written for this lattice, proved under the hypotheses of the different lattice in the notes, or partly unwritten. AI authors and reviewers. No human expert has checked it. | Table |

## What needs to be adjacent to the formulas

The sign statement is on the [support of the weight](../sources.md#why-the-denominator-is-nonzero).
Even with zeros at some fields, $Z_A>0$ by positivity on an open
neighborhood of the free field. The support restriction and
the integrated conclusion both went missing from item 10. In item 15
the reader missed the reason for the auxiliary problem. The [overlap
operator](../regulator.md) couples arbitrarily distant times, so the
[nearest-neighbor crossing proof](../cutoff.md#the-two-reflection-planes) does not apply to it.

The reader also requested precise scopes for the two [block maps](../README.md#how-to-check-the-finite-theory),
definitions of the projected norm, physical mesh and two endpoint
increments in Steps 8 and 12, the [direction of the charged basis
change](../interaction.md), and the
[unit integral of the time profile](../charges.md). Under rescaling
of the time profile the integrated current scales by the same factor.
