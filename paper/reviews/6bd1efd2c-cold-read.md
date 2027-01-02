# Reading the article with the tree term in Step 7

A new GPT-6 reader received only the [article and generated table at
6bd1efd2c](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6bd1efd2caecae8fc69281ea92b8634e07bde2ed/paper)
and the twenty questions on 30 December 2026. OpenAI Codex compared the
responses with the [fixed key](../questions.json). This tests what can
be recovered from the text. It does not certify the arguments.

## Answers before correction

| Item | Reader's answer, condensed | Where |
|---|---|---|
| 1 | SU(2) and one massless adjoint Majorana gluino. | §1 |
| 2 | Neither uniqueness of the limit nor a mass gap. Vacuum uniqueness is within a sector. | §1 |
| 3 | $a_n,g_n\to0$, $L_n\to\infty$. Take a cutoff subsequence at fixed period and prescribed small coupling at length $\ell$, then select periods. | Theorem, 13–15 |
| 4 | Average over a probability space. Almost every sector should have positive energy, Poincaré covariance, a unique invariant vacuum up to scalars, cyclic local fields, interaction and supercharges satisfying the algebra and annihilating the vacuum. Interaction remains open. | Theorem, 21 |
| 5 | The two chiral gluino bilinears and the field strength times the gluino, traced in color. | Theorem, §2 |
| 6 | A free composite has a nonzero connected two-point function. Require absence of a finite nonzero distributional power limit and failure of fermionic Wick factorization for a four-point function of the field strength times the gluino. | Theorem (c), 22 |
| 7 | Plaquettes stay within the cutoff. It shifts $\beta$ by a finite amount and changes terms above dimension four. Equivalence in the continuum is unproved. | §2 |
| 8 | $D=(1+\gamma_5\operatorname{sign}H)/2$ with Wilson mass $-1$. Antiperiodic in all four directions. | §2 |
| 9 | $\operatorname{Pf}(CD_m)$ up to a factor depending only on $N$, with $D_m=m+(1-m)D$. | §2, 03 |
| 10 | **Incomplete.** With orientation fixed at $m=1$, positive for $0<m\le1$, nonnegative at $m=0$. The massless partition function is positive. No sign assertion in the article for $m>1$. | 03 |
| 11 | The center acts trivially on the adjoint and the mass bilinear is gauge invariant. The SU(5) matter admits no center-invariant mass term. | §1, 11 |
| 12 | The rotation by $\pi/2$ has Jacobian $\exp(-\mathrm i\pi\nu/2)=1$ since $\nu\in4\mathbb Z$. The two blocked chiralities acquire $\mathrm i,-\mathrm i$, so the mass changes sign. | 04, 11 |
| 13 | The leading change is $-6\log b/(8\pi^2)$ with $6=22/3-4/3$. The error bound concerns accumulation over steps. | 12 |
| 14 | After extracting dimensions at most four, the old interaction contracts and the newly generated terms remain bounded. Higher terms lose at least a factor of order $b^{-1/2}$ with a fixed constant. | 08 |
| 15 | **Incomplete.** Exact positivity is unknown. The bound $-\delta(a)$ tends to zero for fixed data and a positive limiting normalized partition function, giving positivity in the limit. | 05, 18 |
| 16 | The regulator breaks supersymmetry. Correct the current and variations to absorb derivatives and equations of motion. Higher terms should vanish at separated points. Fluxes and contact terms give transformations and the algebra. This is incomplete. | 24–27, 29–30 |
| 17 | Matrix elements on the domain. The surface term grows in norm for general fixed time profiles. The notes use special radius-dependent profiles for compact supports. | Theorem (e), 28 |
| 18 | The stress-tensor flux generates translations. The mixed anticommutator has coefficient two. Positivity fixes the sign and the phase is conventional. | 23, 26, 30 |
| 19 | 01–04, 06, 07, 11, 24. Step 6 uses deterministic ratio three. Step 7 has separately normalized transported averages. Comparison is deferred to Step 8. | Table, 06–07 |
| 20 | A written argument for this lattice or, where marked, for the different lattice of the notes. Gaps mark unwritten parts. Step 22 is open. AI authors and reviewers, no human expert review. | §2, §6, table |

## The two missing qualifications

**10.** The sign assertion is pointwise on regular backgrounds. The
[cutoff and two-link estimate](../regulator.md) put the closed support
of the Wilson weight inside that set. The mass interval in the answer
is exactly the interval in the article. The missing hypothesis costs
one point.

**15.** The [series for the sign of the Wilson operator](../regulator.md)
contains paths of unbounded length in the time direction. Exponential
decay leaves couplings across the reflection plane at arbitrarily large
separations as the period grows. The nearest-neighbor reflection argument
therefore needs a separate comparison. This missing reason costs one point.

The reader also flagged the distinction between the leading change in
Step 12 and a one-step equality, and between statements about the two
lattice theories. Neither qualification changes the two marks above.
