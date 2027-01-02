# Reading the article after the Step 22 reduction

On 30 December 2026 a fresh GPT-6 reader received the [article source
and table at 7e958aa62](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/7e958aa62187c293baa94044c5a5abf1d67488c0/paper)
and just the twenty question strings. OpenAI Codex compared the answers
with the [fixed key](../questions.json). This is a test of readability.
It is independent of the [earlier reading of the typeset article](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639#issuecomment-8228899782).

## Answers before correction

| Item | Reader's answer, condensed | Where |
|---|---|---|
| 1 | SU(2) with one massless Majorana gluino in the real adjoint of dimension three. | §1, 01 |
| 2 | Neither uniqueness of the continuum limit nor a mass gap. Vacuum uniqueness is a separate target within sectors. | §1 |
| 3 | Select $a_n,g_n\to0$ and $L_n\to\infty$, with field renormalizations. Take a cutoff subsequence at fixed period, then a subsequence of periods. Prescribe a small coupling at fixed length. The final argument uses almost every coupling in a smaller interval. | §1, 13–15, 30a |
| 4 | A probability average. Almost every sector should have positive energy, Poincaré covariance, a unique translation-invariant vacuum up to multiples, local cyclic fields, interaction and supercharges satisfying the algebra and annihilating the vacuum. The discrete chiral symmetry can exchange sectors. | §1, 20–21 |
| 5 | The two chiral gluino bilinears and the field strength times the gluino, traced in color. | `1–2 |
| 6 | The free composite already has a nonzero connected two-point function. Also exclude every nonzero pure power limit and require failure of antisymmetrized Wick factorization of a curvature–gluino four-point function. The input estimates remain open. | Theorem (c), 22 |
| 7 | Constrain each plaquette to the cutoff. Positive type enters the reflection argument. There is a finite shift of $\beta$ and a change above dimension four. Universality is unproved. | §2 |
| 8 | $D=(1+\gamma_5\operatorname{sign}H)/2$, with Wilson mass $-1$, antiperiodic in all four directions. The periodic twist is auxiliary. | §2, 30a |
| 9 | $\operatorname{Pf}(CD_m)$ up to a factor depending only on the number of gluino sites per direction. | §2 |
| 10 | On the support, orient at $m=1$. Positive for $0<m\le1$, nonnegative at zero, possibly zero at a zero mode. The massless partition function is positive. The text gives no claim above one. | 03 |
| 11 | The center acts trivially on the adjoint and the mass bilinear is gauge invariant. The cited SU(5) matter admits no such mass. | §1, 11 |
| 12 | At angle $\pi/2$ the measure factor is $e^{-\mathrm i\pi\nu/2}=1$ since $\nu\in4\mathbb Z$ under the stated conditions. The blocked chiralities acquire $\mathrm i,-\mathrm i$, so the mass is odd. | 04, 11 |
| 13 | Leading decrease $6\log b/(8\pi^2)$ with $6=22/3-4/3$. A bounded term and accumulated errors growing more slowly than the step count are allowed. | 12 |
| 14 | Remove dimensions at most four. The old interaction contracts, the generated terms are bounded, higher terms lose at least a factor $b^{-1/2}$ up to a constant in the proposed expansion. | 08 |
| 15 | **Incomplete.** Exact positivity of the physical lattice functional is unknown. Compare with a positive auxiliary integral to obtain the lower bound $-\delta(a)\to0$ for fixed data and positive limiting normalized partition function. The notes treat another lattice. | 05, 18 |
| 16 | The regulator breaks supersymmetry. Correct the current and variations to absorb derivatives and equations of motion. Higher terms should vanish at separation. Contact terms need a consistent choice. | §5, 24–27 |
| 17 | Matrix elements on the common domain. For general fixed time smearing the surface term grows in norm. The notes use special radius-dependent complex profiles. The article marks two extensions open. | 28 |
| 18 | Stress-tensor flux generates translations. The coefficient two in the mixed anticommutator fixes the modulus, positivity fixes the sign of the translation coefficient, the phase is conventional. | 23a, 26 |
| 19 | 01–04, 06, 07, 11, 24. Step 6 uses deterministic ratio three. Step 7 uses separately normalized averages. Step 8 must compare them. | §6, table, 06–07 |
| 20 | A written proof for this lattice or, where marked, for the different lattice of the notes under stated hypotheses. Gaps include the two missing inputs to 22. AI authors and reviewers, no human expert review. | §2, §6, table |

## Why item 15 lost a point

The answer omits the obstruction. In the [series for the sign](../regulator.md)
a power of degree $2k+1$ can reach $2k+1$ time steps. The series has
no finite range uniform in the period. [Positivity of the auxiliary
integral](../reflection.md) uses the nearest-neighbor Wilson generator.
The [finite-time comparison](../fock.md) also has a gauge-dependent
scalar. The sign of the limiting reflected form needs control of this
scalar and the change in the interacting weight.
