# Reading the revised abstract and the fifteen-page article

An independent GPT-6 reader received only the
[article](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/663efb84742e5284929ef9ba35b541e376ce7524/paper/main.pdf)
and [twenty prompts](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/663efb84742e5284929ef9ba35b541e376ce7524/paper/blind-questions.txt)
on 30 December 2026. OpenAI Codex compared the answers with the
[unchanged key](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/663efb84742e5284929ef9ba35b541e376ce7524/paper/questions.json)
after the reading. The PDF contains Table 1. The reader had no access
to the supplement, the key or previous readings.

**19/20.** Answers are condensed below. We retain the full answer on
reflection positivity. Question 7 asks about the perturbative change.
The reader gave both changes and the qualification on the continuum limit.

| Item | Answer | Pages |
|---|---|---|
| 1 | $SU(2)$ with one massless Majorana gluino in the adjoint. | 1 |
| 2 | Neither uniqueness of the continuum limit nor a mass gap. The target remains unproved. | 1–2 |
| 3 | Selected sequences $a_n\to0$, $L_n\to\infty$, $g_n\to0$. Cutoff subsequence at fixed period, then a subsequence of periods. Prescribe a small coupling at fixed length $\ell$. | 1–2, 8–9, 13 |
| 4 | Probability average over vacuum sectors. The target in almost every sector is a positive-energy local Poincaré-covariant theory with unique invariant vacuum up to scalar multiples and four real supercharges annihilating it. Interaction is open. | 1–2, 10–11 |
| 5 | $\operatorname{Tr}\lambda_L\lambda_L$, $\operatorname{Tr}\lambda_R\lambda_R$, $\operatorname{Tr}F_{\rho\sigma}\lambda_\alpha$. | 1 |
| 6 | The free bilinear already gives a nonzero connected pair. Exclude every finite nonzero pure-power distributional limit and violate fermionic Wick factorization in a curvature–gluino four-point function. | 2, 10–11 |
| 7 | $\eta$ confines plaquettes to $\|1-U_p\|\leq\varepsilon_0$. It shifts $\beta$ by a finite amount and changes higher-dimensional terms. Equality of continuum limits with the pure Wilson weight is unproved. | 3 |
| 8 | $D=(1+\gamma_5\operatorname{sign}H)/2$ with Hermitian Wilson mass $-1$. Antiperiodic in four directions. | 3 |
| 9 | $\operatorname{Pf}(CD_m)$ up to an $N$-dependent constant, with $D_m=m+(1-m)D$. | 3 |
| 10 | Orientation fixed at $m=1$, strict positivity for $0<m\leq1$ and nonnegativity at zero on the support of the gauge weight. The massless partition function is strictly positive. The stated proof stops at $m=1$. | 4 |
| 11 | The center acts trivially on the adjoint. The mass bilinear is gauge invariant. The $SU(5)$ center forbids every mass in the cited model. | 3, 7 |
| 12 | The index is a multiple of four, so the axial rotation at $\pi/2$ has unit Jacobian. The contact-subtracted mass bilinears change sign. | 4–5, 7 |
| 13 | Toward larger distances the leading decrease of $1/g^2$ is $(22/3-4/3)\log b/(8\pi^2)$. The two terms are gauge and gluino contributions. The correction over $n$ steps is sublinear. | 8 |
| 14 | Per-site bound $\delta_j/1000$. An input difference $\delta_{j+1}r$ becomes at most $\delta_jr/4$. Removing or forbidding dimensions through four leaves a gain bounded by a constant times $b^{-1/2}$. | 6–7 |
| 15 | **Incomplete.** “Exact reflection positivity at finite cutoff is unknown. The proposed lower bound on each fixed reflected quadratic form is $-\delta(a)$, with $\delta(a)\to0$. Exact positivity is intended in the limits.” | 5, 9, 14 |
| 16 | The exact lattice identity has a breaking term. Current coefficients and relative variations absorb total derivatives and equation-of-motion terms. Higher-dimensional terms must vanish at separated points. The vacuum needs zero energy density. | 11–13 |
| 17 | Matrix elements on the common domain. The boundary contribution grows in norm at general fixed time smearing. Special complex profiles depending on radius enter a separate strong limit. | 12 |
| 18 | The stress flux generates translations. The mixed anticommutator fixes the current modulus and positivity fixes the translation sign. The phase is conventional. | 10–12 |
| 19 | Receipt for 01–04, 06, 07, 11 and 24. The port of 08–10, 12 and 13 uses the other regulator and awaits current-source verification. | 1, 5–6, 13–14 |
| 20 | A proof for the article's lattice, a proof for the notes' other lattice under its hypotheses, or a known gap. AI authors and reviewers. No human expert review. | 13–14 |

## What the reader could not infer

Answer 15 omits the coupling of arbitrarily distant time slices by the
[overlap operator](../locality.md). Exponential decay alone gives no
positive decomposition across a time plane.

The reader had to compare the abstract with pages 6 and 13–14 to
distinguish a port from a checked theorem. Other obstacles were the
two choices of occupied space, the change of lattice and insertions,
the contraction and one-loop coefficients, the sector and continuation
estimates in Step 22, the time profiles in Step 28 and the change of
boundary conditions in Step 30. This test measures what can be recovered
from the article. It gives no evidence that these estimates hold.
