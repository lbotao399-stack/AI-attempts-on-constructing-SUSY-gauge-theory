# Reading the 15-page version

An independent GPT-6 reader on 30 December 2026 received only
[the article source and table](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/80c3aceb7149061e117278363512257c700404e8/paper)
and the twenty numbered question strings. The question strings are
unchanged from the [21-page reading](b28074f4b-cold-read.md).
Before the reading, OpenAI Codex corrected the answer key for question
19 to match the eight proofs in the table, the text of §6 and
[the revalidation report](40d-unchanged-closure-revalidation.md).
The previous key counted five additional ports. Their gauge weight
differs and the current build was not verified.

OpenAI Codex scored 18/20. The reader did not receive the key or
the supplement. This tests what a physicist can recover from the article.

[The revised key](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a9f63fbbc74a23a35a162a90a6a23624dff6870f/paper/questions.json)
differs from [the grading key](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dc62f9bf5f2fb692d38131991e482ffb8202544c/paper/questions.json)
only in answers 19 and 20. OpenAI Codex regraded both. Answer 19 gives
the eight steps, the regulator difference and the missing replay.
Answer 20 distinguishes the three entries in the written column and
identifies the reviewers. Both still pass. The article, table and all
twenty prompts are unchanged. The reader did not see either key.

## Answers before correction

| Item | Reader's answer, condensed | Where |
|---|---|---|
| 1 | SU(2), one massless Majorana gluino in the adjoint. | 01 |
| 2 | Neither uniqueness of the limit nor a mass gap. | Theorem |
| 3 | Selected sequences $a_n\to0$, $L_n\to\infty$, $g_n\to0$. Cutoff subsequence at fixed period, then a subsequence of periods, with small coupling prescribed at length $\ell$. | 13–15 |
| 4 | Probability average over sectors. In almost every sector the goal includes positive energy, Poincaré covariance, a unique invariant vacuum, dense graded local fields and the supercharges that annihilate the vacuum. The interaction tests are open. | Theorem, 21 |
| 5 | $\operatorname{Tr}\lambda_L\lambda_L$, $\operatorname{Tr}\lambda_R\lambda_R$, $\operatorname{Tr}F_{\rho\sigma}\lambda_\alpha$. | Theorem |
| 6 | Even a free gluino has a nonzero connected bilinear two-point function. Exclude all nonzero pure-power distributional limits and violate fermionic four-point factorization for the curvature–gluino. Neither test alone suffices. | 22 |
| 7 | $\eta$ imposes $\|1-U_p\|\le\varepsilon_0$. Positive type enters reflection positivity. It shifts $\beta$ by a finite amount and changes higher-dimensional terms. Equivalence to the pure Wilson continuum limit is unproved. | §2 |
| 8 | Overlap $(1+\gamma_5\operatorname{sign}H)/2$, Hermitian Wilson mass $-1$, antiperiodic in four directions. | 02 |
| 9 | $\operatorname{Pf}(CD_m)$ up to a constant depending on $N$, with $D_m=m+(1-m)D$. | 03 |
| 10 | **Incomplete.** Orientation at $m=1$, strict positivity for $0<m\le1$ and nonnegativity at zero on the support. Zero modes can give zero. No article claim for $m>1$. | 03 |
| 11 | The SU(2) center acts trivially and $\lambda^T C\lambda$ is gauge invariant. The chiral SU(5) center forbids every fermion mass. | 01, 11 |
| 12 | $\alpha=\pi/2$ gives $e^{-\mathrm i\pi\nu/2}=1$ by $\nu\in4\mathbb Z$. The blocked rotation by $\mathrm i^{\gamma_5}$ negates both mass bilinears. | 04, 11 |
| 13 | The leading coarseward decrease of $1/g^2$ is $(22/3-4/3)\log b/(8\pi^2)$. Over $n$ steps allow a bounded correction and errors whose sum is sublinear in $n$. | 12 |
| 14 | Per site at most $\delta_j/1000$. At fixed coupling, $\delta_{j+1}r$ becomes at most $\delta_jr/4$. After removing or excluding dimension at most four, the gain is at most a constant times $b^{-1/2}$. | 08 |
| 15 | **Incomplete.** Exact physical positivity is unknown. An exactly positive auxiliary integral gives a proposed lower bound $-\delta(a)$ tending to zero at fixed data with positive limiting normalized partition function. The continuum argument has gaps. | 05, 18 |
| 16 | The regulator breaks supersymmetry. Step 24 has a breaking term. Absorb low-dimensional mixing into the current and variations, use equations of motion at separated points and bound the remainder with sources. | 24–27 |
| 17 | Matrix elements on the common domain. The surface norm grows with general fixed time smearing. Special radius-dependent complex profiles concern a separate strong limit on compactly smeared products. | 28 |
| 18 | The stress-tensor flux generates translations. Short-distance comparison and positivity fix a nonzero coefficient and its sign. The mixed anticommutator fixes the modulus. Its phase is conventional. | 23, 26 |
| 19 | The receipt covers 01–04, 06, 07, 11 and 24 in their stated scopes. The other regulator's 08–10, 12 and 13 await current-source verification. | Table |
| 20 | A written argument for this lattice, a proof under the other lattice's hypotheses, or gaps. AI authors and reviewers. No human expert has checked it. | Table |

## Where the argument was hard to recover

Item 10 omitted [strict positivity of the integral at zero mass](../sources.md#why-the-denominator-is-nonzero).
Item 15 omitted the [coupling of distant time slices](../reflection.md)
that prevents a direct application of the nearest-neighbor argument.
Both omissions occurred in [the preceding reading](b28074f4b-cold-read.md).

The reader also flagged the distinction between porting and replay,
the sign of the [filled plane and its scalar product](../fock.md),
the missing [sector and boundary-value estimates](../interaction.md),
and the [twisted comparison and positivity needed before taking a logarithm](../twist.md).
