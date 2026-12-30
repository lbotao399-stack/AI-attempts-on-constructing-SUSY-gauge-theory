# Reading the fixed-ratio argument

On 30 December 2026 an independent GPT-6 reader received only the
[article source and table at f47e06da7](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f47e06da7d664de3d56de25e3818814b3c7faccb/paper)
and twenty question strings. OpenAI Codex graded the answers against the
[fixed key](../questions.json), using the same requirements as in the
[earlier reading](6bd1efd2c-cold-read.md). This checks what the article
communicates. It does not certify any of its mathematical claims.

## Answers before correction

| Item | Reader's answer, condensed | Where |
|---|---|---|
| 1 | SU(2) with one Majorana field in the real three-dimensional adjoint. | 01 |
| 2 | Neither a unique continuum limit nor a mass gap. Uniqueness of the invariant vacuum within a sector is separate. | Theorem |
| 3 | Choose $a_n\to0$, $L_n\to\infty$, $g_n\to0$. First take cutoff subsequences at fixed periods, then a sequence of periods at a suitable coupling prescribed at length $\ell$. | 13–15, 30a |
| 4 | Average over vacuum sectors. In almost every sector one seeks local positive-energy Poincaré covariance, a unique vacuum up to scalar multiplication, interaction as in (c) and conserved supercharges satisfying the algebra and annihilating the vacuum. | 21 |
| 5 | $\operatorname{Tr}\lambda_L\lambda_L$, $\operatorname{Tr}\lambda_R\lambda_R$ and $\operatorname{Tr}F_{\rho\sigma}\lambda_\alpha$. | Theorem, §2 |
| 6 | The connected bilinear two-point function is nonzero even for a free gluino. Require no finite nonzero pure-power limit for all test pairs and a failure of antisymmetrized Wick factorization for the curvature–gluino four-point function. A generalized free field can have logarithms. A free composite can fail the second factorization. | 22 |
| 7 | Keep every plaquette within the stated bound using a smooth positive-type cutoff. It shifts $\beta$ by a finite amount and alters terms above dimension four. Equality of continuum limits is unproved. | §2, 02, 04, 05 |
| 8 | $D=(1+\gamma_5\operatorname{sign}H)/2$, Wilson mass $-1$, antiperiodic along all four axes. | §2, 02 |
| 9 | $\operatorname{Pf}(CD_m)$ times a constant depending only on $N$. | 03 |
| 10 | **Incomplete.** Orient at $m=1$. Positive for $0<m\le1$ and nonnegative at zero, possibly zero at zero modes. Positive massless partition function. | 03 |
| 11 | The center acts trivially and $\lambda^T C\lambda$ is gauge invariant. The SU(5) center forbids every mass for the matter in the comparison. | 01, 11 |
| 12 | The quarter-turn has Jacobian $e^{-\mathrm i\pi\nu/2}=1$ since $\nu\in4\mathbb Z$. After subtraction the two chiralities acquire $\mathrm i,-\mathrm i$. Either mass changes sign. | 04, 11 |
| 13 | Per step the gauge and gluino changes of $1/g^2$ have leading terms $-11\log b/(12\pi^2)$ and $\log b/(6\pi^2)$. The total over $N$ steps is $-3N\log b/(4\pi^2)+o(N)$. | 12 |
| 14 | After removing relevant local contributions the inherited norm contracts by $C_J/b+\epsilon_b(\widehat g)$. The new quadratic contribution has no factor $S_{s+1}$ and the higher polynomial loses another power of $\widehat g$. Choose $b$ large, then the coupling small. This is conditional. | 08 |
| 15 | **Incomplete.** Exact reflection positivity at finite cutoff is unknown. The auxiliary integral has it. Comparison should give a lower bound approaching zero from below for the physical forms. | 05, 18 |
| 16 | The lattice breaks supersymmetry. Absorb low-dimensional terms into the current and variations, use equations of motion away from contacts and show the remainder vanishes. Consistent contacts and the charge construction are further steps. | 24–27 |
| 17 | Matrix elements on the common domain. Fixed time smearing can give growing boundary norm. Special complex smearings depending on the radius yield a restricted strong limit. The full domain remains open. | 28 |
| 18 | The stress-tensor flux generates translations. Positivity fixes the sign. The coefficient two in the mixed anticommutator fixes the modulus. The phase is conventional. | 23, 26 |
| 19 | 01–04, 06, 07, 11, 24 with scope qualifications on 06 and 07. | Table |
| 20 | Written for this lattice, written under the hypotheses of the different lattice in the notes, or partly unwritten according to the entry. AI systems wrote and reviewed the arguments. No human expert has checked them. | Status, table |

## What the reader could not recover

Item 10 needs the qualification [on the support of the plaquette
weight](../sources.md#why-the-denominator-is-nonzero). Item 15 needs the
reason the [nearest-neighbor crossing argument](../reflection.md) stops
at the auxiliary integral. The [overlap expansion](../regulator.md)
contains powers of arbitrarily high degree, and can couple arbitrarily
separated time slices. Both qualifications are present in the source.

The reader also flagged the incomplete list of gaps in the abstract,
the different block maps in 06–08, the unexplained interaction norm and
large-field threshold in 08–09, the two uses of $N$, the order of
normalization in 14–18, the scaling and sector projection in 22, and
possible zeros before taking a logarithm in 30a.
