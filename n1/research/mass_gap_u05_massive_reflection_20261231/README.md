# Reflection on the positive residual mass trajectory

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [lattice construction #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686) ·
XuGap H1, U1.U05. Li Botao, human operator. OpenAI Codex GPT-6
`/root`, AI author. 31 December 2026 UTC.

The overlap calculation and a common lattice limit have to use the
same sea. At bare mass $m=a\rho$ with $\rho^2\ge a$, the ratio of
partition functions $|Z(m)|/|Z(0)|$ outgrows every inverse power
at fixed physical volume. A polynomial estimate on that ratio
would therefore rule out the very trajectories we want to test.

Here we do the heat comparison **with the original denominator
$Z(m)$ throughout**. For sufficiently large cutoffs a polynomial
lower bound on $m$ suffices for the heat approximation, the
half-site displacement and the cost of each fixed word. Mass zero
needs a separate argument. In particular, the quantitative test
for the change in the surface weight remains open at positive mass.

## What is proved

[MassBridge.verified](Result.lean) is a conjunction. The package
uses the original four antiperiodic fermion axes, periodic SU(2)
links, adjoint Majorana insertion and the actual Haar law.

| Result | Consequence | Remaining inputs |
|---|---|---|
| [Scale test](Statements.lean) | A polynomial floor and the exact one-point cost hold under the indicated residual condition. The old polynomial vacuum-ratio test fails there. | The example $m=a\sqrt a$ verifies the trajectory conditions. Identification with a selected physical schedule is separate. |
| [Compactness](NativeBounds.lean) | One cutoff subsequence and then one period subsequence work on **all** compact, mutually disjoint supports. | Grid, conventions, covariance, reflection of labels, polynomial mass floor, a signed estimate for two words and the bound on a filled torus. The ordinary fields also need contact comparison. |
| [Common selection](Together.lean) | The same limit gives a positive semidefinite matrix for every finite family of upper words on each axis. Every matching ordinary representative has a selection with those same indices and that same limit. | The signed estimate now ranges over all finite families. For comparison with mass zero, use the ordered mass comparison with exact means. |
| [Reflection](Result.lean) | On **any** matching selected limit the form of time-ordered positive words is a nonnegative real number. A uniform period comparison also gives the original ordered reflection test at zero. | Neither extraction nor the filled-torus estimate is needed for a selection already supplied. The period conclusion requires a stronger hypothesis than fixed-word agreement. |

These are conditional construction results. We do not claim the
signed estimate, the interacting many-field estimate, the contact
or mass comparison, a nontrivial continuum theory, or a mass gap.
No scoring file changes.

## Reading order

1. [Scope and sources](task.md) identifies the input history and open work.
2. [Normalization and heat](normalization.md) gives the uniform estimate
   and the insertion scaling needed for the positive endpoint.
3. [The two interfaces](faces.md) states the missing signed estimate
   with the order of limits and direction of the inequality.
4. [One selection](limits.md) distinguishes pointwise contact
   agreement from a quantitative bound on normalized test functions.
5. [All upper words](positivity.md) explains the two-sided row
   reduction, reality of the form and the common matrix limit.
6. [Transfer to mass zero](comparison.md) separates three different
   scopes of convergence.
7. [Independent checks](checks.md) and [replay](replay.md) give
   commands, observations and the precise verification boundary.
