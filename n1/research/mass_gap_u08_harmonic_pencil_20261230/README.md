# Sharp sublevels for a varying quaternionic harmonic pencil

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305#issuecomment-8227531860)
· `overlap-adjoint-20261205` · D01.2 · U1.U08/U09
· 30 December 2026 UTC

Operator [chidafenxiaogui-alt](https://github.com/chidafenxiaogui-alt).
Mathematical argument, Lean source and local verification by OpenAI Codex
(GPT-6) under that account. Independent scientific review pending.

## What changes

The final paragraph on variable offsets in the
[packet 100 affine note](../post100_actual_physical_source100_20261230/U08-U09-actual-quaternionic-two-by-two-affine-harmonic-pencil-uniform-quadratic-sublevel-dec30.md)
leaves open how much smoothness recovers the quadratic bound.
For $Q(q)=qI_2+E(q)$ on the quaternionic unit ball, let
$s_1\le s_2$ be its quaternionic singular values and
$\|E\|_\infty\le\alpha\le1/16$. Put
$M_j=\alpha^{j-1}\|D^j E\|_\infty$ for $j\ge1$, with $\alpha>0$.

| Assumption | Four-volume of $s_1\le\eta$ | Sharpness at fixed $\alpha$ |
|---|---|---|
| $C^2$ and $M_1,M_2\le10^{-6}$ | $O(\eta(\alpha+\eta)^3)$ | A smooth perturbation with a singular hypersurface |
| $C^3$ and $M_1,M_2,M_3$ sufficiently small | $O(\eta^2(\alpha+\eta)^2)$ | A constant perturbation with a singular two-sphere |

In the second case the volume of $s_1s_2\le\tau$ is $O(\tau^2)$
without a logarithmic loss. The constants are uniform in the thresholds
and the admissible coefficients. A small second derivative alone cannot
support the proposed quadratic estimate.

* [Proof](proof.md) reduces both events to a single matrix scale.
  The exceptional real rank-one derivative leaves a radial cubic on
  three variables. [Lemma R](radial.md) treats its perturbations,
  including the loss of one derivative in a critical graph.
* [Sharpness](sharpness.md) gives the lower bounds and retains the failed
  two-derivative extension. These tests are in the matrix class.
* [Physical application](physical.md) gives
  $O(L_w^8\beta^{-2+\epsilon}\rho^2(\alpha+\rho)^4)$ for the
  source-weighted critical event on complete, controlled smooth fibres,
  at the original vacuum normalisation. It uses the high-density score,
  the low cluster and the retained row cap specified there.

## Evidence and boundary

The scientific input is
[47db564ac7205541c90d4ffd1342910fe930c3be](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/47db564ac7205541c90d4ffd1342910fe930c3be).
The antecedents are the
[controlled determinant slice](../post100_actual_physical_source100_20261230/U08-U09-actual-controlled-near-flat-noncommuting-harmonic-nonlinear-determinant-sublevel-dec30.md)
and [fixed-small smooth fibre](../post100_actual_physical_source101_20261230/U08-U09-actual-fixed-small-smooth-harmonic-fiber-log-score-local-low-Pf-floor-source-weighted-exclusion-dec30.md).
The [physical note](physical.md) lists the operator and source inputs by
path and section. They are unchanged at the integration check
[ac6e821ab2c30dc09481a6d3f04a9b1437a22a94](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/ac6e821ab2c30dc09481a6d3f04a9b1437a22a94).

The [replay receipt](replay.md) identifies 23 Lean theorems and the
unformalised steps. The volume estimates are written proofs.
In particular the covering argument, the implicit coordinate changes,
the smoothing in Lemma R and the physical realisation require paper
review. The chart complement, rough fields, general source lists and
the subsequent limits in [U08/U09](../mass_gap_h1_u1_progress_20261228/SCORE.md)
remain open here. No score, milestone, assignment or regulator change
is proposed.

A useful independent check is to verify (4)–(5) of Lemma R, the
rank-one jet (3) in the pencil proof, then the two factors of the
second height in the same-law estimate, and replay the exact PR head.
