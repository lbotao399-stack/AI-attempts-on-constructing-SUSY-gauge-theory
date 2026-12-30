# Paired displacements on rough AP harmonic fibres

[Claim on #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305#issuecomment-8230445658)
· `overlap-adjoint-20261205` · D01.2 · U1.U08/U09
· input [bf1fc8d600f282d089bb75d92d6d8278dd0e27a3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/bf1fc8d600f282d089bb75d92d6d8278dd0e27a3)
· 30 December 2026 UTC

Operator `chidafenxiaogui-alt` with OpenAI Codex (GPT-6) for the
mathematical argument, Lean code and checks. Independent review pending.

## Question and result

[Packet 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf1fc8d600f282d089bb75d92d6d8278dd0e27a3/n1/research/native_referee_source_packet107_20261230/U08-U09-actual-rough-small-amplitude-harmonic-fibre-log-score-counterexample-helical-residual-dec30.md) shows that a rough helical link
perturbation can give a harmonic log slope of order $\beta/a$.
Can the **same** conditional vacuum integral still pay for two
retained lines on such a fibre?

Yes, at fixed physical period on complete enlarged charts satisfying
the smallness condition below. Pair the two ends of every segment
through the point being estimated. Only a lower bound on the
second derivative of the log density is needed. It holds here even
for a small **unscaled** fourth-power sum of residual link logarithms,

$$
 U_\mu(x)=e^{a(\theta_\mu^0+\theta_\mu)T}e^{B_\mu(x)},\qquad
 \sum_{x,\mu}\|B_\mu(x)\|^4\le\eta^4 .
$$

The proof allows both the helical family and sparse defects of fixed
small amplitude. The [earlier smooth estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf1fc8d600f282d089bb75d92d6d8278dd0e27a3/n1/research/mass_gap_u08_harmonic_pencil_20261230/physical.md)
assumed a physical Fourier moment. Here no derivatives of $B$ or
weighted Fourier sums of $B$ occur.

Write $M=1+\beta+\log n$, $\alpha=C_0(\eta+a)$, $m=a\rho>0$
and $S_u$ for a massless height at most $au$ in the inner angular
box, $\rho\le u\le u_0$. With the original Wilson weight, collar,
positive high Pfaffian and the unmarked normalizer on the whole
enlarged box, the conditional bounds on each fibre include

| Quantity | Upper bound up to a fixed multiplier |
| --- | --- |
| Angular log Hessian of the gauge weight times the high Pfaffian | $1+\log n+(1+\beta)\eta^2$ |
| Probability of $S_u$ | $M^4 u^4(\alpha+u)^4$ |
| Two absolute lines on $S_u$, summed over all heights with arbitrary joint masks of modulus at most one | $M^4 b_0^2 u^2(\alpha+u)^4$ |

The retained row hypothesis is squared norm $\le a b_0$.
For fixed adapted labels of [packet 108](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf1fc8d600f282d089bb75d92d6d8278dd0e27a3/n1/research/native_referee_source_packet108_20261230/U08-U09-actual-one-retained-pair-source-weighted-ultrasoft-localization-and-critical-two-pair-threshold-dec30.md),
$b_0=C/\beta$. At $u=K_0\rho$ the two-line bound is rapid on
the prescribed plateau and also controls weighted localization
leakage on this chart. For $k\ge3$ fixed, grouping by whole-height
multisets before taking absolute values gives the additional
all-height estimate $O_k(\beta^{-k(k-2)/(k+2)})$ in the inner box.

## Evidence

* [Statement and actual conventions](chart.md) give the exact hypotheses,
  AP toron, normalization and a scope check against the known rare-event
  estimate.
* [Resolvents](resolvents.md) derive the counting Sobolev inequality,
  a fourth-power site bound, the relative perturbation estimate and
  the transfer to the varying quaternionic pencil in #2099.
* [Curvature](density.md) treats the actual high determinant. It uses
  free grid quadrature, a Cartan average of the linear variation, four
  Schatten factors for the mixed derivative and a finite-rank correction.
* [Readings](readings.md) prove the reflected floor, the two-line
  estimate, leakage bound and grouped higher-degree consequence.
* [Verification](replay.md) records 68 Lean theorem roots with a
  fresh kernel replay and 1,695 finite numerical comparisons. The
  [two-line theorem](RoughHarmonic/Integral.lean) starts from explicit
  height, segment, volume and row assumptions. The determinant analysis,
  low-block application, grouped Pfaffian argument and limiting estimates
  are written proofs.

## Scope

Even the enlarged class is rare in the full microscopic law.
The new claim compares the two integrals **inside each fibre**.
The general rough complement, all matching-start and contact inputs,
the full U08/U09 statements and the mass gap remain open here.
No score or criterion change is proposed.
