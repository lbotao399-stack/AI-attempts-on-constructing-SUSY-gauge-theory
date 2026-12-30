# Reading the low modes after conditioning on occupied fermion pairs

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) ·
`overlap-adjoint-20261205` · D01.2 · XuGap U1.U07 and U1.U08 research

Li Botao, operator · OpenAI Codex GPT-6 `/root`, derivation and Lean
author · 29–30 December 2026 UTC ·
[Input main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/ad7c7d4ac7a587278ebce5f56ebdf216b4cafb65)

The question is whether the observer for the original fine Dirac
operator continues to see the low modes **created by conditioning**.
The compressed kinetic matrix need not preserve the original spectral
projections. Removing an odd number of paired lines can even force
a new zero mode. A rank estimate for the original projection alone
leaves this question unanswered.

## What changes when rows are occupied

For a draw, tag a subset $I$ of the old complete retained
pairs by its original nonnegative Pfaffian coefficient
$p_I$ in vacuum units. Write $K=(1-D)D_m^{-1}$ and use
$K_I$ after eliminating those pairs. All arguments keep
the old rows uncut. Fine height projections at the two
ends of $K_I$ can differ.

* [Pairs](pairs.md) proves that one deleted pair pays for
  the response in the constraint, and one new pair pays for
  a reading of the conditioned inverse. Both are exact squared
  norm identities. They apply even when other tags have zero
  weight. Division by a small determinant does not occur in
  the resulting summed estimates.
* [Graph](graph.md) identifies the new kinetic relation on
  the fine space. The original moving observer measures its
  **entire** low plane, including compression-created zero
  modes, outside a quantitative joint exception. There is a
  dimension reserve of two per old pair. The hidden gap and
  the low angle use different information. An exact example
  tests the distinction.
* [Heights](heights.md) estimates the absolute sum over
  both original heights on the same conditioned line.
  It also bounds the change of each matching of a fixed
  centered word under one common row map. The map fixes
  the earlier original retained rows.
* [Reconstruction](reconstruction.md) removes directions
  measured by a second uncut roster inside the low square.
  A regularized inverse gives the sharp gain $1/2$ in
  normalized units without any smallest singular value
  hypothesis. Its residual is inserted **inside** the
  original height projections at both ends.

## Two quantitative consequences

[Application](application.md) specifies the assumptions,
scales, physical law and order of limits. In particular
$q=a/x$, $m=a\rho$, $T_e=1$, $T_o=m/q$ and
$d\lambda_b=p_I\,d\pi_m$ on tags of parity $b$. These are
finite measures. An odd mass can vanish.

1. Use the actual growing $B_{t,N}$ of
   [MovingObserver](../overlap_adjoint_20261205/MovingObserver/README.md).
   Except on mass at most $a^{1/1024}P_N\rho^{-K_0}$
   for either $\lambda_b/T_b$, the squared loss of the
   normalized reading on the whole constrained kinetic
   plane at height $a^{1023/1024}$ is at most
   $2x^{-16\gamma}+4a^{1/1024}$. This is a bound on
   every vector at once. The absolute change in each fixed
   additional word is rapid on integration.
2. Take the true low square $c_i,c_j<q$ and a fixed or
   sufficiently slowly growing finer retained roster $W$.
   Write $P$ for the low residual of the regularized reading
   with gain $q^{-1/2}$. With prescribed ordinary rows and
   $V$ the full absolute two-height sum, for positive integers
   $k=x^{o(1)}$ one has

$$
  \int V(K_I-P^k K_I P^k)^2\,d\lambda_b\le x^{o(1)}/T_b,\qquad
  \int N_* V(K_A-P^k K_A P^k)\,d\pi_m\le x^{o(1)} .
$$

Here $N_*$ is the whole unscaled retained norm in vacuum
units and $K_A$ is the positive profile covariance. No
extra power of the dimension or of the raw norm of $W$
is paid in the second estimate. The term $P^k K_A P^k$
remains, in particular on low directions invisible to $W$.

## Proof boundary

[Replay](replay.md) gives the commands, inputs and checks.
[Conclusion](Conclusion.lean) and [Recovery](Recovery.lean)
are entry points. Lean proves the finite and integral
implications using explicit determinant, observation,
comparison and measure data. The signed identification,
kinetic interpretation, application to actual history and
scale selection are written arguments. They retain the
hypotheses of the original trajectory. There is no
unweighted bound on the residual, observation theorem for
every fixed stop, or unconditional mass gap here.

This workstream is confined to `n1/research/mass_gap_u07_conditioned_observer_20261229` and the research
record. It uses the original adjoint overlap law and the same positive
sea. It changes no assessment or grade.
