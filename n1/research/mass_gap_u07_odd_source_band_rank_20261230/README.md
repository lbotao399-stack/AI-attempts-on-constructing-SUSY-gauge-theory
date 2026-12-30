# How many modes must a physical reading retain?

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · `overlap-adjoint-20261205` · D01.2 · XuGap U1.U07 and U1.U08 research

Li Botao, operator · OpenAI Codex GPT-6 `/root`, proof and Lean
author · 30 December 2026 UTC

The original rank result [for the complete source](../mass_gap_u07_complete_source_rank_20261229/README.md)
excludes every **fixed** rank in a regular band. It gives no
information after magnifying the odd part of the source by
$1/(x\rho)$. That part can disappear altogether in the original
error. Moreover the odd compression has a forced zero pair,
so a separate estimate on each inverse row would be expensive.

We use the **product** of their squared sizes. It occurs with
a plus sign in the very four-slot sum that pays for concentration.
The proof keeps the extensive vacuum term until it cancels,
removes both old constraint ranges at once, then tests the
absolute trace of the remaining two-ended amplitude. The upper
tail is controlled for every contraction on the probe indices.
This last step saves a factor equal to the number of probes.

## Statement

Use the same adjoint Majorana law, Wilson gauge density and
collar, periodic links, trivial imposed centre, zero angle and
four antiperiodic spin axes as in the
[positive-mass calculation](../mass_gap_d01_vanishing_sea_mass_20261229/selection.md).
Use the original microscopic source signs, contacts, normalization,
fitted trajectory and physical order of limits. Denote the
fine half-overlap by $D$, and take height $c$ to mean singular
height of **that** massless matrix. The sea and contractions
use $m=a\rho>0$. Put $x=x_N$, $q=a/x$. The cutoff limit is
at fixed period $d$. An old retained level $s$ is fixed too.

Retain the old subset as part of the draw. Use the two **finite**
measures [Moments (1)](moments.md) obtained by summing signed
complete pairs on the massive law. For even cardinality
include the empty term. For odd cardinality divide by $x\rho$.
No lower bound on the latter total is necessary.

Let $\gamma>0,\ 0\le\sigma<4\gamma$. Under the hypotheses
of [Probes](probes.md) and [Bands](bands.md), the event
$$
           \operatorname{rank}\mathbf1_{[u^2,v^2)}
                       (D^\dagger D)\le x^\sigma
$$
has mass tending to zero with a power saving for each of
the following choices.

| Measure | Lower edge $u$ | Upper edge $v$ |
| --- | --- | --- |
| Even, in particular ordinary vacuum probability | $q x^\delta$ with $\delta<\gamma$ | $q x^\gamma$ |
| Odd, with its division by $x\rho$ | $m x^\kappa$ with $\kappa<2\gamma$ | $q x^\gamma$ |

In particular even the band between any two fixed powers
$0<\delta<\gamma<1$ above $q$ has this many modes under the
ordinary law. Their physical heights are below $x^{\gamma-1}$.
A fixed-size observer cannot have a positive Gram floor on
that space. This obstruction holds simultaneously for all
maps of the excluded rank on the draw.

There is a stronger conclusion for a **particular** moving
observer built with all the true columns and waves. Choose
$\max(0,\delta,\kappa/2,\sigma/4)<\zeta<\gamma$ and the
retained level $t$ of [Probes §1](probes.md). Outside the
exceptional sets of [Bands (5)](bands.md) and a rapid error,
the observer reads more than $x^\sigma$ directions in
**each chirality**, with a quantitative minimum on their
respective spans. In the even case that minimum can be
taken above
$$
                  (q x^\zeta)^{1/2} x^{-\epsilon}
$$
for each $\epsilon>0$ by taking $\delta$ close enough to
$\zeta$. The stable rank of the restriction to $[0,v)$
has exponent $4\zeta$ in the sense of
[Visibility §3](visibility.md). That proof also gives the
smaller odd reading and the directions left after imposing
the old constraints. These are conclusions on the same
histories as the estimates on the band.

## Proof and limits

1. [Trace](trace.md) gives the two prices with a trace-norm
   error allowed on the original two-ended test matrix. The
   rank approximation can depend on the draw. The projection
   used to test it need never enter an integral.
2. [Probes](probes.md) locates the tests and bounds the
   coefficients with one normalized physical mass derivative.
   [Moments](moments.md) keeps the old words through the
   cancellation and returns to the full positive sea.
3. [Bands](bands.md) pays the original upper complement,
   gives explicit exponents and specifies simultaneous
   selection. [Visibility](visibility.md) uses both factors
   of the matrix to give the estimates on entire subspaces.
4. [Replay](replay.md) distinguishes the formal finite
   implications, the exact stress tests and the written
   multiscale estimates. The proof starts from
   [this main revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/b8ac99d48e9cba0fea5f0105074b51cdc3df001c).

The analytic inputs still include the fitted unmarked
hierarchy, the regular and forced expansion, its estimates
on the physical source, and the two moving column
comparisons. We do not infer a lower bound on the total odd
mass, an upper bound on the original mode count or a
uniform absolute bound for the unpriced low scalar.
The fine matrix spectrum is not the Hamiltonian spectrum
of the continuum vacuum sector. Neither the official
XuGap score nor a diagnostic is changed by this packet.
