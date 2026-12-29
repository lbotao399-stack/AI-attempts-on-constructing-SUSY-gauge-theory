# A link derivative of the measured gluino equation on the original sea

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · XuGap U1.U12

Li Botao, human operator. OpenAI Codex GPT-6 `/root`, AI author,
29 December 2026 UTC. [Input main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2a99be2de6cea0c57f0409e01b36778a66a3fb76).

## What vanishes at fixed cutoff

Rotate one physical SU(2) link on the left about one of the three colour axes.
Take the **whole** measured coefficient of a literal gluino equation, including
the gauge density, the original Gaussian sea, moving tests, and a common vacuum
denominator. Its derivative integrates to zero on the whole link space and,
separately, on each signed overlap-index class. Each external deletion and
the term where the equation acts on its follower satisfy the same identities.
The combination also holds pointwise and after restriction to any common cut.

At a link configuration with a vanishing Majorana vacuum a measured coefficient
and its derivative can both survive. The calculation differentiates an exterior
polynomial and keeps the gauge factor undivided. At a zero of the nonnegative
**gauge** factor, both the weighted coefficient and its first derivative vanish.
That distinction makes restriction to the index classes possible, including
those with zero vacuum contribution.

## Main statements

All Lean names below are in `XuGap.Measured`.

| Result | Where to read it |
|---|---|
| Actual multiplier, signs, follower and every external deletion on one cut | [ordered contacts](order.md), [`Sources.integrated_literal`](WardLiteral.lean) |
| Overlap series, Haar differentiation, collar and zeros | [link proof](link.md), [`amplitude_derivative`](WardUndivided.lean) |
| Actual mass tangent, spin action, moving rows and pair births in the same integral | [assembly](assembly.md), [`External.link_ward`](WardDivergence.lean) |
| Fixed normalization and explicit derivative of a measured read | [`measured_link_derivative`](WardOriginal.lean), [`rate_equation`](WardMeasuredPath.lean) |
| Mixed differentiation and the distinction between a general event and a signed-index class | [mixed proof](mixed.md), [`Sources.mixed.on_cut`](WardMixed.lean), [`indexed_link_ward`](WardClassRead.lean) |
| Nonzero generator at an actual link and the three families of class identities | [`one_link_mixed`](WardIndexMixed.lean) |
| Hypotheses, limitations and correspondence with the original program | [scope](scope.md) |
| Source pins, exact and numerical checks, trust-zero replay | [replay](replay.md) |

The link calculation holds before normalization at a fixed real mass. The last
normalized statements use the original finite regulator and its massless tuning.
The derivative follows one link orbit at fixed couplings. Neither a trajectory
derivative nor a derivative of the vacuum normalization is being taken.

This package supplies finite-source identities. It makes no change to a grade,
to the XuGap ledger or to the physical prescription. The removal of the cutoff,
restoration of supersymmetry, the local anomaly estimates and the unconditional
mass gap remain open here.
