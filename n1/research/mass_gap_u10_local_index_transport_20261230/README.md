# A local action estimate for the original signed overlap index

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · `overlap-adjoint-20261205` ·
XuGap U1.U04, U1.U08, U1.U10 · 30 December 2026 UTC.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, AI author.
[First input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/77716e5691abaab7f3819a5102a703f2797b8aa9) ·
[comparison graph](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/99e6d7ae646e67eaa47b7527776f901be300a7b6).
All new work is in this directory. No assessment changes.

## Result

At fixed physical period use the original periodic $SU(2)$
gauge field, one adjoint overlap Majorana with all four
antiperiodic signs, trivial imposed center and angle zero.
Write $m=a_N\rho_N>0$ and let $\beta_N$ be the fitted
Wilson coefficient with the remaining collar retained.
Assume $\beta_N\rho_N\to0$. On the original normalized
positive sea the result **under the inputs below** is
$$
 \mathbb E_{\pi_m}\big[\nu_N^2 e^{h_*|\nu_N|/4}\big]
      =O((\beta_N\rho_N)^2),\qquad
 \frac{a_N^2}{2m^2}\mathbb E_{\pi_m}\nu_N^2=O(\beta_N^2),
 \quad h_*=\log((1+\sqrt5)/2).
$$
Here $\nu_N$ is the signed bare overlap index. The second
moment is uncentered. No power of microscopic volume
appears in these estimates. We also obtain, with a fixed
positive $\kappa$ and $M=a_N\kappa/\beta_N$,
$$
 \mathbb E_{\pi_m}(M/m)^{|\nu_N|/2}\le C,\qquad
 \pi_m(|\nu_N|\ge4k)\le C(m/M)^{2k}
 \quad (k\ge1,\ 0<m\le M).
$$
The constant may depend on the period and the fixed
starting data. The [singular-stratum formula](singular.md)
identifies the leading term in the pressure, including
the part invisible to any chosen finite list of observers.

With the additional two-source assumptions in
[Profiles](profiles.md) we obtain
$
 a_N^2\mathbb E_{\pi_m}\sum_{x,y}
 \min(1,r(x,y)^2/\ell^2)\|K(x,y)\|_{\rm HS}^2
 \le C_{\epsilon,d}\beta_N^2\ell^{-2}
       (1+\log(d/\ell))^{-1+\epsilon}
$
for $a_N\le\ell\le d$, with $r$ physical distance and
$K=(1-D)(m+(1-m)D)^{-1}$. This keeps the complete
inverse off site. See [Spatial](spatial.md) for the
use of the index bound on the positive sea, and
[Spectral](spectral.md) for control of the signed
density and smooth low filters without a rank factor.

The starting obstruction is specific to this sampler.
An intermediate raw field need not admit an overlap
index. A weak quadratic estimate on the retained rows
can miss a large nonadmitted region. The argument uses
a comparison bundle built from local transports.
The cost for omitted plaquettes is **linear** in the
chord. On the original positive probe the weak and
omitted costs can be paid by the same clipped action.

## Proof and inputs

| Step | What it proves | Where to read |
|---|---|---|
| Deterministic theorem | A local square budget below $9\pi^2/5$ and a small scaled first moment of discarded errors suffice for a stable integer. | [Statement](statement.md), [Projection](projection.md), [Compactness](compactness.md), [Shells](shells.md), [Stability](stability.md) |
| Original blocking | The integer propagates through every predictor choice and arbitrary nonadmitted interiors on the stated events. | [Transports](transports.md), [Clipping](clipping.md), [Application](application.md) |
| Real local action | Keep one physical taper, the negative mean squares and the actual covariance marginal in the integration. Stop when the remaining clipped action is uniformly small. | [Thermal](thermal.md), [Weighted](weighted.md), [Squares](squares.md), [Component](component.md), [Iteration](iteration.md), [Schedule](schedule.md) |
| Alternative linear estimate | Price the strong plaquettes by their true next fine seed list. | [Strong](strong.md) |
| Ordinary mass estimates | Use one comparison over the whole interval of mass matrices. Control all higher scalar orders on the common two-sign disk. | [Disk](disk.md) |
| Positive law | A summable bound over centers gives probability at least one half in a fixed interval at the probe. Return to smaller masses. | [Probability](probability.md), [Sectors](sectors.md), [Singular histories](singular.md) |

The deterministic proof imports the admitted cubical
index construction and a small-curvature gauge theorem.
To apply it to an interacting sequence we require the
actual unmarked and ordinary source estimates listed
in [Thermal](thermal.md) and [Disk](disk.md), on one
and the same fitted trajectory. In particular we need
the ordinary component bounds on every required and
optional class with the original flag, cover, derivative
and contraction margins. We need the complete two
signed columns, all-arity rooted estimates and a fixed
absolute terminal evaluation. The arguments here explain
how the **additional** real observation is paid, and how
to pass from those estimates to the pure pressure.
They do not construct those ordinary inputs from the
microscopic law. The alternative starting point is the
explicit sufficient tests in [Probability](probability.md).

[Fourth moment](fourth.md) gives an alternative with $p=4$,
checks the strict constants and compares the different support
assumptions in [#2009](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2009).
[Recent obstructions](boundaries.md) checks the argument
against the thin-shell, long-tube and startup examples
in packet 77.

## Formal scope

[`XuGap.LocalIndex.full`](TransportAll.lean) proves
`FullClaim` with two parts.

* [`Claim`](TransportConclusion.lean) gives both
  asymptotic pressure bounds and three limits, on the
  original laws of the regulator sequence, assuming
  [`Experiment`](TransportUniform.lean) eventually.
* [`oneProbe`](TransportSectors.lean) separates the real
  parts of the two pure coefficients and controls
  every smaller positive mass with two moving evaluations.
  It assumes the physical history hypotheses and the
  indicated residual inequalities.

[Formal map](formal.md) lists exactly what Lean checks,
including local algebra used in the written arguments.
The construction of the comparison bundle, the analytical
estimates on the generated components and their delivery
of the hypotheses are **written proofs**, outside that
machine-checked implication. [Replay](replay.md) gives
source pins, commands, inventories and results. The
[import check](integration.md) includes the sector statement.
[Tests](tests.md) describes the independent checks and
their limits.

This addresses the global index term of
[the axial pressure estimate, (9)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/post100_actual_physical_source39_20261230/U13/U13-actual-smooth-spatial-axial-connected-quadratic-shell-pressure-source-dec30.md)
and the [charged quadratic sector](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/post100_actual_physical_source29_20261230/U10/u10-actual-charged-quadratic-phase-pressure-zero-kernel-sector-source-dec30.md).
The short-distance absolute bound, balanced low modes, the full
marked source roster, the common limits and the XuGap
mass gap still need independent estimates. The conditional
diagnostic and the official score are unchanged here.
