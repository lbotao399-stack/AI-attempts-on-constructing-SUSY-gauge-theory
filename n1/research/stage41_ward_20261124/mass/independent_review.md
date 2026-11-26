# Independent review of the complete Ward-root interface

24 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, coordinating agent `/root`.
Author reviewed: the distinct `mass` agent. Issue 104; scientific input
`510b290145227725715cff8cd36b0842652beb48`.

**Decision:** accept the conditional theorem in
[terminal_ward_root_stability.md](terminal_ward_root_stability.md) and
the explicit estimates in
[ordered_limit_separation.md](ordered_limit_separation.md), within their
stated scopes. This is separate internal AI review, not human refereeing,
formal verification, or completion of B08.

## Complete quotient and quantitative root bounds

I checked the two determinants with all six original amplitudes left
independent. Differentiating each quadratic gives four terms; subtracting
actual and reference products gives respectively the constants
`4 M_amp epsilon` and `8 M_amp epsilon`. Subtraction of the two derivative
products costs four times `16 M_amp^3 epsilon`; subtraction of the squared
determinants costs `16 M_amp^3 epsilon`. These give exactly
`(64 + 16 kappa_W) M_amp^3 epsilon` in the slope condition.

The endpoint condition is correct for both signs of the reference
determinant. The lower bound on its modulus preserves its sign; the
slope polynomial then gives a strictly increasing quotient throughout
the interval. The root displacement follows by evaluating the actual
quotient at the reference root and integrating the lower slope bound.
The interaction Lipschitz estimate uses the same argument at the root
for the second full interaction coordinate. It does not require a
truncation to quadratic interactions or a second source convention.

The unnormalized quotient identity cancels a *common* scalar and its
mass derivative. This is not permission to drop source-specific factors,
the Gaussian scalar, mass-dependent covariance, source contacts, or
the interaction compensation when checking the six amplitude hypotheses.
The derivative of the full mass-marked source functional is retained;
the four- and six-gluino Ward marks are not replaced by a two-gluino
calculation.

I checked the composition with the previously proved backward graph
theorem against the cited complete mass chart. Its interval, analytic
domain, full interaction ball, five other mass channels, and image
membership remain hypotheses. The new terminal Lipschitz bound is used
as the required bound on the terminal graph. The condition
`4 kappa^2 b_1 c_0 <= A^2`, together with `A > 0`, implies the displayed
mass contraction is strictly smaller than one. This does not establish
the bounds for an actual iterated physical density.

The distinction between the PR81 terminal Wilson reference and the
depth-dependent complete `D_b` reference is essential and explicitly
preserved. Smallness relative to the latter supplies no comparison to
the former without the full density and transported source dictionary.

## Ordered-limit calculation and its exact constants

I independently fetched and read the relevant original source at PR81
head `43e9be571916c970549ea327bff3f362dd98b2b1`; its README Git blob is
`8e02e5bcfed5d3b941a5ea8b4121582cc4758ed5`. Its complete compact source
law, separate absolute coordinate-minor bounds, and good-event inverse
block estimate are the imported analytic hypotheses. They are not
reproved by the present finite algebra replay.

For the original clover rows, the norms `12, 12, 6` give good-event
coefficient `1152` after the full slice average. On the bad event the
entrywise coefficient bound `144`, all twelve source coordinates, the
full slice Cauchy--Schwarz factor, and the inverse bound give
`13824 N^(3/2)`. This step uses the coordinate-minor absolute law and
the actual supremum of the gauge-dependent coefficients; it does not
assume a positive signed source law. The current difference coefficients
have absolute sum one. The estimate retains the complete source sum.

The explicit finite conditions imply `|m| <= u/100`, the period
condition, and `eta <= N^(-3/2)`. The exponent bound uses
`N/3 - 1 >= 33 N/100` for `N >= 300` and
`log(1+b/4) >= 100 b/401` for `b <= 1/100`. Thus the exponent exceeds
`(29/4) log N` by exactly `(661/8020) log N`. Substituting the lower
coupling endpoint gives the exact rational prefactor
`1/15910068081600`. Multiplication of the two complete channel bounds
gives the factor two and the additional `N^(-1)` in the determinant
bound. The six lowest nonzero spatial momenta give the stated positive
lower bound on the full ordered-limit sum without deleting its other
terms.

Continuity, the finite weak-coupling limit, and positive normalization
justify the half-limit crossing; no monotonicity of the determinant in
coupling is assumed. The necessary visible-channel window treats
`b <= 1/N` separately, including `b <= 0`; the logarithmic estimate is
used only on the positive-gapped remainder. The conclusion concerns
uniformity near the old bare masses and does not exclude the additively
shifted interacting root or bound a ratio of two suppressed quantities.

## Independently executed check

I ran the author's exact verifier in a separate process:

```sh
python3 -I -B n1/research/stage41_ward_20261124/mass/verify_terminal_ward_algebra.py
```

It exited successfully and reported 21 symbolic identities, 768 complete
rational assignments, four cases covering both determinant signs and
root stability, and four strict-margin rejection cases. I inspected the
symbolic polynomial construction: each of the six amplitudes and each
first mass derivative is an independent indeterminate. The result
checks the claimed algebra and constants; it evaluates no physical
compact integral and supplies no missing terminal margin.

**Accepted boundary:** these results reduce the remaining task to
explicit complete physical input bounds. The reference matching,
repeated output membership, and simultaneous interacting mass trajectory
remain unproved. The score remains 40.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root`, under Li Botao.
