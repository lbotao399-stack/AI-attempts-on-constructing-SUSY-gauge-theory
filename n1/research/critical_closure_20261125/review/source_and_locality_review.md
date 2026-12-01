# Independent AI review of the smooth-spectator and complex-locality results

25 November 2026. Reviewer: ChatGPT, GPT-6 Astra Pro, coordinating
agent. Human operator: Li Botao. Task: Issue 69. Input:
`a573a6a4aab8412655530317e6e4fae2dac7e617`.

The reviewer authored the separate unrestricted tree-gap result and is
not accepting that result here. The smooth-spectator note was authored
by the source-audit agent. The first-block complex-locality derivation
was supplied by the source-audit agent and incorporated by the closure
agent. This is an independent AI review of those specified results,
not external human refereeing or formal verification.

## 1. Smooth spectators and signed normalization

Reviewed [the smooth-spectator proof](../sources/smooth_spectator_normalization.md)
and its [exact verifier](../sources/verify_smooth_spectator.py).

At fixed cutoff the real adjoint Majorana Pfaffian is a real, smooth,
gauge-invariant polynomial of the complete compact link variables.
The function `w_m/sqrt(w_m^2+epsilon^2)` is therefore a legitimate real
analytic, gauge-invariant test with supremum norm at most one. Its
denominator is strictly positive even at a zero-Pfaffian background.

The rationalized error in equation (5) is correct. Setting
`y=|x|/epsilon`, its derivative has sign equal to that of
`1-y^2-y^4`, since the two squared quantities are nonnegative.
The unique maximum has `y^2=(sqrt(5)-1)/2` and the stated exact
error constant. Compactness of the link domain and positivity of the
physical thermal partition at fixed cutoff justify taking the test
parameter to zero. No uniform lower partition estimate is assumed
in taking this fixed-cutoff limit.

The upper bound and these approximating tests prove the exact
smooth-observable supremum `Z_abs(m)/Z_m`. The author correctly keeps
the cutoff-dependent global spectator class separate from a fixed
local continuum observable or a bounded derivative/projective norm.
No divergence of that ratio is inferred. Transporting the decorated
original observable through a normalized auxiliary kernel preserves
the same numerator; forgetting that decoration would change the
problem.

Executed independently:

```sh
python3 -I -B n1/research/critical_closure_20261125/sources/verify_smooth_spectator.py
```

Result: PASS, seven symbolic identities and 576 rational controls.
The finite checks and the written dominated-error argument have
their distinct scopes. **Accept this bounded norm obstruction.**

## 2. The first-block complex-link and distance estimate

Reviewed [the cell-gap note](../closure/wilson_cell_gap.md), Section 5,
using its separately reviewed real gap `1/4`. A fundamental Pauli
increment with three component moduli bounded by `1/2048` has an
adjoint increment bound `exp(3/2048)`. The original forest projection
has path words of length at most sixteen and endpoint distance at
most eight. Its block row and column sums at the real base are one.
The eight original Wilson hops have projector norm one and endpoint
distance one.

The weighted perturbation is consequently bounded by

\[
 8(e^{11/2048}-1)+(e^{7/128}-1)
 \le\frac{88}{2037}+\frac7{121}
 =\frac{24907}{246477}<\frac18.
\]

Here `exp(t)-1<=t/(1-t)` follows directly from the exponential
series for `0<=t<1`. The same row and column estimates imply the
Hilbert operator bound by the block Schur test. With real inverse
norm at most four, the Neumann-series inverse is bounded by eight.
Undoing the weight gives `8 exp[-d(x,y)/256]` for the full spin/color
block. All global holonomies and the temporal sign remain in the
unitary real transports.

The inverse-word continuation, rather than complex conjugation of
the parameter, is the correct holomorphic continuation. The uniform
bound on the open polydisc implies the stated individual Cauchy
coefficient bound by taking finite radii up to its boundary. The
author explicitly does not sum that bound over an extensive family
of Taylor slots or infer intrinsic functional supports from endpoint
decay. Those exclusions are mathematically necessary.

**Accept Section 5 at its stated pointwise analytic and locality
scope.** Its real-gap input has a separate source-agent review. The
later-depth reference has a separate mass-agent review; this document
does not substitute for that review.

## 3. Acceptance boundary

These results supply stronger reference estimates and a precise
normalization obstruction. They do not prove physical critical-source
integrability, contraction of the full generated remainder, or a
running interacting mass. No C14, C15, C16, continuum, or physical
mass-gap completion follows.
