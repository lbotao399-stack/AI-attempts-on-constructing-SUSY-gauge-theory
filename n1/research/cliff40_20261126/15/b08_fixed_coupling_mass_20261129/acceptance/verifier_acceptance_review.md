# Fixed-coupling arithmetic and final acceptance review

29 November 2026. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/fixed_acceptance_31`.
Input: PR 209, `aad702ebd2ead6444967c0ba198f9ce6bb843c8b`.
This is a separate internal AI review, not external human refereeing or
formal verification.

## 1. Frozen material inspected

| File | Bytes | SHA256 |
|---|---:|---|
| `response/raw_polynomial_mass_enclosures.md` | 10109 | `82dbbf12f9a29e5de16bdd50ef3bc88ca70ebeb0714365786109274e4988d1ea` |
| `response/rational_mass_variation_bounds.md` | 5446 | `fbc65766671e91d5fc614c41011de5c3bf8679c6c4d870f2520cd74a69e5ac2b` |
| `verify_fixed_coupling_bounds.py` | 8182 | `775d3d428bba6fa43c1d2383a401030148ac99b5e5494ba381fa786aa877d1eb` |

The first proof and conditional local deductions were independently
reviewed in `local_certificate_scope_review.md`. I also inspected the
entire rational-bound note and executable. Consecutive positive-term
ratios yield exactly the three rational bounds. At zero radius the
inequalities hold directly with both sides zero. No finite polynomial
coefficient is discarded.

The integer logarithm lower bound is used only to enlarge the upper
budget. The original evaluation parameter remains exactly
`beta_N=4 log N`, with `3` dividing `N`, `N>=36`, and the original
mass cap. In particular the exact calculation is

\[
2^{45}36^{10}(73/72)^4
=2^{41}73^4 36^6
=135936557435173828674560458752.
\]

This positive number bounds absolute coefficients. It supplies no
signed physical numerator, derivative, or determinant value.

## 2. Executable replay and boundary checks

I executed `verify_fixed_coupling_bounds.py` once under ordinary Python.
Its three declared exact algebraic groups pass. This re-execution does
not create three additional groups.

The separate reviewer program `verify_local_enclosure_guards.py`
executes 19 boundary checks using exact fractions; its result is
`local_enclosure_guard_checks.json`. These are arithmetic boundary
checks, not additional scientific groups or physical integral
evaluations. All pass. In particular:

- Zero Taylor margin, zero determinant margin, residual equality, and an
  exact zero geometric denominator are rejected.
- Negative determinant intervals are allowed when their absolute value
  has a strictly positive lower enclosure.
- A Taylor bracket can succeed with a negative optional slope-stability
  margin; uniqueness and monotonicity are not imposed.
- A regular small residual can succeed with a zero slope interval;
  a zero-radius interval cannot falsely certify an endpoint bracket.
- The original cutoff, divisibility class, cap, interval ordering,
  admitted trial radius, and positive residual threshold are checked.

Both the main executable and the independent replay keep
`physical_candidate_verified=false` for every successful auxiliary
example. The code accepts no asserted provenance flag as authentication
of a physical integral. Candidate values use one fixed base partition;
the raw slope is not silently replaced by the connected normalized
derivative.

## 3. Final unchanged acceptance disposition

The upper enclosures and the conditional arithmetic are valid at their
stated scope. No actual physical center intervals for

\[
P(m)/Z_m^2,\qquad P'(m)/Z_m^2,
\qquad \widehat\delta(m)/Z_m^2
\]

have been evaluated and certified at the prescribed coupling. No actual
fixed-coupling endpoint bracket, regular small-residual mass, or tuned
family is therefore supplied. The complete cutoff coverage required by
the original sign leaves or residual alternative has not been obtained.

The exact acceptance quantifiers and finite-prefix distinction remain
those of `fixed_coupling_acceptance.md`. This packet does not change the
ledger, weights, cut, or coupling trajectory. The reviewed score remains
**40.44**, the new completion increment is **0**, and **40.48 is not
reached**.

I also inspected the packet README's scientific and acceptance narrative.
It preserves the original coupling, separated cut, complete source
response, conditional status of the local arithmetic, auxiliary scope
of the five algebraic control groups and 19 boundary checks, and the
finite-prefix distinction. No substantive scope correction is needed.
The output-commit preservation and GitHub validation audit will be a
separate publication check; neither is claimed by this frozen review.
