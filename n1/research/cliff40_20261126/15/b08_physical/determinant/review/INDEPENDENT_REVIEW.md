# Independent review of the finite-period Ward reference determinant

26 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, coordinating `/root` agent.
Proof author: the distinct `/root/b08_fixed_rate` research agent.
This is an internal AI mathematical and scope review, not external human
refereeing or a formal proof-assistant certificate.

**Verdict: accepted for the stated reference theorem. B08 remains open.**

Reviewed proof SHA-256:
`1da27522828a69b7a6988551099ed02d12f4751f4fc34330364bf175acca893f`.
Reviewed verifier SHA-256:
`a094332ff3b9391cf5581a84b70e51610d6529156acd5c077422904cc73064cf`.
Reviewed certificate SHA-256:
`b14ea18ac4367f23422a018d140e8698e9a5fcb8fd63798f6274995edd9f83bd`.

## 1. Original observable and reference scope

I read the original PR75 condition, the pinned PR81 complete Fourier
formula and its thermal-image implementation, and the new proof. The
reference uses the full original `chi` probe and both original charge
traces, at `t=N/3`. It keeps the full compact-reference harmonic term,
all spatial momenta, all six clover planes, and all spin and adjoint-color
coordinates. It is not a claim about a background fixed to trivial
holonomy.

Equation (3) is an imported limit at fixed period as positive coupling
tends to zero. The new proof establishes a lower bound for this exact
reference at every `3|N`, `N>=9`. It supplies no rate uniform in period
for that imported limit. In particular, it does not prove positivity of
the interacting determinant at the prescribed logarithmic bare coupling
or on a fixed-output-coupling curve.

The exclusion of `N=6` is substantive: its central difference evaluates
a clover correlator at time distance one, where the polynomial quotient
in the temporal Fourier inversion has a nonzero contact. The new proof
does not delete that contact to extend its range.

## 2. Algebra and normalization checked

1. The finite electric-minus-magnetic identity (8) has nonnegative
   factors for the full spatial grid. The fermion dispersion identity
   (9) bounds the signed scalar-to-temporal coefficient by one; it does
   not assume an ordering between the boson and fermion energies.
2. The periodic odd image in (5) is positive before the midpoint.
   It is the negative central difference of the even image divided by
   `sinh(omega_b)`. This distinction fixes the positive mixed
   electric-magnetic contribution in (10). An initially suspected sign
   issue disappears on checking this exact definition against the
   source Fourier formula.
3. The zero spatial mode combines electric `-3/N` with compact harmonic
   `+1/N`, and magnetic zero with harmonic `+1/N`. The resulting
   `E=2`, `B=1`, and the factor in (12) reproduce all six original
   undifferentiated current traces. The mass-zero limit is continuous.
4. I derived the pair expression (17) from the addition formulas.
   For ordered fermion energies, its possibly negative second bracket
   is bounded by (18). The inequality
   `sinh(u) tanh(hu) >= cosh(u)-1/cosh(u)` for `h>=1`
   gives (19), and the remaining positive quantity is at least (20).
   This includes a vanishing boson energy and half-integer `h`.
5. The signed scalar coefficients may have opposite signs. Equation
   (23) remains valid because each subtracted product is bounded above
   by the corresponding product with `E_i E_j` and scalar coefficient
   one. The argument never assumes the two signed sums have equal sign.
6. The diagonal axis contribution gives the factor 18 in (26).
   The elementary inequalities in (27) give `18*4^3=1152` in (28).
   The final exponential mass factor is retained. The uniform result
   (30) is only on the displayed intersection `|m|<=M/N`, `m in I`.
7. I expanded the complete Ward numerator from all six entries in (14).
   Its coefficient is exactly `B_i E_j+E_i B_j`, as in (31). At
   nonnegative mass every term is nonnegative, and the axis term is
   strictly positive even at `m=0`. This proves one reference endpoint;
   it supplies neither the opposite endpoint nor the required slope.

## 3. Independent finite verification actually executed

The author's exact command passed unchanged:

```sh
python3 -I -B verify_all_period_reference_determinant.py --check
```

It checked the pinned source bytes and Git blob identities, six full
Clifford contractions, 1,792 exact pair cases, 336 central differences,
108 complete spin/color thermal recurrences, and 500 signed-ratio
determinant fixtures. Its controls retain the nearest-time contact,
detect reversed time differences, and detect deletion of the harmonic
contribution. The checked certificate distinguishes these finite
statements from the analytic theorem.

I also wrote and executed an independent rational-arithmetic check:

```sh
python3 -I -B review/verify_reference_pair_review.py
```

The output is preserved in `reference_pair_review_certificate.json`:
120 exact addition/diagonal cases, 2,400 pair lower bounds, and 60,000
signed scalar-ratio comparisons passed. A control with scalar ratio
outside the required interval gives a negative determinant and is
rejected. This independent check uses no floating-point decisions.

These programs verify finite algebra. The written inequalities above
are the argument for arbitrary periods and momenta.

## 4. Remaining physical estimate

The result is a useful explicit reference margin. A mass sequence below
`-c/log N`, with fixed positive `c`, is eventually outside every fixed
`|m|<=M/N` interval. Therefore the new uniform scaled-mass margin cannot
be silently applied to a Wilson additive bare-mass shift. A proved
mass/source/current comparison on the interacting trajectory is still
needed, together with the complete signed normalization, the admitted
trajectory domain, the opposite endpoint and the fixed-output-coupling
mass derivative. No frozen criterion, ownership record, or scientific
score is changed by this review.
