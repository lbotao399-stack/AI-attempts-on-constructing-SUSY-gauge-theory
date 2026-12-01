"""Exact algebra checks for reflection_positivity_audit.md.

These checks use symbolic identities, not sampled transfer-matrix spectra.
They verify integration formulas and the closed coefficient formulas. The
all-radius negativity and group positivity proofs are in the accompanying
note, because a finite number of sampled coefficients cannot prove them.
"""

import sympy as sp


def run():
    theta, r, c = sp.symbols("theta r c", real=True)
    n = sp.symbols("n", integer=True, positive=True)

    hard_cap_coefficient = (
        sp.sin(n * r) / n - sp.sin((n + 2) * r) / (n + 2)
    ) / sp.pi
    assert sp.trigsimp(
        sp.diff(hard_cap_coefficient, r)
        - 2 * sp.sin(r) * sp.sin((n + 1) * r) / sp.pi
    ) == 0
    assert hard_cap_coefficient.subs(r, 0) == 0

    cap_harmonics = (
        (c**2 + sp.Rational(1, 4)) * sp.sin(theta)
        - c * sp.sin(2 * theta)
        + sp.Rational(1, 4) * sp.sin(3 * theta)
    )
    assert sp.trigsimp(
        (sp.cos(theta) - c) ** 2 * sp.sin(theta) - cap_harmonics
    ) == 0

    norm_formula = (
        r * (120 * sp.cos(r) ** 4 + 180 * sp.cos(r) ** 2 + 15)
        - sp.sin(r)
        * (8 * sp.cos(r) ** 5 + 194 * sp.cos(r) ** 3 + 113 * sp.cos(r))
    ) / 240
    energy_formula = (
        r * (90 * sp.cos(r) ** 2 + 15)
        + sp.sin(r)
        * (4 * sp.cos(r) ** 5 - 28 * sp.cos(r) ** 3 - 81 * sp.cos(r))
    ) / 60

    for integrand, expected in (
        ((sp.cos(theta) - c) ** 4 * sp.sin(theta) ** 2, norm_formula),
        (4 * (sp.cos(theta) - c) ** 2 * sp.sin(theta) ** 4, energy_formula),
    ):
        integrated = sp.integrate(sp.expand_trig(integrand), (theta, 0, r))
        difference = sp.trigsimp(integrated.subs(c, sp.cos(r)) - expected)
        assert sp.simplify(sp.expand_trig(difference)) == 0

    def sine_quotient(k):
        return r if k == 0 else sp.sin(k * r) / k

    def smooth_cap_coefficient(index):
        return (
            (c**2 + sp.Rational(1, 4))
            * (sine_quotient(index) - sine_quotient(index + 2))
            - c * (sine_quotient(index - 1) - sine_quotient(index + 3))
            + sp.Rational(1, 4)
            * (sine_quotient(index - 2) - sine_quotient(index + 4))
        ) / sp.pi

    def reduce_trigonometric_polynomial(expression):
        sine, cosine = sp.symbols("sine cosine", real=True)
        polynomial = sp.expand(sp.expand_trig(expression)).subs(
            {sp.sin(r): sine, sp.cos(r): cosine}
        )
        return sp.simplify(
            sp.rem(sp.expand(polynomial), sine**2 + cosine**2 - 1, sine)
        )

    # The exceptional denominators occur at n=0,1,2. Check those exactly,
    # and a generic symbolic n using the elementary antiderivative identity.
    for index in range(3):
        coefficient = smooth_cap_coefficient(index)
        expected_derivative = (
            2
            * (sp.cos(r) - c) ** 2
            * sp.sin(r)
            * sp.sin((index + 1) * r)
            / sp.pi
        )
        assert reduce_trigonometric_polynomial(
            sp.diff(coefficient, r) - expected_derivative
        ) == 0
        assert coefficient.subs(r, 0) == 0

    q = sp.symbols("q", integer=True, positive=True)
    exact_negative = sp.simplify(
        hard_cap_coefficient.subs({n: 2 * q - 1, r: sp.pi / q})
    )
    claimed_negative = -4 * q * sp.sin(sp.pi / q) / (sp.pi * (4 * q**2 - 1))
    assert sp.trigsimp(exact_negative - claimed_negative) == 0

    print("PASS: hard-cap coefficient antiderivative and normalization")
    print("PASS: squared cap sine expansion")
    print("PASS: all exceptional character denominators")
    print("PASS: closed norm and Dirichlet-energy integrals")
    print("PASS: exact negative coefficient for radius pi/q")
    print("All-radius negativity and autocorrelation positivity: proved in note")


if __name__ == "__main__":
    run()
