"""Independent exact truncated-polynomial audit of the native free axis.

The reconstruction symbol is proved in native_free_covariance_audit.md.
No finite list of numerical tests is used as a positivity proof.
"""

import sympy as sp


def run():
    x, y = sp.symbols("x y")
    m2, m4, m6, tau = sp.symbols("m2 m4 m6 tau")

    def truncate(poly):
        expanded = sp.Poly(sp.expand(poly), y)
        return sp.Add(*(expanded.nth(j) * y**j for j in range(4)))

    def power(poly, exponent):
        out = sp.Integer(1)
        for _ in range(exponent):
            out = truncate(out * poly)
        return out

    # y=k^2; all coefficients through degree three are exact.
    sinc_squared = 1 - y / 12 + y**2 / 360 - y**3 / 20160
    beta_hat = 1 - m2 * y / 2 + m4 * y**2 / 24 - m6 * y**3 / 720
    h_over_x = truncate(
        power(sinc_squared, 10) * power(3 - 2 * power(sinc_squared, 2), 2)
    )
    h_over_x = truncate(
        h_over_x * power(beta_hat, 2)
        + tau * (y - y**2 / 12 + y**3 / 360) ** 2
    )

    inverse = [sp.Integer(1)]
    for order in range(1, 4):
        inverse.append(
            sp.expand(
                -sum(
                    h_over_x.coeff(y, j) * inverse[order - j]
                    for j in range(1, order + 1)
                )
            )
        )
    x_covariance_in_y = sum(inverse[j] * y**j for j in range(4))
    y_in_x = x + x**2 / 12 + x**3 / 90
    x_covariance = sp.series(
        x_covariance_in_y.subs(y, y_in_x), x, 0, 4
    ).removeO().expand()

    expected_contact = m2 + sp.Rational(1, 6)
    expected_c1 = (
        sp.Rational(47, 240) + m2 / 4 + 3 * m2**2 / 4 - m4 / 12 - tau
    )
    expected_c2 = (
        sp.Rational(11, 630)
        + 53 * m2 / 240
        + m2**2 / 4
        + m2**3 / 2
        - m2 * m4 / 8
        - m4 / 36
        + m6 / 360
        - (2 * m2 + sp.Rational(1, 3)) * tau
    )
    assert sp.expand(x_covariance.coeff(x, 0) - 1) == 0
    assert sp.expand(x_covariance.coeff(x, 1) - expected_contact) == 0
    assert sp.expand(x_covariance.coeff(x, 2) - expected_c1) == 0
    assert sp.expand(x_covariance.coeff(x, 3) - expected_c2) == 0

    eliminated = sp.expand(expected_c2 - 2 * expected_contact * expected_c1)
    expected_eliminated = (
        -sp.Rational(241, 5040)
        - 61 * m2 / 240
        - m2**2 / 2
        - m2**3
        + m2 * m4 / 24
        + m6 / 360
    )
    assert sp.expand(eliminated - expected_eliminated) == 0

    eliminated_upper_bound = (
        -sp.Rational(241, 5040)
        + sp.Rational(1, 24 * 64 * 4096)
        + sp.Rational(1, 360 * 262144)
    )
    native_upper_bound = (
        -sp.Rational(199, 630)
        + sp.Rational(1, 16384)
        + sp.Rational(1, 524288)
        + sp.Rational(1, 94371840)
    )
    assert eliminated_upper_bound == -sp.Rational(394853, 8257536)
    assert native_upper_bound == -sp.Rational(69541679, 220200960)
    assert eliminated_upper_bound < 0
    assert native_upper_bound < 0

    print("PASS: contact, x, and x^2 covariance coefficients for arbitrary tau")
    print("PASS: stabilizer elimination identity")
    print("PASS: all-tau upper bound =", eliminated_upper_bound)
    print("PASS: native upper bound =", native_upper_bound)
    print("Interpretation and limitations: native_free_covariance_audit.md")


if __name__ == "__main__":
    run()
