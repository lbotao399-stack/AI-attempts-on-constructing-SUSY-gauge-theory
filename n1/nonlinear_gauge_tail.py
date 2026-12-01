"""Exact rational bounds for the Wilson-path sums in nonlinear_gauge_action.md.

Inputs are certified envelopes ||S(d)|| <= amplitude * ratio**|d|_1,
with rational amplitude >= 0 and 0 < ratio < 1. This program does not
manufacture an envelope for Craig's unspecified reconstruction. Given one,
every result is a rational upper bound, with no floating-point arithmetic.
The finite-radius action remains exactly gauge invariant and nonnegative;
its Hessian is generally different from the exact infinite-sum Hessian.
"""

from fractions import Fraction


def rational(value):
    if not isinstance(value, (int, Fraction)):
        raise TypeError("Use an integer or Fraction, not a floating-point value.")
    return Fraction(value)


def envelope(amplitude, ratio):
    amplitude, ratio = rational(amplitude), rational(ratio)
    if amplitude < 0 or not 0 < ratio < 1:
        raise ValueError("Require amplitude >= 0 and 0 < ratio < 1.")
    return amplitude, ratio


def kernel_norm_bound(amplitude, ratio):
    amplitude, ratio = envelope(amplitude, ratio)
    return amplitude * ((1 + ratio) / (1 - ratio)) ** 4


def first_moment_bound(amplitude, ratio):
    amplitude, ratio = envelope(amplitude, ratio)
    return 8 * amplitude * ratio * (1 + ratio) ** 3 / (1 - ratio) ** 5


def tail_bound(amplitude, ratio, radius):
    """Bound the sum over all integer displacements with |d|_1 > radius."""
    amplitude, ratio = envelope(amplitude, ratio)
    if not isinstance(radius, int) or radius < 0:
        raise ValueError("The radius must be a nonnegative integer.")
    first = radius + 1
    return Fraction(8, 3) * amplitude * ratio ** first * (
        Fraction(first ** 3 + 2 * first, 1) / (1 - ratio)
        + (3 * first ** 2 + 2) * ratio / (1 - ratio) ** 2
        + 3 * first * ratio * (1 + ratio) / (1 - ratio) ** 3
        + ratio * (1 + 4 * ratio + ratio ** 2) / (1 - ratio) ** 4
    )


def action_error_bound(amplitude, ratio, radius, curvature_square_norm):
    """Bound |S_g - S_g^(radius)| for any admissible background/volume."""
    curvature_square_norm = rational(curvature_square_norm)
    if curvature_square_norm < 0:
        raise ValueError("The squared curvature norm must be nonnegative.")
    total = kernel_norm_bound(amplitude, ratio)
    tail = tail_bound(amplitude, ratio, radius)
    return curvature_square_norm * tail * (2 * total - tail) / 2


def hessian_error_bound(amplitude, ratio, radius):
    """Uniform operator bound, since ||d_q||^2 = sum |q_mu|^2 <= 16."""
    total = kernel_norm_bound(amplitude, ratio)
    tail = tail_bound(amplitude, ratio, radius)
    return 16 * tail * (2 * total - tail)


def radius_for_action_bound(amplitude, ratio, curvature_square_norm, tolerance):
    """Return the smallest radius whose *certified bound* meets tolerance."""
    amplitude, ratio = envelope(amplitude, ratio)
    curvature_square_norm, tolerance = rational(curvature_square_norm), rational(tolerance)
    if curvature_square_norm < 0 or tolerance <= 0:
        raise ValueError("Require nonnegative squared norm and positive tolerance.")

    def meets(radius):
        return action_error_bound(amplitude, ratio, radius, curvature_square_norm) <= tolerance

    if meets(0):
        return 0
    lower, upper = 0, 1
    while not meets(upper):
        lower, upper = upper, 2 * upper
    while upper - lower > 1:
        middle = (lower + upper) // 2
        if meets(middle):
            upper = middle
        else:
            lower = middle
    return upper


def coercivity_certificate(s_amplitude, s_ratio, t_amplitude, t_ratio):
    """Sufficient admissibility bound and lower/upper curvature coefficients.

    The two supplied envelopes are for the exact square root and its inverse.
    N(d,e) <= |d|_1 |e|_1 bounds both path-error constants by the same product.
    A strict margin 1/60 enforces the existing requirement epsilon < 1/30.
    """
    s_amplitude, s_ratio = envelope(s_amplitude, s_ratio)
    t_amplitude, t_ratio = envelope(t_amplitude, t_ratio)
    s_total = kernel_norm_bound(s_amplitude, s_ratio)
    t_total = kernel_norm_bound(t_amplitude, t_ratio)
    if s_total * t_total < 1:
        raise ValueError("Inverse-kernel envelopes must have norm-bound product >= 1.")
    path = first_moment_bound(s_amplitude, s_ratio) * first_moment_bound(t_amplitude, t_ratio)
    return {
        "path_error_upper_bound": path,
        "admissibility_upper_bound": min(Fraction(1, 60), 1 / (2 * (1 + path))),
        "curvature_lower_coefficient": 1 / (8 * t_total ** 2),
        "curvature_upper_coefficient": s_total ** 2 / 2,
    }


def check_certificates():
    # Independent generating-function derivation of the four-dimensional
    # shell counts and the complete tail, rather than a finite tail sample.
    import sympy as sp

    u = sp.symbols("u")
    generating = ((1 + u) / (1 - u)) ** 4
    geometric = 1 / (1 - u)
    first = u * sp.diff(geometric, u)
    second = u * sp.diff(first, u)
    third = u * sp.diff(second, u)
    assert sp.cancel(generating - 1 - sp.Rational(8, 3) * (third + 2 * first)) == 0
    assert sp.cancel(u * sp.diff(generating, u) - 8 * u * (1 + u) ** 3 / (1 - u) ** 5) == 0

    # Enumerate lattice shells independently by convolving four 1D counts.
    counts = [1] + [0] * 12
    for _ in range(4):
        counts = [sum(counts[j] * (1 if n == j else 2) for j in range(n + 1))
                  for n in range(13)]
    assert counts[0] == 1
    assert all(counts[n] == Fraction(8, 3) * (n ** 3 + 2 * n) for n in range(1, 13))

    # Complete rational identity for each cutoff, including its endpoint.
    for radius in range(13):
        a = radius + 1
        direct = sp.Rational(8, 3) * u ** a * (
            third + 3 * a * second + (3 * a ** 2 + 2) * first
            + (a ** 3 + 2 * a) * geometric
        )
        partial = sum(counts[n] * u ** n for n in range(radius + 1))
        assert sp.cancel(generating - partial - direct) == 0
        for ratio in (Fraction(1, 3), Fraction(1, 2), Fraction(3, 4)):
            assert tail_bound(2, ratio, radius) == Fraction(
                2 * direct.subs(u, sp.Rational(ratio.numerator, ratio.denominator))
            )

    amplitude, ratio, norm, tolerance = 2, Fraction(1, 2), 7, Fraction(1, 10 ** 8)
    radius = radius_for_action_bound(amplitude, ratio, norm, tolerance)
    assert action_error_bound(amplitude, ratio, radius, norm) <= tolerance
    assert radius == 0 or action_error_bound(amplitude, ratio, radius - 1, norm) > tolerance
    certificate = coercivity_certificate(2, Fraction(1, 2), 3, Fraction(1, 3))
    assert certificate["admissibility_upper_bound"] < Fraction(1, 30)
    assert certificate["admissibility_upper_bound"] * certificate["path_error_upper_bound"] < Fraction(1, 2)
    assert radius_for_action_bound(0, Fraction(1, 2), 7, tolerance) == 0
    assert radius_for_action_bound(2, Fraction(1, 2), 0, tolerance) == 0
    print("Exact Z^4 shell generating function, full tail, and first moment passed.")
    print(f"Example envelope C=2, u=1/2, ||X||^2=7: least certified radius for error <= 1/100000000 is {radius}.")
    print("Rational action/Hessian bounds and volume-uniform coercivity certificate passed.")
    print("Envelope constants are inputs; no bound for an unspecified reconstruction is invented.")


if __name__ == "__main__":
    check_certificates()
