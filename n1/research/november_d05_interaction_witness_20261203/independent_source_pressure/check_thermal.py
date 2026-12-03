"""Exact finite checks of the transfer interpolation's sharpness example."""

from fractions import Fraction
from itertools import product

import sympy as sp


def projection(vector):
    return vector * vector.T / vector.dot(vector)


def leading_fraction(expression, parameter, power):
    """Extract the leading rational coefficient after dividing by q**power."""
    numerator, denominator = sp.cancel(expression / parameter**power).as_numer_denom()
    assert denominator.subs(parameter, 0) != 0
    return sp.cancel(numerator.subs(parameter, 0) / denominator.subs(parameter, 0))


def check_family(root):
    # D^(1/4) = diag(1,q,k^(1/4)*q); a rational root keeps all matrices exact.
    q = sp.Symbol("q", positive=True)
    quarter = sp.diag(1, q, root * q)
    weight = quarter**4
    partition = sp.trace(weight)
    v = sp.Matrix([q**2, 1, 1])
    w = sp.Matrix([1, 1, -1 - q**2])
    h = projection(v)
    x = projection(w)

    assert v.dot(w) == 0
    for matrix in (h * x, x * h, h**2 - h, x**2 - x):
        assert all(sp.cancel(entry) == 0 for entry in matrix)

    mean_h = sp.cancel(sp.trace(weight * h) / partition)
    mean_x = sp.cancel(sp.trace(weight * x) / partition)
    centered_x = x - mean_x * sp.eye(3)
    correlations = []
    for steps in range(5):
        raw = sp.trace(h * quarter**steps * x * quarter**(4 - steps)) / partition
        corr = sp.trace(h * quarter**steps * centered_x * quarter**(4 - steps)) / partition
        assert sp.cancel(corr - raw + mean_h * mean_x) == 0
        correlations.append(sp.cancel(corr))
    assert sp.cancel(correlations[0] + mean_h * mean_x) == 0
    for steps in range(3):
        assert sp.cancel(correlations[steps] - correlations[4 - steps]) == 0

    mean_lead = leading_fraction(mean_h, q, 4)
    corr_lead = leading_fraction(correlations[1], q, 3)
    assert mean_lead == (2 + root**4) / 2
    assert corr_lead == (1 - root) / 6

    for denominator, steps in product((3, 7, 19), range(5)):
        value = sp.Rational(1, denominator)
        mu = mean_h.subs(q, value)
        cov = abs(correlations[steps].subs(q, value))
        d = min(steps, 4 - steps)
        # h is a projection, so <h^2>=mu and c=1 in this example.
        assert cov**4 <= mu**(2 + d)
        if steps in (0, 2, 4):
            assert cov <= mu
    print(f"k={root**4}, tau=1/4: lim mu/q^4={mean_lead}, lim C/q^3={corr_lead}")


def main():
    for root in (sp.Rational(2), sp.Rational(1, 2)):
        check_family(root)
    delta = Fraction(1, 17)
    # Antipodal commuting example X=h with spectrum {0,1}.
    variance = delta - delta**2
    assert variance == Fraction(16, 289)
    print("Source centering, contact, both arcs, sharpness and rational bound checks passed.")


if __name__ == "__main__":
    main()
