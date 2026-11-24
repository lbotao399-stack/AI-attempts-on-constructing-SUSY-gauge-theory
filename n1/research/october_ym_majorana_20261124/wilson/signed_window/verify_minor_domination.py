"""Exact nonnormal signed Wilson form, complementary pairs and mass optimization."""

from itertools import combinations
import sympy as sp


def main():
    delta = sp.Rational(1, 3000)
    d = sp.Matrix([[0, 0, 0], [0, 2, 1], [0, -1, 3]])
    eye = sp.eye(3)
    for h in (delta, sp.Rational(1, 3), sp.Integer(6)):
        plus, minus = d+h*eye, d-delta*eye
        diff = plus.T*plus-minus.T*minus
        assert diff == (h+delta)*(d.T+d+(h-delta)*eye)
        assert diff.is_positive_semidefinite
    # Rank-deficient skew diagonal form: saturated coefficients are exactly
    # the products of complementary pairs, including their kernel strata.
    for amplitudes in ((7, 4, 0), (11, 6, 5), (0, 0, 0)):
        for k in range(4):
            assert max(sp.prod(x) for x in combinations(amplitudes, 3-k)) == (
                sp.prod(amplitudes[:3-k]))
    n, k, h = sp.symbols('n k h', positive=True)
    log_objective = n*sp.log(1+h)-k*sp.log(h)
    assert sp.simplify(sp.diff(log_objective,h).subs(h,k/(n-k))) == 0
    print('PASS: exact signed positive-form comparison, complementary minor '
          'products at all tested nullities, and optimized positive mass.')


if __name__ == '__main__':
    main()
