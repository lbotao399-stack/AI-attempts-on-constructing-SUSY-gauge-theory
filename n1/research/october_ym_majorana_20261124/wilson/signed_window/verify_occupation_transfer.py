"""Exact operator-order and normalization checks in a noncommuting transfer."""

from itertools import product
import sympy as sp


def main():
    t = sp.Matrix([[10, 1, 5], [1, 10, -5], [5, -5, 10]])
    assert [t[:k, :k].det() for k in (1, 2, 3)] == [10, 99, 440]
    z = sp.symbols('z')
    for k in range(1, 8):
        for s in (1, 2):
            transfer = t**s
            weights = [0] * (k + 1)
            for word in product(range(3), repeat=k):
                mark = sum(state == 0 for state in word)
                weights[mark] += sp.prod(transfer[word[i-1], word[i]] for i in range(k))
            expected = sp.Poly(sp.trace((sp.diag(z, 1, 1) * transfer)**k), z)
            assert weights == [expected.nth(i) for i in range(k + 1)]
            assert min(weights) >= 0 and sum(weights) == sp.trace(t**(k*s))
    x, y = sp.symbols('x y')
    tri = sp.Poly(sp.trace((sp.diag(x, y, z) * t)**3), x, y, z)
    assert tri.coeff_monomial(x*y*z) == -150
    print('PASS binary full-history occupation sums, temporal decimation and three-label obstruction')


if __name__ == '__main__':
    main()
