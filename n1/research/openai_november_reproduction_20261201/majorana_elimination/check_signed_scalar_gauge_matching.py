"""Exact mixed-source curvature and Maxwell covariance checks."""
from itertools import combinations, product

import sympy as sp


def check_joint_transfer(n):
    # The three rows are spatial states; their gauge marks multiply on the left
    # of a noncommuting transfer congruence. Scalar x=e^s has x=1 at baseline.
    lift = sp.Matrix([[1, 1, 0], [0, 2, -1], [1, 0, 1]])
    g = sp.diag(-1, 0, 1)
    middle = sp.diag(2, 3, 4)
    transfer = lift.T*middle*lift
    first = [lift.T*lift, lift.T*middle*g*lift]
    second = [[first[0], lift.T*g*lift], [lift.T*g*lift, lift.T*middle*g**2*lift]]
    powers = [transfer**i for i in range(n+1)]
    z = powers[n].trace()
    means = [(powers[n-1]*m).trace()/z for m in first]
    h = sp.zeros(2*n)
    for a, b, i, j in product(range(2), range(2), range(n), range(n)):
        lag = (j-i) % n
        term = (powers[n-1]*second[a][b] if lag == 0 else
                powers[n-lag-1]*first[a]*powers[lag-1]*first[b])
        h[a*n+i, b*n+j] = term.trace()/z-means[a]*means[b]
    assert h.is_symmetric()
    d, c = h[n:, n:], h[:n, n:]
    assert d.is_positive_definite
    assert (h[:n, :n]-c*d.inv()*c.T-sp.Rational(3, 16)*sp.eye(n)).is_positive_definite
    assert sum(d) >= n*d[0, 0]


def check_maxwell():
    assert (sp.Rational(8, 27)+sp.Rational(1, 20))**2 < sp.Rational(1, 8)
    covariance = sp.Symbol('c', real=True)
    det = sp.Matrix([[sp.Rational(3, 2), covariance], [covariance, sp.Rational(3, 2)]]).det()
    assert sp.expand(det-sp.Rational(9, 4)*(1-4*covariance**2/9)) == 0
    # Discrete exact-curl symbol, including non-real lattice momenta.
    faces = list(combinations(range(4), 2))
    for phase in product((1, -1, sp.I, -sp.I), repeat=4):
        d = [v-1 for v in phase]
        energy = sum(v*sp.conjugate(v) for v in d).expand()
        if not energy:
            continue
        p, q = faces.index((1, 2)), faces.index((0, 1))
        def curlrow(i, j, k):
            return d[i]*int(j == k)-d[j]*int(i == k)
        a = sum(curlrow(*faces[p], k)*sp.conjugate(curlrow(*faces[q], k)) for k in range(4))
        product_sq = (a*sp.conjugate(a)).expand()
        assert product_sq == (d[0]*sp.conjugate(d[0])*d[2]*sp.conjugate(d[2])).expand()
        assert energy <= 16
    assert 4*sp.Rational(4, 256) == sp.Rational(1, 16)


def check_inverse_constants():
    assert 1/(1-sp.Rational(13, 64))-1 < sp.Rational(1, 3)
    for variance, divisor in [(sp.Rational(1, 20), 2048), (sp.Rational(1, 160), 16384)]:
        assert (1+4/variance)/divisor < sp.Rational(1, 16)
        assert sp.Rational(2, divisor) < variance
    assert sp.Rational(216, 512) < sp.Rational(1, 2)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    for period in range(3, 7):
        check_joint_transfer(period)
    check_maxwell()
    check_inverse_constants()
    print('Four joint temporal Hessians, 255 nonzero curl symbols, and both inverse bounds passed.')
