"""Exact finite checks for the marked Wilson staple bounds."""
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial


def positive_pivots(matrix):
    """Sylvester inertia test by congruence, on exact nonzero pivots."""
    a = [row[:] for row in matrix]
    pivots = []
    for j in range(len(a)):
        v = a[j][j]
        assert v
        pivots.append(v > 0)
        for i in range(j+1, len(a)):
            for k in range(j+1, len(a)):
                a[i][k] -= a[i][j]*a[j][k]/v
    return pivots


def compressed_gamma(alpha, size, upper):
    moments = [F(1)]
    for i in range(2*size-1):
        moments.append(moments[-1]*(alpha+i+1))
    return [[upper*moments[i+j]-moments[i+j+1] for j in range(size)]
            for i in range(size)]


def check_gamma():
    denominator = 10**12
    lo = F(16820970077828, denominator)
    hi = lo + F(1, denominator)
    for ell in range(6):
        alpha = F(2*ell+1, 2)
        n = 6-ell
        assert all(positive_pivots(compressed_gamma(alpha, n, hi)))
        pivots = positive_pivots(compressed_gamma(alpha, n, lo))
        assert pivots == [True] * (n-1) + [ell != 0]
    print('sharp degree-five endpoint lies strictly between', lo, 'and', hi)


def exp_lower(x, degree):
    return sum(F(x)**j / factorial(j) for j in range(degree+1))


def check_absolute_and_signed():
    gamma_tail = 6*F(2,3)**5*28**6/(1-F(6,28))**2
    assert 2*gamma_tail < exp_lower(21, 28)
    assert exp_lower(F(21,10), 10) > 8
    assert exp_lower(F(68,25), 12) > 15
    assert 42-F(21,20)-12*F(68,25) > 8
    print('absolute polynomial tail and signed-vacuum exponential constants passed')


def colour(x, mu):
    return mu, sum(x[j] for j in range(4) if j != mu) % 3


def step(x, mu, n):
    nxt = list(x)
    nxt[mu] = (nxt[mu]+1) % n
    return tuple(nxt)


def check_colours():
    faces = 0
    for n in (36,39):
        for x in product((0,1,2,n-1), repeat=4):
            for mu, nu in combinations(range(4), 2):
                colours = (colour(x, mu), colour(step(x,mu,n), nu),
                           colour(step(x,nu,n), mu), colour(x, nu))
                assert len(set(colours)) == 4
                faces += 1
    print('distinct link colours on', faces, 'representative torus faces')


def check_flux():
    # Link phases are third roots of unity, stored as exponents modulo 3.
    def link(x, mu):
        return x[1] % 3 if mu == 2 else 0

    def face(x, mu, nu, n):
        return (link(x,mu)+link(step(x,mu,n),nu)-link(step(x,nu,n),mu)-link(x,nu)) % 3

    for n in (36,39):
        for x in product((0,1,n-1), repeat=4):
            for mu in range(4):
                phases = []
                for nu in range(4):
                    if nu == mu:
                        continue
                    back = list(x)
                    back[nu] = (back[nu]-1) % n
                    phases.extend([face(x,mu,nu,n), -face(tuple(back),mu,nu,n) % 3])
                assert phases.count(1) == phases.count(2)
                aligned = phases.count(0) - phases.count(1)
                assert aligned == (3 if mu in (1,2) else 6)
            energy = sum(0 if face(x,mu,nu,n) == 0 else F(3,2)
                         for mu, nu in combinations(range(4),2))
            assert energy == F(3,2)
    print('periodic flux staples and action passed')

if __name__ == '__main__':
    check_gamma()
    check_absolute_and_signed()
    check_colours()
    check_flux()
