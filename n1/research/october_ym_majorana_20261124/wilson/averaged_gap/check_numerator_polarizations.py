"""Check both centered signs and the two-atom folded spin cancellation exactly."""

from fractions import Fraction as F
from itertools import product


def add(*matrices):
    return tuple(map(sum, zip(*matrices)))


def scale(factor, matrix):
    return tuple(factor*x for x in matrix)


def read(atoms, spin, u, n):
    return add(*(add(scale(q**u, weights[spin]), scale(q**(n-u), weights[1-spin]))
                 for q, weights in atoms))


def spin_gap(atoms, u, n):
    return add(read(atoms, 0, u, n), scale(-1, read(atoms, 1, u, n)))


def numerator(atoms, t, n):
    derivatives = []
    for spin in (0, 1):
        derivative = scale(F(1, 2), add(read(atoms, spin, t+1, n),
                                       scale(-1, read(atoms, spin, t-1, n))))
        electric, mixed, magnetic = derivative
        derivatives.append((electric+2*mixed+magnetic, electric-magnetic))
    (p, d), (q, e) = derivatives
    return p*e-q*d


def positive_parts(difference):
    diagonal = sum(map(abs, difference))
    common = (diagonal, 0, diagonal)
    matrices = [add(common, scale(sign*F(1, 2), difference)) for sign in (1, -1)]
    for a, h, b in matrices:
        assert a >= 0 and b >= 0 and a*b >= h*h
    return matrices


def check_atoms(t):
    n = 3*t
    base = F(2592, 2593)
    atoms = [(base*F(7, 8), [(5, -1, 2), (1, 1, 7)]),
             (base*F(4, 5), [(2, 1, 4), (6, -2, 3)])]
    assert numerator(atoms, t, n) != 0
    q1, q2 = base, base*F(t, t+1)
    entries = [[q**u - q**(n-u) for q in (q1, q2)] for u in (t-1, t+1)]
    (a, b), (c, d) = entries
    determinant = a*d-b*c
    assert determinant != 0
    low, high = [scale(-1, spin_gap(atoms, u, n)) for u in (t-1, t+1)]
    first = scale(1/determinant, add(scale(d, low), scale(-b, high)))
    second = scale(1/determinant, add(scale(-c, low), scale(a, high)))
    atoms.extend(((q1, positive_parts(first)), (q2, positive_parts(second))))
    assert spin_gap(atoms, t-1, n) == spin_gap(atoms, t+1, n) == (0, 0, 0)
    assert numerator(atoms, t, n) == 0


def check_coefficient():
    count = 0
    for b1, e1, first, second in product(range(-3, 4), range(-4, 5), (-1, 1), (-1, 1)):
        b2, e2 = 4, 5
        s = (F(first*b2, 2), F(first*b1, 2))
        tau = (F(second*e2, 2), F(second*e1, 2))
        result = (s[1]*tau[0] - s[0]*tau[1])/2
        assert result == F(first*second, 8)*(b1*e2-b2*e1)
        count += 1
    return count


if __name__ == '__main__':
    print('centered-sign and spin coefficients:', check_coefficient())
    for t in (6, 8, 12, 17):
        check_atoms(t)
    print('four rational folded models have exactly zero numerator after correction')
