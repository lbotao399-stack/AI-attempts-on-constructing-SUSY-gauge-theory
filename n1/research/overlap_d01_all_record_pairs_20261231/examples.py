"""Exact checks for the algebraic examples in LIMITS.md. Standard library, Python 3.9+."""
from fractions import Fraction as F
from itertools import product


def check(condition):
    if not condition:
        raise ArithmeticError("comparison failed")


def add(a, b):
    return tuple(tuple(u + v for u, v in zip(row, col)) for row, col in zip(a, b))


def scale(k, a):
    return tuple(tuple(k * u for u in row) for row in a)


def tr(a):
    return tuple(zip(*a))


def mul(a, b):
    return tuple(tuple(sum(u*v for u, v in zip(row, col)) for col in tr(b)) for row in a)


def pf(a):
    check(a == scale(-1, tr(a)))
    return a[0][1]*a[2][3] - a[0][2]*a[1][3] + a[0][3]*a[1][2]


I = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
J = ((0, 0, 1, 0), (0, 0, 0, 1), (-1, 0, 0, 0), (0, -1, 0, 0))
C = ((0, 1, 0, 0), (-1, 0, 0, 0), (0, 0, 0, -1), (0, 0, 1, 0))
G = tuple(tuple(int(i == j) * (1 if i < 2 else -1) for j in range(4)) for i in range(4))


def block(z, sign, m):
    d = scale(1/(1+z*z), add(I, scale(sign*z, J)))
    dm = add(scale(m, I), scale(1-m, d))
    h = 1 + m*m*z*z
    k = scale(1/h, add(scale(m*z*z, I), scale(-sign*z, J)))
    check(add(d, tr(d)) == scale(2, mul(tr(d), d)))
    check(mul(mul(G, d), G) == tr(d))
    check(mul(dm, k) == add(I, scale(-1, d)))
    check(mul(k, tr(k)) == scale(z*z/h, I))
    check(pf(mul(C, dm)) == pf(C) * h/(1+z*z))
    check(k[0][2] == -sign*z/h)


def compare(n, g):
    y = g/n**2
    for z, sign, m in product((F(0), F(n), 1/(2*g)), (-1, 1), (F(0), y/2, y, F(1))):
        block(z, sign, m)
    # Active subset of 3*n**2 blocks, uniformly placed among 3*n**4.
    count = 3*n**2
    prob = F(count, 3*n**4)
    check((1 + y**2*n**2)**count - 1 <= 4*g**2)
    check((prob*n)**2 >= F(1, 1+n**2))
    # Two records with original, post-vacuum probabilities g**2 and 1-g**2.
    count = 3*n**4
    z = 1/(2*g)
    ratio = (1+y*y*z*z)**count
    check(g**2*(ratio-1) <= 3*g**2)
    h = 1 + y*y*z*z/4
    delta = g*g*z*(h**(count-1)-1)
    check(g/16 <= delta <= 3*g/2)
    separate = g*g*z*(h**(count-1)/(1+g*g*(h**count-1))-1)
    check(separate >= g/32)


if __name__ == "__main__":
    trials = 0
    for order, power in product(range(2, 7), range(2, 14)):
        compare(order, F(1, 2**power))
        trials += 1
    print(f"PASS {trials} parameter pairs, {24*trials} exact matrix checks, two ensembles")
