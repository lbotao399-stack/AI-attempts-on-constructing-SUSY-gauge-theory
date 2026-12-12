#!/usr/bin/env python3
"""Exact R178 noncommuting lattice cube and finite Hodge-algebra checks."""
from fractions import Fraction as F
from itertools import permutations, product
from random import Random

import sympy as s


N = 4
E = (F(1), F(0), F(0), F(0))


def mul(a, b):
    p, x, y, z = a
    q, u, v, w = b
    return (p*q-x*u-y*v-z*w, p*u+q*x+y*w-z*v,
            p*v+q*y+z*u-x*w, p*w+q*z+x*v-y*u)


def inv(a):
    return (a[0], -a[1], -a[2], -a[3])


def axisq(k, t):
    a = [(1-t*t)/(1+t*t), F(0), F(0), F(0)]
    a[k+1] = 2*t/(1+t*t)
    return tuple(a)


def step(x, i, direction=1):
    y = list(x)
    y[i] = (y[i]+direction) % N
    return tuple(y)


def path(U, x, directions):
    Q = E
    for i, sign in directions:
        if sign > 0:
            Q = mul(Q, U[x, i])
            x = step(x, i)
        else:
            x = step(x, i, -1)
            Q = mul(Q, inv(U[x, i]))
    return Q


def P(U, x, i, j):
    return path(U, x, [(i, 1), (j, 1), (i, -1), (j, -1)])


def shift(U, x, j, f):
    T = U[x, j]
    return mul(mul(T, f(step(x, j))), inv(T))


def cubes():
    rng = Random(178)
    vertices = list(product(range(N), repeat=3))
    cases = 0
    for _ in range(5):
        U = {(x, j): axisq(rng.randrange(3), F(rng.randrange(-4, 5), 5))
             for x in vertices for j in range(3)}
        for x in vertices:
            for i, j, k in permutations(range(3), 3):
                q1 = mul(mul(P(U, x, i, j),
                             shift(U, x, j, lambda y: P(U, y, i, k))),
                         P(U, x, j, k))
                q2 = mul(mul(shift(U, x, i, lambda y: P(U, y, j, k)),
                             P(U, x, i, k)),
                         shift(U, x, k, lambda y: P(U, y, i, j)))
                q3 = mul(path(U, x, [(i, 1), (j, 1), (k, 1)]),
                         inv(path(U, x, [(k, 1), (j, 1), (i, 1)])))
                assert q1 == q2 == q3
                cases += 1
    assert cases == 1920
    return cases


def hodge():
    eye = s.eye(2)
    sig = [s.Matrix([[0, 1], [1, 0]]),
           s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1)]
    d = 3
    h = 2**d
    wedge = []
    for j in range(d):
        M = s.zeros(h)
        for n in range(h):
            if not n & (1 << j):
                M[n | (1 << j), n] = (-1)**((n & ((1 << j)-1)).bit_count())
        wedge.append(M)

    def rot(j, a):
        return ((1-a*a)*eye+2*s.I*a*sig[j])/(1+a*a)

    kp = s.kronecker_product
    cases = 0
    for angles in product([s.Rational(1, 5), s.Rational(2, 5), s.Rational(3, 5)], repeat=3):
        D = [rot(j, t)-eye for j, t in enumerate(angles)]
        dmat = sum((kp(wedge[j], D[j]) for j in range(d)), s.zeros(2*h))
        L = kp(s.eye(h), sum((B.H*B for B in D), s.zeros(2)))
        L += sum((kp(wedge[j]*wedge[i].H, D[j]*D[i].H-D[i].H*D[j])
                  for i in range(d) for j in range(d)), s.zeros(2*h))
        assert (dmat*dmat.H+dmat.H*dmat-L).applyfunc(s.expand) == s.zeros(2*h)
        cases += 1
    assert cases == 27
    return cases


if __name__ == "__main__":
    print(cubes(), "exact transported noncommuting cube identities;",
          hodge(), "exact Hodge creation-annihilation checks")
