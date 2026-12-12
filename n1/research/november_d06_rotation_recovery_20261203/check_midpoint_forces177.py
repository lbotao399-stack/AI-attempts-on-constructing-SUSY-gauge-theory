#!/usr/bin/env python3
"""Exact R177 Wilson plane-force transport and midpoint Fourier identities."""
from itertools import product, permutations
from fractions import Fraction as F
from random import Random
import sympy as s

N = 4
E = (F(1), F(0), F(0), F(0))


def mult(a, b):
    p, x, y, z = a
    q, u, v, w = b
    return (p*q-x*u-y*v-z*w, p*u+q*x+y*w-z*v,
            p*v+q*y+z*u-x*w, p*w+q*z+x*v-y*u)


def inv(a):
    return (a[0], -a[1], -a[2], -a[3])


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def neg(a):
    return tuple(-x for x in a)


def scale(k, a):
    return tuple(k*x for x in a)


def alg(q):
    return add(q, neg(inv(q)))


def axisq(k, t):
    a = [(1-t*t)/(1+t*t), F(0), F(0), F(0)]
    a[k+1] = 2*t/(1+t*t)
    return tuple(a)


def step(x, i, j=1):
    z = list(x)
    z[i] = (z[i]+j) % N
    return tuple(z)


def path(U, x, p):
    Q = E
    for i, sg in p:
        if sg > 0:
            Q = mult(Q, U[x, i])
            x = step(x, i)
        else:
            x = step(x, i, -1)
            Q = mult(Q, inv(U[x, i]))
    return Q


def leaf(U, x, i, j, a, b):
    return alg(path(U, x, [(i, a), (j, b), (i, -a), (j, -b)]))


def shift(U, x, j, a, f):
    y = step(x, j, a)
    T = U[x, j] if a > 0 else inv(U[y, j])
    return mult(mult(T, f(y)), inv(T))


def main():
    V = list(product(range(N), repeat=3))
    rng = Random(773)
    lc = 0
    for _ in range(3):
        U = {(x, j): axisq(rng.randrange(3), F(rng.randrange(-6, 7), 7))
             for x in V for j in range(3)}
        for x in V:
            for i, j in permutations(range(3), 2):
                def f(a, b):
                    return lambda y: leaf(U, y, i, j, a, b)

                A, B, C, D = [f(a, b) for a, b in ((1, 1), (-1, 1), (1, -1), (-1, -1))]
                assert shift(U, x, j, -1, A) == neg(C(x))
                assert shift(U, x, j, -1, B) == neg(D(x))
                assert shift(U, x, i, -1, A) == neg(B(x))
                assert shift(U, x, i, -1, C) == neg(D(x))

                def two(y):
                    return scale(F(1, 4), add(A(y), neg(B(y))))

                def Fg(y):
                    return scale(F(1, 8), add(A(y), C(y)))

                def pair(y):
                    return scale(2, add(Fg(y), shift(U, y, i, -1, Fg)))

                assert add(two(x), neg(shift(U, x, j, -1, two))) == pair(x)
                lhs = add(add(shift(U, x, j, 1, two), shift(U, x, j, -1, two)),
                          scale(-2, two(x)))
                assert lhs == add(shift(U, x, j, 1, pair), neg(pair(x)))
                lc += 1

    # All reciprocal modes and both midpoint lift parities, with exact roots.
    cm = 0
    w = (1+s.I)/s.sqrt(2)
    for h in range(-12, 13):
        for k in range(4):
            fs = [F(rng.randrange(-7, 8), 5) for z in range(N)]
            ks = [fs[z]-fs[(h-z) % N] for z in range(N)]
            val = s.expand(sum(ks[z]*w**(k*(2*z-h)) for z in range(N)))
            assert s.simplify(s.re(val)) == 0
            cm += 1

    U = {(x, j): E for x in V for j in range(3)}
    x = (0, 0, 0)
    i, j, l = 0, 1, 2
    for sgn in (-1, 1):
        U[step(x, j, sgn), i] = axisq(i, F(1, 17))
        U[step(x, l, sgn), i] = axisq(i, F(-1, 17))
    Fs = [add(leaf(U, x, i, d, 1, 1), leaf(U, x, i, d, 1, -1)) for d in (j, l)]
    assert Fs[0] != scale(0, E) and add(*Fs) == scale(0, E)
    assert lc == 1152 and cm == 100
    print(f"{lc} exact noncommuting plane-force/transport fixtures; "
          f"{cm} midpoint sine fixtures; 1 actual force contrast fixture")


if __name__ == "__main__":
    main()
