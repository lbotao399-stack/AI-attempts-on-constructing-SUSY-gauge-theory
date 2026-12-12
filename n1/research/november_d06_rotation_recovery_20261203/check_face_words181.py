#!/usr/bin/env python3
"""Exact finite face-swap and adjoint-trace checks for R181."""
from fractions import Fraction as F
from itertools import permutations, product
from random import Random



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


def tr_adj(q):
    return 4*q[0]**2-1


def transpose(M):
    return list(map(list, zip(*M)))


def adj(q):
    axes = ((F(0), F(1), F(0), F(0)), (F(0), F(0), F(1), F(0)), (F(0), F(0), F(0), F(1)))
    return transpose([list(mul(mul(q, a), inv(q))[1:]) for a in axes])


def tr_square(R):
    return sum((x-int(i==j))**2 for i, row in enumerate(R) for j,x in enumerate(row))


def check_swaps():
    rng = Random(181)
    vertices = list(product(range(N), repeat=3))
    checked = swaps = 0
    for _ in range(6):
        U = {(x, j): axisq(rng.randrange(3), F(rng.randrange(-4,5),5))
             for x in vertices for j in range(3)}
        for _ in range(35):
            x = rng.choice(vertices)
            w = [(a,s) for a in range(3) for s in (-1,1)] * 2
            rng.shuffle(w)
            initial = path(U, x, w)
            factors = E
            for i in range(len(w)):
                for j in range(len(w)-1):
                    if w[j][0] <= w[j+1][0]:
                        continue
                    a,b = w[j:j+2]
                    y = x
                    for axis,sign in w[:j]:
                        y = step(y,axis,sign)
                    prefix = path(U,x,w[:j])
                    q = path(U,y,[a,b,(a[0],-a[1]),(b[0],-b[1])])
                    rooted_face = mul(mul(prefix,q),inv(prefix))
                    old = path(U,x,w)
                    w[j],w[j+1] = b,a
                    new = path(U,x,w)
                    assert old == mul(rooted_face,new)
                    factors = mul(factors,rooted_face)
                    swaps += 1
            assert path(U,x,w) == E
            assert factors == initial
            assert tr_adj(initial)-3 == -tr_square(adj(initial))/2
            checked += 1
    assert checked == 210 and swaps > 0
    return checked,swaps


if __name__ == "__main__":
    checks, swaps = check_swaps()
    print(f"{checks} exact closed words and orthogonal trace squares; {swaps} exact rooted oriented swaps")
