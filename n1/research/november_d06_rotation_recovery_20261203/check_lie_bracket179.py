#!/usr/bin/env python3
"""Exact R179 SU(2) transported cube and adjoint-hop refinements."""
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


from itertools import combinations


def add(a, b):
    return tuple(a_i+b_i for a_i, b_i in zip(a, b))


def scale(r, a):
    return tuple(r*a_i for a_i in a)


def sub(a, b):
    return add(a, scale(-1, b))


def skew(a):
    return scale(F(1, 2), sub(a, inv(a)))


def lie(a, b):
    return sub(mul(a, b), mul(b, a))


def bracket_cube(qs):
    bs = [scale(F(1, 4), skew(q)) for q in qs]
    ks = [sub(q, E) for q in qs]
    lead, cubic = scale(0, E), scale(F(1, 4), skew(mul(mul(ks[0], ks[1]), ks[2])))
    for r, s in combinations(range(3), 2):
        lead = add(lead, scale(2, lie(bs[r], bs[s])))
        cubic = add(cubic, add(scale(ks[r][0], bs[s]), scale(ks[s][0], bs[r])))
    return bs, lead, cubic


def check():
    rng = Random(179)
    vertices = list(product(range(N), repeat=3))
    cubes = hops = nonzero_cube = nonzero_hop = 0
    for _ in range(5):
        U = {(x, j): axisq(rng.randrange(3), F(rng.randrange(-4, 5), 5))
             for x in vertices for j in range(3)}
        X = {x: skew(axisq(rng.randrange(3), F(rng.randrange(1, 5), 5))) for x in vertices}

        def ts(x, j, sg, f):
            v = step(x, j, sg)
            q = U[x, j] if sg == 1 else inv(U[v, j])
            return mul(mul(q, f(v)), inv(q))

        for x in vertices:
            for i, j, k in permutations(range(3)):
                L = [P(U, x, i, j), shift(U, x, j, lambda y: P(U, y, i, k)), P(U, x, j, k)]
                R = [shift(U, x, i, lambda y: P(U, y, j, k)), P(U, x, i, k),
                     shift(U, x, k, lambda y: P(U, y, i, j))]
                lb, ll, lc = bracket_cube(L)
                rb, rl, rc = bracket_cube(R)
                assert sub(sumq(rb), sumq(lb)) == add(sub(ll, rl), sub(lc, rc))
                nonzero_cube += sub(ll, rl) != scale(0, E)
                cubes += 1
            for i, j in permutations(range(3), 2):
                lhs_forward = ts(x, j, 1, lambda y: ts(y, i, -1, X.__getitem__))
                Y = ts(x, i, -1, lambda y: ts(y, j, 1, X.__getitem__))
                H = ts(x, i, -1, lambda y: P(U, y, i, j))
                assert lhs_forward == mul(mul(H, Y), inv(H))
                K = sub(H, E)
                lead = lie(skew(H), Y)
                cubic = add(scale(2*K[0], Y), mul(mul(K, Y), inv(K)))
                assert sub(lhs_forward, Y) == add(lead, cubic)
                nonzero_hop += lead != scale(0, E)
                hops += 1
    assert cubes == hops == 1920 and nonzero_cube and nonzero_hop
    return cubes, nonzero_cube, hops, nonzero_hop


def sumq(qs):
    return add(add(qs[0], qs[1]), qs[2])


def nonzero_residual_taylor():
    # Actual q_c(t) links have linear coefficient 2c, hence the linear B
    # coefficient is the ordinary oriented curl of c/2. The exact splits
    # above show that only two such coefficients enter the t^2 term.
    o = (0, 0, 0)
    z = scale(0, E)
    a, b = (0, 1, 0, 0), (0, 0, 1, 0)
    potential = {(o, 0): scale(F(1, 2), a), (o, 1): scale(F(1, 2), b)}

    def u(x, i):
        return potential.get((x, i), z)

    def B(x, i, j):
        return sub(add(u(x, i), u(step(x, i), j)), add(u(x, j), u(step(x, j), i)))

    def e_br(x, i, j, k):
        L = [B(x, i, j), B(step(x, j), i, k), B(x, j, k)]
        R = [B(step(x, i), j, k), B(x, i, k), B(step(x, k), i, j)]
        return scale(2, sumq([sub(lie(L[r], L[s]), lie(R[r], R[s]))
                               for r, s in combinations(range(3), 2)]))

    E_back = e_br(step(o, 2, -1), 2, 0, 1)
    E_front = e_br(o, 2, 0, 1)
    C = z
    for j, other, sign in [(0, 1, 1), (1, 0, -1)]:
        for i in range(3):
            if i != j:
                x = step(o, i, -1)
                C = add(C, scale(4*sign, lie(B(x, i, j), B(step(x, j), i, other))))
    assert C == z
    assert sub(sub(E_back, E_front), C) == scale(-1, lie(a, b))
    assert lie(a, b) != z


if __name__ == "__main__":
    nc, lc, nh, lh = check()
    print(f"{nc} exact transported cube splits ({lc} nonzero leading terms)")
    print(f"{nh} exact mixed-hop splits ({lh} nonzero leading terms)")
    nonzero_residual_taylor()
    print("actual two-link W_2 Taylor coefficient: -[a,b], nonzero")
