#!/usr/bin/env python3
"""Finite checks of the tree pivots, antiperiodic product and constants in large-fields.md."""
from fractions import Fraction as Q
from itertools import product
from math import factorial, prod
from random import Random

import sympy as sp


# Binary tetrahedral group. Each entry is twice a quaternion coordinate.
one = (2, 0, 0, 0)
group = list(product((-1, 1), repeat=4))
group.extend(tuple(2*sign*int(i == j) for i in range(4)) for j in range(4) for sign in (-1, 1))


def inverse(q):
    w, x, y, z = q
    return w, -x, -y, -z


def multiply(a, b):
    w, x, y, z = a
    s, t, u, v = b
    q = (w*s-x*t-y*u-z*v, w*t+x*s+y*v-z*u, w*u-x*v+y*s+z*t, w*v+x*u-y*t+z*s)
    assert all(x % 2 == 0 for x in q)
    return tuple(x//2 for x in q)


def ordered(values):
    result = one
    for a in values:
        result = multiply(result, a)
    return result


def step(x, i, d, size):
    return tuple((v+d*int(j == i)) % size for j, v in enumerate(x))


def check_tree(side):
    rng = Random(305+side)
    vertices = list(product(range(side), repeat=4))
    # Form the tree by extending each vertex from its actual predecessor.
    tree = set()
    for x in vertices[1:]:
        i = max(j for j, v in enumerate(x) if v)
        tree.add((step(x, i, -1, side), i))
    assert len(tree) == side**4-1
    links = {e: one if e in tree else rng.choice(group) for e in product(vertices, range(4))}
    loops = {(step(vertices[0], i, -1, side), i) for i in range(4)}
    assert not tree & loops
    known = {e: links[e] for e in (tree | loops)}
    remaining = set(links)-set(known)
    pivots = sorted(remaining, key=lambda e: (e[0][e[1]] == side-1, sum(e[0]), e))
    seen = set()
    for edge in pivots:
        x, i = edge
        j = max(j for j, v in enumerate(x) if v and j != i and (x[i] == side-1 or j > i))
        y = step(x, j, -1, side)
        k, l = sorted([i, j])
        assert (y, k, l) not in seen
        seen.add((y, k, l))
        # Always use the positive orientation stored in wilsonWeight.
        boundary = [((y, k), 1), ((step(y, k, 1, side), l), 1),
                    ((step(y, l, 1, side), k), -1), ((y, l), -1)]
        assert [e for e, _ in boundary if e not in known] == [edge]

        def read(values, path):
            return ordered(values[e] if s == 1 else inverse(values[e]) for e, s in path)

        U = read(links, boundary)
        pos, = [p for p, (e, _) in enumerate(boundary) if e == edge]
        value = ordered([inverse(read(known, boundary[:pos])), U,
                         inverse(read(known, boundary[pos+1:]))])
        known[edge] = value if boundary[pos][1] == 1 else inverse(value)
        assert known[edge] == links[edge]
    assert known == links
    assert len(seen) == 3*side**4-3 == 48*(side//2)**4-3
    print(f"Gauge side {side}: {len(tree)} tree edges, {len(loops)} seam variables, {len(seen)} pivots")


def check_free():
    t = sp.Symbol("t")
    for N in range(1, 13):
        for cut in range(N):
            S = sp.zeros(N)
            for i in range(N):
                S[i, (i+1) % N] = -1 if i == cut else 1
            assert S.charpoly(t).as_expr() == t**N+1
            assert (sp.eye(N)-S).det() == 2
    for q in product(map(Q, [0, "1/10", "1/2", 1, "19/10", 2]), repeat=4):
        b = sum(q)-1
        R2 = b*b + sum(x*(2-x) for x in q)
        assert R2 == 1+2*sum(q[i]*q[j] for i in range(4) for j in range(i))
        assert 1 <= R2 <= 49 and 1+b >= q[0]
    print("78 antiperiodic cuts and 1296 rational values of the four cosine deficits")


def check_interpolation():
    for n in [2, 3, 7, 40, 80]:
        t = [Q(1, 2)+Q(j, 2*(n-1)) for j in range(n)]
        L = [prod(-u/(v-u) for u in t if u != v) for v in t]
        power = [Q(1) for _ in t]
        for k in range(n):
            assert sum(x*y for x, y in zip(power, L)) == int(k == 0)
            power = [x*y for x, y in zip(power, t)]
        assert sum(map(abs, L)) <= Q((4*(n-1))**(n-1), factorial(n-1)) < 2**(4*n)
    assert Q(8, 1023) < Q(1, 120) and (14+Q(1, 120))/120 < Q(1, 8)
    assert Q(63, 64)+Q(1, 512) == Q(505, 512)
    assert 24*8**3*8 < 2**17
    assert 28**3 < 2**15 and 3**40 > 2**(24+16)
    for N in [1, 2, 3, 4, 5, 27, 81]:
        V = N**4
        assert 176*V+17*(48*V+1)+2*6*(2*N)**4 == 1184*V+17
        assert 1184*V+17+48*V-3 == 1232*V+14
        assert 3*(48*V-3)-3*(48*V+1) == -12
    print("Lagrange moments through degree 79, remainder, density and volume exponents")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    assert len(set(group)) == 24 and all(multiply(a, b) in group for a, b in product(group, repeat=2))
    assert any(multiply(a, b) != multiply(b, a) for a, b in product(group, repeat=2))
    for side in [2, 4, 6, 8, 10]:
        check_tree(side)
    check_free()
    check_interpolation()
