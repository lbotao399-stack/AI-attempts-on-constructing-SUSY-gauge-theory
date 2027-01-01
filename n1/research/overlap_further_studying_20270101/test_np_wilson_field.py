"""Exact matrix and degree tests for wilson-field.md."""
from fractions import Fraction as Q
from itertools import product as tuples
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from axial_inversion import add, eye, matrix, product, solve, zero


def scale(q, a):
    return [[q*x for x in r] for r in a]


def transport(n):
    # Both directions depend on order. Leakage comes from the complement.
    u = [matrix([[5+j, 1], [(-1)**j, 4+2*j]]) for j in range(n)]
    leak = [matrix([[1, 2+j], [-j, 1]]) for j in range(n)]
    rem = [matrix([[Q(1, 2), Q(j, 17)], [Q(1, 11), Q(1, 8)]]) for j in range(n)]
    r = [None]*n + [eye(2)]
    p = [None]*n + [matrix([[3, -1], [0, 5]])]
    total = eye(2)
    for i in reversed(range(n)):
        total = product(u[i], total)
        r[i] = product(rem[i], r[i+1])
        p[i] = add(product(u[i], p[i+1]), product(leak[i], r[i+1]))
    if n >= 2:
        assert product(u[0], u[1]) != product(u[1], u[0])
    b = [zero(2, 2)]
    for i in range(n):
        b.append(solve(u[i], add(b[i], product(leak[i], r[i+1]), -1)))
    lift = solve(total, p[0])
    for i in reversed(range(n+1)):
        assert add(p[i], lift, -1) == b[i]
        if i:
            lift = product(u[i-1], lift)


def probes():
    for j, diag in tuples(range(1, 21), [0, 1, -1]):
        response = matrix([[diag, 2*j+1], [3*j, diag]])
        l = matrix([[1+Q(1, j+3)], [Q(1, j+7)]])
        b = add(scale(Q(7, 3), l), matrix([[-Q(1, j**3)], [Q(1, j**4)]]))
        errors = matrix([[Q(-1, 3**j)], [Q(4, 5**j)]])
        read_l = add(product(response, l), errors)
        read_b = add(product(response, b), scale(2, errors))
        lhs = solve(response, add(read_b, scale(Q(7, 3), read_l), -1))
        rhs = add(add(b, scale(Q(7, 3), l), -1), solve(response, scale(-Q(1, 3), errors)))
        assert lhs == rhs


def gains():
    for alpha in (Q(1, 30), Q(4, 5), Q(999, 1000)):
        eps = (1-alpha)/4
        assert -1+eps+alpha < 0 and -eps-alpha < 0
        for d in range(-12, 61):
            w = Q(d, 2)
            first = Q(7, 2) if d % 2 else 3
            assert 4-max(first, w+1)+w-4+eps+alpha < 0
            if d % 2 == 0:
                assert w+eps+alpha-max(0, w+1) < 0
    for weights in tuples([3, Q(7, 2), 4, Q(9, 2), 9], repeat=4):
        w = 4+sum(x-4 for x in weights)
        for k in range(1, 4):
            assert w-4 == sum(weights[:k])-4*k+sum(weights[k:])-4*(4-k)


if __name__ == "__main__":
    for n in range(1, 30):
        transport(n)
    probes()
    gains()
    print("29 ordered lifts, 60 probe systems, scalar and inverse exponents passed")
