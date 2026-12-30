#!/usr/bin/env python3
"""Independent exact examples for regulator.md, november.md, index-four.md and sources.md.

Run python3 -I -B paper/check_finite.py.  These tests check signs, factors and
constants.  They do not check an estimate uniformly in the lattice size.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial, prod

import sympy as sp


def check_constants():
    assert 1 - 30 * Q(8, 1000) == Q(19, 25)
    assert 1 - 30 * Q(1, 60) == Q(1, 2)
    assert Q(13, 32) / (1 - Q(511, 512)) == 208
    k = 2**18
    # Bernoulli gives (512/511)^512 > 2. Use exp(1) < 3.
    assert 1 + Q(512, 511) > 2 and k == 512 * 512
    assert 3 * (2 * (8*k+1)**4 + (8*k+1)**8) < 2**(512-332)
    B = 2**20
    assert 2**4 * factorial(4) * Q(3, 8**4) < 1
    assert Q(16, 25 * 8**4)**2 > 5 * Q(64, B)**2
    assert 32 * B**2 * 4 * Q(1, 2**67) == Q(1, B)
    assert 8 * Q(3, 63) == Q(8, 21) and Q(8, 21)**2 < Q(1, 2)
    assert sp.Matrix([[1, 2], [2, 1]]).det() == -3


def check_color_and_plaquette():
    colors = list(sp.symbols("x:4"))
    colors.append(-sum(colors))
    pair = [x+y for x, y in combinations(colors, 2)]
    for degree, factor in [(2, 3), (3, 1)]:
        assert sp.expand(sum(x**degree for x in pair) - factor*sum(x**degree for x in colors)) == 0
    assert sp.expand(sum((x-y)**2 for x, y in product(colors, repeat=2))
                     - 10*sum(x**2 for x in colors)) == 0

    # Traceless projection, keeping the trace moments algebraically independent.
    t, x = sp.symbols("t x")
    moments = [sp.Integer(5), sp.Integer(0), *sp.symbols("p2:7")]

    def trace(poly):
        return sum(c*t**j*moments[i] for (j, i), c in sp.Poly(poly, t, x).terms() if j <= 6)

    odd = t*x + (t*x)**3/6 + (t*x)**5/120
    curvature = odd - trace(odd)/5
    w = 1 - trace(sum((t*x)**j/factorial(j) for j in range(0, 7, 2)))/5
    diff = w + trace(curvature**2)/10 - trace(curvature**4)/40
    assert sp.expand(diff - t**6 * (-moments[6]/80 + moments[3]**2/360)) == 0


def check_pairing():
    # An exact complex change of basis. Omitting the overline in (116.9) must fail.
    eye = sp.eye(5)
    pairs = list(combinations(range(5), 2))

    def pairing(u, conjugate):
        w = sp.Matrix([[u[i]*eye[j, k] - u[j]*eye[i, k] for k in range(5)] for i, j in pairs])
        b = sp.zeros(10)
        for i, p in enumerate(pairs):
            for j, q in enumerate(pairs):
                if len(set(p+q)) == 4:
                    m, = set(range(5)).difference(p+q)
                    b[i, j] = parity(p+q+(m,))*u[m]
        if conjugate:
            b = b.conjugate()
        return b.row_join(w).col_join(w.T.row_join(-u.conjugate()*u.conjugate().T))

    g = sp.diag(sp.I, -sp.I, 1, 1, 1)
    g[:2, :2] = g[:2, :2] * sp.Matrix([[3, -4], [4, 3]]) / 5
    assert g.det() == 1 and g.H*g == eye
    wedge = sp.Matrix([[g.extract(p, q).det() for q in pairs] for p in pairs])
    rho = sp.diag(wedge, g.conjugate())
    for conjugate in (False, True):
        base = pairing(eye[:, 0], conjugate)
        moved = pairing(g[:, 0], conjugate)
        assert (moved == rho*base*rho.T) == conjugate
    assert moved.T == moved and moved.H*moved == sp.eye(15) and moved.det() == 1


def check_spin_and_index():
    spin = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    spin = [-sp.I*s for s in spin] + [sp.eye(2)]
    gamma = [sp.zeros(2).row_join(s).col_join(s.H.row_join(sp.zeros(2))) for s in spin]
    five = prod(gamma, start=sp.eye(4))
    j = sp.Matrix([[0, 1], [-1, 0]])
    C = sp.diag(j, -j)
    real = sp.diag(j, j)
    assert five == sp.diag(1, 1, -1, -1) and C.T == -C and C*C == -sp.eye(4)
    for i, a in enumerate(gamma):
        assert a == a.H and a.T*C == -C*a and a*real == real*a.conjugate()
        for k, b in enumerate(gamma):
            assert a*b + b*a == int(i == k)*2*sp.eye(4)
    assert sum(2*sum(corner)-1 < 0 for corner in product((0, 1), repeat=4)) == 1

    def quaternion(z, w):
        return sp.Matrix([[z, -sp.conjugate(w)], [w, sp.conjugate(z)]])

    def clutch(u, v):
        return (sp.kronecker_product(v.T, sp.eye(2)).row_join(sp.kronecker_product(sp.eye(2), u))
                .col_join((-sp.kronecker_product(sp.eye(2), u.H))
                          .row_join(sp.kronecker_product(v.conjugate(), sp.eye(2)))))

    g = quaternion(3*sp.I, 4)/5
    p, q = quaternion(1, sp.I)/2, quaternion(sp.I, -1)/2
    left = sp.diag(sp.kronecker_product(g.conjugate(), g), sp.eye(4))
    right = sp.diag(sp.kronecker_product(sp.eye(2), g), sp.kronecker_product(g.conjugate(), sp.eye(2)))
    assert clutch(p, q).H * clutch(p, q) == sp.eye(8)
    assert clutch(g*p, g*q) * left == right * clutch(p, q)


def parity(order):
    return (-1)**sum(x > y for x, y in combinations(order, 2))


# A bit mask records an increasing word. Multiplication counts the transpositions
# needed to restore order. The scalar and zero polynomial use masks 0 and {}.
def multiply(a, b):
    out = {}
    for u, x in a.items():
        for v, y in b.items():
            if not u & v:
                swaps = sum((u >> (j+1)).bit_count() for j in range(v.bit_length()) if v >> j & 1)
                out[u | v] = out.get(u | v, 0) + (-1)**swaps*x*y
    return {k: sp.expand(c) for k, c in out.items() if sp.expand(c) != 0}


def exponential(matrix):
    # Multiply elementary factors instead of taking a power or calling a Pfaffian library.
    result = {0: 1}
    for i, j in combinations(range(matrix.rows), 2):
        coeff = (matrix[i, j] - matrix[j, i])/2
        if coeff:
            result = multiply(result, {0: 1, (1 << i) | (1 << j): coeff})
    return result


def raw(matrix, order):
    return sum(parity(p) * prod(matrix[order[p[i]], order[p[i+1]]] for i in range(0, len(p), 2))
               for p in permutations(range(len(order))))


def with_sources(matrix, n):
    # Physical slots first, external slots last. The exponent is eta^T lambda.
    physical = matrix.rows
    full = sp.diag(matrix, sp.zeros(n))
    full[:n, physical:] = -sp.eye(n)
    full[physical:, :n] = sp.eye(n)
    mask = (1 << physical)-1
    return {k >> physical: c for k, c in exponential(full).items() if k & mask == mask}


def check_sources():
    j = sp.Matrix([[0, 1], [-1, 0]])
    C = sp.diag(j, -j)
    assert exponential(C)[15] == -1
    assert raw(C, [0, 1, 3, 2]) == 8
    m = sp.zeros(4)
    for (i, k), value in zip(combinations(range(4), 2), sp.symbols("m:6")):
        m[i, k], m[k, i] = value, -value
    for matrix in [sp.zeros(4), sp.diag(j, sp.zeros(2)), C, m, m+sp.ones(4)]:
        gaussian = exponential(matrix)
        for order in permutations(range(4)):
            assert sp.expand(raw(matrix, order) - parity(order)*8*gaussian.get(15, 0)) == 0
        for length in range(5):
            for inserted in permutations(range(4), length):
                word = {0: 1}
                for i in inserted:
                    word = multiply(word, {1 << i: 1})
                keep = [i for i in range(4) if i not in inserted]
                minor = raw(matrix, keep) if len(keep) % 2 == 0 else sp.Integer(0)
                k = len(keep)//2
                expected = parity(tuple(keep)+inserted)*sp.sympify(minor)/(2**k*factorial(k))
                assert sp.expand(multiply(gaussian, word).get(15, 0) - expected) == 0
        repeated = multiply({1: 1}, {1: 1})
        assert multiply(gaussian, repeated) == {}
        doubled = (-C).row_join(C).col_join(C.row_join(matrix-C))
        original = with_sources(matrix, 4)
        contact = multiply(exponential(C), original)
        assert with_sources(doubled, 4) == multiply({0: exponential(-C)[15]}, contact)
        assert multiply(exponential(-C), contact) == original
    # An index-two example checks the sign of the selection rule away from the index-four domain.
    for upper, lower in product((0, 1), repeat=2):
        D = sp.diag(upper, upper, lower, lower)
        index = 2*(lower-upper)
        corrected = multiply(exponential(C), with_sources(C*D, 4))
        assert corrected
        for mask in corrected:
            assert (mask & 3).bit_count() - (mask >> 2).bit_count() == index


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all assertions are checked.")
    for check in [check_constants, check_color_and_plaquette, check_pairing, check_spin_and_index, check_sources]:
        check()
        print(f"PASS {check.__name__}")
