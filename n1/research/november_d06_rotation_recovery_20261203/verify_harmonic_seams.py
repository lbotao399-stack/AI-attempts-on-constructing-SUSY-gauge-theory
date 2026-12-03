"""Exact finite checks of the polynomial and marked parity-trace identities."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod


ZERO = (0,) * 4
AXES = tuple(range(4))


def basis(i):
    return tuple(int(k == i) for k in AXES)


def add(*polys):
    result = defaultdict(int)
    for poly in polys:
        for powers, coefficient in poly.items():
            result[powers] += coefficient
    return {powers: value for powers, value in result.items() if value}


def scale(poly, factor):
    return {powers: value * factor for powers, value in poly.items() if value * factor}


def mul(first, second):
    return add(*({tuple(i + j for i, j in zip(k, l)): v * w}
                 for k, v in first.items() for l, w in second.items()))


def laplacian(poly):
    terms = []
    for powers, value in poly.items():
        for i, power in enumerate(powers):
            if power >= 2:
                shifted = list(powers)
                shifted[i] -= 2
                terms.append({tuple(shifted): power * (power - 1) * value})
    return add(*terms)


def evaluate(poly, x):
    return sum(v * prod(t**i for i, t in zip(k, x)) for k, v in poly.items())


def group():
    for perm in permutations(AXES):
        orientation = (-1)**sum(perm[j] > perm[i] for i in AXES for j in range(i))
        for signs in product((-1, 1), repeat=4):
            if prod(signs) == orientation:
                yield perm, signs


GROUP = tuple(group())


def average(poly):
    terms = []
    for perm, signs in GROUP:
        for powers, v in poly.items():
            new = [0] * 4
            for i in AXES:
                new[perm[i]] = powers[i]
            terms.append({tuple(new): v * prod(s**k for s, k in zip(signs, powers))})
    return scale(add(*terms), Q(1, len(GROUP)))


def harmonics():
    assert len(GROUP) == 192
    radius2 = add(*({tuple(2 * k for k in basis(i)): 1} for i in AXES))
    radius4 = mul(radius2, radius2)
    t4 = add(*({tuple(4 * k for k in basis(i)): 1} for i in AXES),
             scale(radius4, Q(-1, 2)))
    assert laplacian(t4) == {}
    counts = {2: 0, 4: 0}
    for powers in product(range(5), repeat=4):
        degree = sum(powers)
        if degree not in counts:
            continue
        counts[degree] += 1
        raw = {powers: 1}
        trace = laplacian(raw)
        if degree == 2:
            harmonic = add(raw, scale(mul(radius2, trace), Q(-1, 8)))
            assert laplacian(harmonic) == {}
            assert average(harmonic) == {}
        else:
            harmonic = add(raw, scale(mul(radius2, trace), Q(-1, 16)),
                           scale(mul(radius4, laplacian(trace)), Q(1, 384)))
            assert laplacian(harmonic) == {}
            coefficient = sum(evaluate(harmonic, basis(i)) for i in AXES) / Q(2)
            assert average(harmonic) == scale(t4, coefficient)
    assert counts == {2: 10, 4: 35}

    def turn(x):
        u, v, w, z = x
        return (Q(3*u + 4*v, 5), Q(3*v - 4*u, 5), w, z)

    coefficient = sum(evaluate(t4, turn(basis(i))) for i in AXES) / Q(2)
    assert coefficient == Q(337, 625)
    print("192 proper signed permutations; 10 quadratic and 35 quartic generators; "
          "rotated quartic coefficient 337/625")


def matmul(left, right):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*right)] for row in left]


def diagonal(values):
    return [[v if i == j else 0 for j in AXES] for i, v in enumerate(values)]


def trace_checks():
    # The first two basis states are even, the last two odd. Every marked
    # operator below is a signed permutation or diagonal contraction.
    marks = [
        diagonal((1, 1, 1, 1)), diagonal((1, -1, 1, -1)),
        [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]],
        [[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, -1]],
    ]
    weights = (3, 2, 2, 1)
    def transfer_power(n):
        return diagonal(tuple(x**n for x in weights))
    checks = 0
    for n in range(2, 9):
        za = sum(x**n for x in weights)
        zo = sum(x**n for x in weights[2:])
        p = Q(zo, za)
        for left, right in product(marks, repeat=2):
            for gap in range(1, n):
                marked = matmul(matmul(left, transfer_power(gap)),
                                matmul(right, transfer_power(n-gap)))
                even = marked[0][0] + marked[1][1]
                odd = marked[2][2] + marked[3][3]
                wa = Q(even + odd, za)
                wp = Q(even - odd, za - 2*zo)
                assert abs(odd) <= zo
                assert abs(wa) <= 1
                assert wp - wa == 2*(p*wa - Q(odd, za))/(1-2*p)
                assert abs(wp-wa) <= 4*p/(1-2*p)
                checks += 1
    # A same-site two-mode hole mark H=diag(1,2). On the doubly
    # occupied sector det(I+sH)=(1+s)(1+2s), its true second
    # derivative is 4, while squaring its first derivative gives 9.
    true_contact = 2*1*2
    first_squared = (1+2)**2
    assert 0 < true_contact < first_squared
    print(f"{checks} even normalized seam comparisons; same-site exterior contact 4 versus 9")


if __name__ == "__main__":
    harmonics()
    trace_checks()
