"""Exact small examples for the projected radial matching criterion.

With coefficients 1, t, t^2 and 1/t, finite parts prescribe arbitrary
values on the middle two coefficients. The last coefficient tends to
zero. These examples test both directions including failed comparisons.
"""

from fractions import Fraction as Q
from itertools import product


def require(ok, context):
    if not ok:
        raise ArithmeticError(f"projected reading regression in {context}")


def plus(x, y):
    return tuple(a+b for a, b in zip(x, y, strict=True))


def scale(c, x):
    return tuple(c*a for a in x)


def minus(x, y):
    return plus(x, scale(-1, y))


def dot(x, y):
    return sum((a*b for a, b in zip(x, y, strict=True)), Q())


def apply(m, x):
    return tuple(dot(r, x) for r in m)


def multiply(a, b):
    return tuple(zip(*(apply(a, c) for c in zip(*b, strict=True)), strict=True))


def rank(rows):
    leading = {}
    for v in rows:
        for j in sorted(leading):
            v = minus(v, scale(v[j], leading[j]))
        if any(v):
            j = next(i for i, x in enumerate(v) if x)
            leading[j] = scale(1/v[j], v)
    return len(leading)


def transpose(m):
    return tuple(zip(*m, strict=True))


def matrix(*rows):
    return tuple(tuple(map(Q, r)) for r in rows)


eye = matrix([1, 0, 0], [0, 1, 0], [0, 0, 1])
zero = (Q(),)*3
basis = matrix([1, 2, -3], [0, 1, -2], [0, 0, 1])
inverse = matrix([1, -2, -1], [0, 1, 2], [0, 0, 1])
require(multiply(basis, inverse) == eye, "conjugation")
probes = [zero, plus(eye[0], eye[1]), scale(3, eye[2]), *eye]


def readings(q, lift, block):
    ql = multiply(q, lift)
    rest = tuple(map(minus, eye, ql))
    require(multiply(ql, q) == q and multiply(rest, rest) == rest, "splitting")
    labels = [apply(rest, v) for v in block]
    # A finite subset of the original probes separates all projected modes.
    chosen = []
    for p in probes:
        row = tuple(dot(p, v) for v in labels)
        if rank([*chosen, row]) > len(chosen):
            chosen.append(row)
    require(len(chosen) == rank(labels) <= len(block), "separating tests")
    tested = all(not any(row[:3]) for row in chosen)
    # The full annihilator is spanned by the rows of rest.
    require(rank(rest) + rank(q) == 3 and all(r == zero for r in multiply(rest, q)),
            "annihilator dimension")
    dual = all(dot(row, v) == 0 for row in rest for v in block[:3])
    image = transpose(q)
    exact = True
    for x, y in [(0, 0), (1, 0), (0, 1), (-5, 17)]:
        part = plus(plus(block[0], scale(x, block[1])), scale(y, block[2]))
        member = rank([*image, part]) == rank(image)
        exact &= member
        require(member == (apply(q, apply(lift, part)) == part), "repaired modes")
    require(tested == dual == exact, "test equivalence")
    return exact


def conjugate(a):
    return multiply(multiply(basis, a), inverse)


def main():
    results = [0, 0]
    for i, j, k in product([0, 2], [0, -3], [0, 5]):
        # Includes zero, invertible, square-zero and higher nilpotent charges.
        q = conjugate(matrix([0, i, 0], [0, 0, j], [k, 0, 0]))
        u, v, w = [Q(1, n) if n else Q() for n in (i, j, k)]
        lift = conjugate(matrix([0, 0, w], [u, 0, 0], [0, v, 0]))
        rest = tuple(map(minus, eye, multiply(q, lift)))
        alt = tuple(map(plus, lift, multiply(basis, rest)))
        data = [zero, *eye, *transpose(q)]
        for a, b in product(data, repeat=2):
            # Both old mode blocks contribute and their growing terms may cancel.
            block = [a, b, minus(a, b), plus(eye[1], eye[2])]
            good = readings(q, lift, block)
            require(readings(q, alt, block) == good, "change of splitting")
            results[int(good)] += 1
    require(all(results), "both outcomes covered")
    print(f"PASS {results[1]} accepted and {results[0]} rejected projected radial examples, "
          "each with two splittings")


main()
