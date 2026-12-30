"""Rational matrix and path tests without a singular value algorithm.

Matrices below are tuples of columns. Probabilities and all products
before taking an eighth root are rational.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations
from math import factorial, perm, prod

counts = Counter()


def test(label, ok):
    if not ok:
        raise AssertionError(label)
    counts[label] += 1


def dot(u, v):
    return sum(a*b for a, b in zip(u, v, strict=True))


@cache
def energy(a):
    return sum(dot(v, v) for v in a)


@cache
def remove(a, u):
    s = dot(u, u)
    if s == 0:
        return a
    cols = tuple(tuple(y-x*(dot(c, u)/s) for x, y in zip(u, c, strict=True)) for c in a)
    test("contraction", energy(cols) <= energy(a)-s)
    test("orthogonal", all(dot(c, u) == 0 for c in cols))
    return cols


def det(a):
    n = len(a)
    return sum((-1)**sum(p[i] > p[j] for i in range(n) for j in range(i+1, n)) *
               prod(a[i][p[i]] for i in range(n))
               for p in permutations(range(n)))


@cache
def coefficients(a):
    # Enumerate principal minors. This is independent of the projection
    # algorithm and works on a repeated or a zero singular value.
    n = len(a)
    out = []
    for k in range(n+1):
        total = 0
        for idx in combinations(range(n), k):
            val = det([[dot(a[i], a[j]) for i in idx] for j in idx])
            test("positive minor", val >= 0)
            total += val
        out.append(total)
    test("constant and trace", out[0] == 1 and out[1] == energy(a))
    return tuple(out)


def shifted(a, t):
    return [[int(i == j)+t*dot(x, y) for i, x in enumerate(a)] for j, y in enumerate(a)]


@cache
def one_step(a):
    coef = coefficients(a)
    for k in range(1, len(coef)+1):
        target = k*coef[k] if k < len(coef) else 0
        test("degree recursion", sum(dot(u, u)*coefficients(remove(a, u))[k-1]
                                     for u in a) == target)
    weights = [F(1)] + [dot(u, u) for u in a]
    next_a = [a]+[remove(a, u) for u in a]
    cost = 1+energy(a)
    test("transition", all(w >= 0 for w in weights) and sum(weights) == cost)
    for w, m in zip(weights[1:], next_a[1:], strict=True):
        if w == 0:
            test("zero stay", a == m)
    return tuple(zip(weights, next_a, strict=True))


def update_test(a):
    for t in [F(0), F(1, 5), F(2)]:
        s = shifted(a, t)
        test("minor expansion", det(s) == sum(t**i*y for i, y in enumerate(coefficients(a))))
        for u in a:
            # Form the bordered determinant without any inverse or
            # projection. Its Schur complement is w times the gain.
            b = [dot(u, c) for c in a]
            border = [row+[z] for row, z in zip(s, b, strict=True)]+[[t*z for z in b]+[dot(u, u)]]
            test("weighted determinant", dot(u, u)*det(shifted(remove(a, u), t)) == det(border))


@cache
def outcomes(a, q):
    if not q:
        return {F(1): F(1)}
    cost = 1+energy(a)
    prob = Counter()
    for mass, m in one_step(a):
        for z, p in outcomes(m, q-1).items():
            # Retain zero-probability paths. Their records also bound T.
            prob[cost*z] += mass*p/cost
    test("unit mass", sum(prob.values()) == 1)
    c = coefficients(a)
    t = sum(c[:q+1])
    for z in prob:
        test("path sandwich", t <= z <= cost**q)
    expect = sum(p*z for z, p in prob.items())
    test("factorial mean", t <= expect <= factorial(q)*t)
    test("falling mean", expect == sum(perm(q, k)*v for k, v in enumerate(c)))
    for h in [1, 2, 4, 11, 51, 101]:
        failure = sum(p for z, p in prob.items() if z > t*h**8)
        test("tail", failure*h**8 <= factorial(q))
        if h == 51 and q == 16:
            test("strict median", 2*failure < 1)
    return prob


def matrix(rows):
    return tuple(tuple(F(v) for v in c) for c in zip(*rows, strict=True))


def hadamard(x):
    h = ((1, 1, 1, 1), (1, -1, 1, -1), (1, 1, -1, -1), (1, -1, -1, 1))
    return matrix([[F(sum(x[k]*u[k]*v[k] for k in range(4)), 4) for u in h] for v in h])


if __name__ == "__main__":
    for a in (matrix([[0]]), matrix([[3, 6], [1, 2]]), matrix([[0, 2], [3, 4]]),
              matrix([[1, 2, 3], [4, 5, 6], [1, 0, 1]]),
              matrix([[1, 2, 3], [4, 5, 6], [2, 7, 12]]),
              matrix([[2, 0, 0], [1, 0, -3], [4, 0, 1]]),
              hadamard([1, 1, 1, 1]), hadamard([0, 3, 0, 1]),
              hadamard([8, 8, 2, 1]), hadamard([21, 3, 2, 0])):
        update_test(a)
        outcomes(a, 16 if len(a) <= 2 else 6)
    # Uniform pivot proposals, repeated zero choices and a fixed
    # all-skip path do not give a comparable upper bound.
    a = matrix([[256, 0], [0, 0]])
    t = 1+energy(a)
    p = outcomes(a, 16)
    # The last draw cannot affect its already recorded cost.
    test("bad path occurs", p[t**16] == 1/t**15 and t**16 > 51**8*t)
    test("unweighted failure", F(1, 2)**16*t**16 > factorial(16)*t)
    print("PASS", sum(counts.values()), "exact checks", dict(sorted(counts.items())))
