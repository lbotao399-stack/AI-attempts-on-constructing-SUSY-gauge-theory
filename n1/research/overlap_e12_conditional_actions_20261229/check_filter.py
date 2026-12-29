"""Exact Wick probes for small Gram matrices, including singular restrictions."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import factorial
from random import Random


def check(ok, label):
    if not ok:
        raise ValueError(label)


def mat(n, m, f):
    return tuple(tuple(f(i, j) for j in range(m)) for i in range(n))


def trans(a):
    return tuple(zip(*a))


def mul(a, b):
    check(len(a[0]) == len(b), "shape")
    return mat(len(a), len(b[0]), lambda i, j: sum(a[i][k]*b[k][j] for k in range(len(b))))


def combine(a, b, u=1, v=1):
    return mat(len(a), len(a[0]), lambda i, j: u*a[i][j]+v*b[i][j])


def gram(x):
    return mul(x, trans(x))


def front(a, m):
    return tuple(row[:m] for row in a[:m])


def make_filter(a, bound, n):
    eye = mat(len(a), len(a), lambda i, j: Q(int(i == j)))
    step = combine(eye, a, 1, -1/bound)
    total = combine(eye, a, 0, 0)
    for _ in range(n):
        total = combine(eye, mul(step, total), 1/bound, 1)
    return total


def determinant(a):
    if not a:
        return 1
    return sum((-1)**i * ai * determinant(tuple(row[:i]+row[i+1:] for row in a[1:]))
               for i, ai in enumerate(a[0]))


def positive(a):
    check(trans(a) == a, "symmetry")
    for mask in product((False, True), repeat=len(a)):
        subset = tuple(i for i, bit in enumerate(mask) if bit)
        check(determinant(tuple(tuple(a[i][j] for j in subset) for i in subset)) >= 0,
              "negative principal minor")


def expectation(a):
    @lru_cache(None)
    def moment(w):
        if not w:
            return Q(1)
        if len(w) % 2:
            return Q(0)
        return sum(a[w[0]][v] * moment(w[1:j]+w[j+1:]) for j, v in enumerate(w) if j)
    return moment


def wick(a):
    # Actual polynomial coefficients. Cancel internal pairs before insertion.
    @lru_cache(None)
    def normal(w):
        if not w:
            return {(): Q(1)}
        p = {(w[0],)+u: b for u, b in normal(w[1:]).items()}
        for j in range(1, len(w)):
            for u, b in normal(w[1:j]+w[j+1:]).items():
                p[u] = p.get(u, 0)-a[w[0]][w[j]]*b
        return {u: b for u, b in p.items() if b}
    return normal


def probe(a, b, c, degree, normal_order=True, order_factor=True):
    order = wick(a)
    power = {(): Q(1)}
    weight = {}
    for r in range(degree//2+1):
        divisor = 2**r * (factorial(r) if order_factor else 1)
        gamma = (c*c-1)**r/divisor
        for word, coeff in power.items():
            for left, value in (order(word) if normal_order else {word: 1}).items():
                weight[left] = weight.get(left, 0)+gamma*coeff*value
        if r < degree//2:
            nxt = {}
            for word, coeff in power.items():
                for i, row in enumerate(b):
                    for j, val in enumerate(row):
                        key = tuple(sorted(word+(i, j)))
                        nxt[key] = nxt.get(key, 0)+coeff*val
            power = nxt
    return {u: v for u, v in weight.items() if v}


def evaluate(moment, weight, word):
    return sum(coef*moment(tuple(sorted(word+w))) for w, coef in weight.items())


def run():
    rng = Random(120229)
    matrices = (
        ((0,), (0,), (0,)),
        ((1,), (1,), (-2,)),
        ((1, 0), (0, 1), (1, 1)),
        ((1, 2), (1, 2), (1, 0)),
        ((1, 0), (2, 0), (0, 1)),
        ((1, 0, 0), (0, 2, 1), (1, 2, -2)),
    ) + tuple(mat(3, 2, lambda i, j: rng.randrange(-2, 3)) for _ in range(6))
    words = [w for k in range(7) for w in combinations_with_replacement(range(3), k)]
    cases = restrictions = singular = identities = external = 0
    for z in matrices:
        g = gram(z)
        moment = expectation(g)
        for m in (1, 2, 3):
            a = front(g, m)
            bound = 1+Q(sum(a[i][i] for i in range(m)))
            k = tuple(row[:m] for row in g)
            for n in (1, 3, 8):
                b = make_filter(a, bound, n)
                delta = mul(mul(k, b), trans(k))
                lost = combine(g, delta, 1, -1)
                positive(delta)
                positive(lost)
                eye = mat(m, m, lambda i, j: int(i == j))
                positive(combine(eye, front(lost, m), bound/(n+1), -1))
                restrictions += 1
                singular += int(determinant(a) == 0)
                for c in (Q(1, 2), Q(2), Q(-3, 2)):
                    changed = combine(g, delta, 1, c*c-1)
                    positive(changed)
                    expected = expectation(changed)
                    p = probe(a, b, c, 6)
                    cases += 1
                    for word in words:
                        check(evaluate(moment, p, word) == expected(word),
                              (z, m, n, c, word, "wrong polynomial change"))
                        identities += 1
                        external += int(any(i >= m for i in word))
    a = ((Q(2),),)
    b = ((Q(1, 2),),)
    c = Q(2)
    moment = expectation(a)
    check(evaluate(moment, probe(a, b, c, 6, normal_order=False), ()) != 1,
          "ordinary powers must fail")
    expected = expectation(((Q(8),),))
    for word in ((0,)*4, (0,)*6):
        check(evaluate(moment, probe(a, b, c, 6, order_factor=False), word) != expected(word),
              "omitted factorial must fail")
    print(f"PASS {restrictions} restrictions ({singular} singular), {cases} probes, "
          f"{identities} polynomial moments ({external} with outside rows), 3 negative controls")


if __name__ == "__main__":
    run()
