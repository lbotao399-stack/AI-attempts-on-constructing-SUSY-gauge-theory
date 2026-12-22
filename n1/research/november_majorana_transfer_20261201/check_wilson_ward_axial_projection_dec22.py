"""Check Ward (1) to (4) by top degree without a fieldwise inverse.

OpenAI Codex GPT-6 /root under Li Botao. Two sites with a genuine
chiral involution and real spin charge. These finite algebra fixtures
test the Ward calculation, not a physical spectrum or a limiting law.
"""

from collections import defaultdict
from itertools import combinations, product
from random import Random

import numpy as np

checks = 0
rng = Random(2212202604)
size = 8
pairs = list(combinations(range(size), 2))


def check(ok):
    global checks
    if not np.all(ok):
        raise AssertionError(checks)
    checks += 1


def sign(a, b):
    parity = 0
    while a:
        bit = a & -a
        parity += (b & (bit - 1)).bit_count()
        a ^= bit
    return (-1) ** parity


def wedge(p, q):
    out = defaultdict(int)
    for a, x in p.items():
        for b, y in q.items():
            if not (a & b):
                out[a | b] += sign(a, b) * x * y
    return {k: v for k, v in out.items() if v}


def quad(a):
    return {(1 << i) | (1 << j): int(a[i, j] - a[j, i]) for i, j in pairs}


def exponential(a):
    check(a.T == -a)
    p = {0: 1}
    for i, j in pairs:
        if a[i, j]:
            p = wedge(p, {0: 1, (1 << i) | (1 << j): -int(a[i, j])})
    return p


def top(p):
    return p.get((1 << size) - 1, 0)


def square(n):
    return np.eye(n, dtype=object)


def matrix(n):
    return np.array(
        [[rng.randint(-3, 3) for _ in range(n)] for _ in range(n)], dtype=object
    )


eps = np.array([[0, 1], [-1, 0]], dtype=object)
z = np.diag([1, -1]).astype(object)
flip = np.array([[0, 1], [1, 0]], dtype=object)
gamma0 = np.kron(flip, z)
gamma5 = np.kron(z, square(2))
charge = np.kron(square(2), eps)
j_spin = charge @ gamma5
j = np.kron(square(2), j_spin)
g = np.kron(square(2), gamma5)
one = square(size)


def row(site):
    p = np.zeros((4, size), dtype=object)
    for i in (0, 2):
        s = slice(4 * site + i, 4 * site + i + 2)
        p[i : i + 2, s] = matrix(2)
    check(p @ g == gamma5 @ p)
    return p


def fixture(m, singular):
    # Opposite chiralities are coupled by a real skew kinetic term.
    # Rotating both sites gives a two-dimensional kernel with supports
    # meeting both sites in the singular examples.
    if singular:
        p = np.array([[3, -4], [4, 3]], dtype=object)
        r = p @ z @ p.T - m * square(2)
        b = p @ np.diag([1, 0]) @ flip @ p.T
    else:
        r = matrix(2)
        r = r + r.T
        b = matrix(2)
    r = np.kron(r, square(4))
    k = np.kron(b, np.kron(np.array([[0, 1], [0, 0]], dtype=object), z))
    k = k - k.T
    h0 = g @ (r + k)
    h = h0 + m * g
    check(h.T == h)
    check(h.T @ j == j @ h)
    check(np.trace(h) == 0)
    check(h @ g + g @ h == 2 * (m * one + r))
    check(h @ h == h0 @ h0 + 2 * m * r + m * m * one)
    w = exponential(j @ h)
    if singular:
        check(top(w) == 0)
    return r, h0, h, w


def read(f, p, data, m):
    r, h0, h, w = data

    def source(c):
        # tr(c (f lambda) (p lambda)^T) keeps the first field first.
        return quad(f.T @ c.T @ p)

    a = wedge(source(j_spin), w)

    def response(y):
        return top(wedge(a, quad(j @ y)))  # twice A

    c1 = top(wedge(source(charge), w))
    c2 = top(wedge(source(charge @ gamma0), w))
    check(response(m * one + r) == 2 * c1)
    check(response(h @ h) == 0)
    b = response(one)
    kinetic = response(2 * r - h0 @ h0)
    check(4 * (1 + m) * c1 == (2 * m + m * m) * b + kinetic)
    return c1, c2, b, kinetic


singular_rows = 0
nonzero = 0
for m, example in product((-3, -2, 0, 1, 2), range(12)):
    # Three full histories, the third with zero fieldwise Pfaffian.
    histories = [fixture(m, s) for s in (False, False, True)]
    weights = (2, 3, 5)
    probe = row(0)

    def integrated(f):
        global singular_rows
        a = [read(f, probe, data, m) for data in histories]
        singular_rows += int(a[-1][0] != 0)
        return tuple(sum(x * y for x, y in zip(col, weights)) for col in zip(*a))

    def clocks():
        e = row(1)
        return integrated(e + row(1)), integrated(e)

    (cm, em), (ct, et), (cp, ep) = clocks(), clocks(), clocks()
    dc = tuple(x - y for x, y in zip(cp, cm))
    de = tuple(x - y for x, y in zip(ep, em))
    # Both differences are unhalved here. Eliminate S and T in the
    # first computation only after forming the original products.
    s1, s2 = dc[1] - 2 * de[1], dc[0] - 2 * de[0]
    numerator = s2 * de[1] - s1 * de[0]
    delta = ct[0] * de[0] - ct[1] * de[1]
    check(numerator == dc[0] * de[1] - dc[1] * de[0])
    responses = [dc[i] * de[1] - dc[1] * de[i] for i in (2, 3)]
    check(4 * (1 + m) * numerator == (2 * m + m * m) * responses[0] + responses[1])
    nonzero += int(bool(numerator * delta * responses[0] * responses[1]))

check(singular_rows > 0)
check(nonzero > 0)
print(
    f"PASS {checks} exact assertions, {singular_rows} nonzero singular rows, "
    f"{nonzero} nondegenerate products"
)
