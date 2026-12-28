"""Finite checks for overlap_current_measurements_dec27.md and its linear input.

Issue 305, overlap-adjoint-20261205. Li Botao, operator.
OpenAI Codex GPT-6 /root, 27 December 2026 UTC. Run with python3 -I -B.
Nothing here estimates the actual gauge integral or proves a limiting assertion.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import product


def term(word, factor=1):
    """Exterior monomial in canonical order, including repeated-slot zeros."""
    if len(set(word)) != len(word) or factor == 0:
        return {}
    inversions = sum(x > y for i, x in enumerate(word) for y in word[i+1:])
    return {tuple(sorted(word)): factor * (-1)**inversions}


def add(*parts):
    sums = Counter()
    for part in parts:
        sums.update(part)
    return {word: value for word, value in sums.items() if value}


def scale(c, a):
    return {word: c*v for word, v in a.items() if c*v}


def wedge(a, b):
    return add(*(term(u+v, x*y) for u, x in a.items() for v, y in b.items()))


def derivative(index, a):
    return add(*(term(w[:k]+w[k+1:], (-1)**k * v)
                 for w, v in a.items() for k, j in enumerate(w) if j == index))


def check_deletions():
    slots = range(4)
    # The fifth symbol is an independent odd source for an odd physical word.
    # It participates in signs and is never differentiated.
    b = [[(i-j)*(3+i+j) for j in slots] for i in slots]
    ci = [[(i//2 == j//2)*(j-i) for j in slots] for i in slots]
    # B = dotD C^{-1}, C = -C^{-1}.
    dot = [[-sum(b[i][k]*ci[k][j] for k in slots) for j in slots] for i in slots]
    dx = [add(*(term((j,), row[j]) for j in slots)) for row in dot]
    d = derivative

    def operation(i, word):
        # Apply the unsplit gauge-row deletion operator to an arbitrary word.
        x = term((i,))
        return add(
            *(scale(-1, wedge(wedge(x, dx[l]), d(l, word))) for l in slots),
            *(scale(-b[i][l], d(l, word)) for l in slots),
            *(scale(Q(b[l][m], 2), wedge(x, d(l, d(m, word))))
              for l, m in product(slots, repeat=2)),
        )

    counts = Counter()
    words = [tuple(i for i in slots if mask & (1 << i)) for mask in range(16)]
    for i, p, y in product(slots, words, words):
        # This is the coefficient linear in one even source-decorated insertion.
        t = term(((4,) if len(p) % 2 else ()) + p)
        u, x = term(y), term((i,))
        full = add(operation(i, wedge(t, u)), scale(-1, wedge(operation(i, t), u)))
        direct = add(*(scale(-1, wedge(wedge(x, dx[l]), wedge(t, d(l, u))))
                       for l in slots),
                     *(scale(-b[i][l], wedge(t, d(l, u))) for l in slots))
        both = add(*(scale(b[l][m], wedge(x, wedge(d(l, t), d(m, u))))
                     for l, m in product(slots, repeat=2)))
        pair = add(*(scale(Q(b[l][m], 2), wedge(x, wedge(t, d(l, d(m, u)))))
                     for l, m in product(slots, repeat=2)))
        assert full == add(direct, both, pair)
        counts["all"] += 1
        counts["mixed one"] += bool(both) and len(y) == 1
        counts["odd physical"] += bool(both) and len(p) % 2 == 1
        counts["repeated"] += bool(full) and not wedge(t, u)
        counts["pair"] += bool(pair)
        # Independent ordered-pair evaluation, indexed by deleted positions.
        unordered = add(*(scale((-1)**(r+s)*b[y[r]][y[s]],
                                wedge(wedge(x, t), term(y[:r]+y[r+1:s]+y[s+1:])))
                          for s in range(len(y)) for r in range(s)))
        assert pair == unordered
    assert counts["all"] == 1024 and min(counts.values()) > 0
    print("gauge contacts", dict(counts))


def matrix(rows):
    return tuple(tuple(map(Q, row)) for row in rows)


def matmul(a, b):
    return matrix([[sum(x*y for x, y in zip(row, col, strict=True))
                    for col in zip(*b, strict=True)] for row in a])


def combine(a, b, sign=1):
    return matrix([[x + sign*y for x, y in zip(row, col, strict=True)]
                   for row, col in zip(a, b, strict=True)])


def inv2(a):
    (b, c), (d, e) = a
    det = b*e - c*d
    return matrix([[e/det, -c/det], [-d/det, b/det]])


def check_transport():
    # Test (3), (6), (7) with two noncommuting low components, two high
    # components and independent births at all levels. No floating point.
    ident = matrix([[1, 0], [0, 1]])
    compact = matrix([[1, 0], [0, 1], [1, 2], [-1, 1]])
    read = lambda a: a[:2]
    depth = 5
    levels = range(depth+1)
    linear = [matrix([[9+i, 1, 2, -1], [2, 10+i, 1, i], [1, -1, 4, 2],
                      [0, 1, i, 3]]) for i in range(depth)]
    joins = [matrix([[2, 0, 1, i], [0, i, 0, 1], [-1, 2, 1, 0], [0, 0, 2, 0]])
             for i in range(depth)]
    columns = {depth: compact}
    transport = {}
    for i in reversed(range(depth)):
        carried = matmul(linear[i], columns[i+1])
        transport[i] = read(carried)
        columns[i] = matmul(carried, inv2(transport[i]))
        assert read(columns[i]) == ident
    assert matmul(transport[0], transport[1]) != matmul(transport[1], transport[0])

    def back(i, j, v):
        for k in range(i, j):
            v = matmul(inv2(transport[k]), v)
        return v

    def solve(birth):
        lows, removed, actual = {}, {}, {}
        for i in reversed(levels):
            u = birth[i] if i == depth else combine(birth[i], matmul(linear[i], removed[i+1]))
            lows[i] = read(u)
            removed[i] = combine(u, matmul(columns[i], lows[i]), -1)
        for i in levels:
            v = matrix([[0], [0]])
            for k in range(i):
                v = combine(v, back(k, i, lows[k]))
            actual[i] = combine(removed[i], matmul(columns[i], v), -1)
        coefficient = combine(v, lows[depth])
        assert actual[depth] == combine(birth[depth], matmul(compact, coefficient), -1)
        assert read(actual[0]) == matrix([[0], [0]])
        for i in range(depth):
            assert actual[i] == combine(matmul(linear[i], actual[i+1]), birth[i])
        return coefficient, actual, removed

    initial = [matrix([[i+1], [-1], [i**2+1], [2*i]]) for i in levels]
    physical = [matrix([[3*i], [1], [-2], [i-1]]) for i in levels]
    c0, e0, q0 = solve(initial)
    def with_hits(entries):
        return [combine(physical[i], matmul(joins[i], entries[i+1]))
                for i in range(depth)] + [physical[depth]]
    c1, e1, _ = solve(with_hits(e0))
    # Detect the error of dropping the backward sum before allowing hits.
    assert c1 != solve(with_hits(q0))[0]
    # Independently propagate the unmodified list and the two positive
    # compact occurrences, including all further hits of the first one.
    full = initial[depth], physical[depth]
    positive = matmul(compact, c0), matmul(compact, c1)
    for i in reversed(range(depth)):
        def step(v, j=i):
            return (matmul(linear[j], v[0]),
                    combine(matmul(linear[j], v[1]), matmul(joins[j], v[0])))
        a, b = step(full)
        full = combine(a, initial[i]), combine(b, physical[i])
        positive = step(positive)
        assert combine(full[0], positive[0], -1) == e0[i]
        assert combine(full[1], positive[1], -1) == e1[i]
    print("noncommuting scale products, forced residuals and subsequent hits OK")


def check_flat_column():
    # Exact one-dimensional residue calculation. The four-dimensional
    # kernel is a tensor product before multiplication by L^(3/2).
    for ratio in (3, 5, 7, 9):
        m = ratio//2
        kernel = {0: Q(1)}
        for order in range(1, 6):
            new = Counter()
            for v, p in kernel.items():
                for shift in range(-m, m+1):
                    new[v+shift] += p/ratio
            kernel = new
            for residue in range(ratio):
                assert sum(p for v, p in kernel.items() if v % ratio == residue) == Q(1, ratio)
                if order >= 2:
                    diff = sum(abs(kernel[v]-kernel[v-1]) for v in set(kernel) | {u+1 for u in kernel}
                               if v % ratio == residue)
                    assert diff <= Q(2, ratio**2)
    print("flat passive mass and first differences OK")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O for assertion checks")
    check_deletions()
    check_transport()
    check_flat_column()
