"""Finite checks for overlap_measured_division_dec27.md, issue 305.

Operator Li Botao. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
All calculations use integers. No estimate of a physical integral is tested.
"""

from functools import cache
from itertools import combinations, product
from random import Random

DIM = (16, 40)
RNG = Random(3051227)


def subsets(indices):
    for k in range(len(indices) + 1):
        yield from combinations(indices, k)


def rest(j, k):
    return tuple(i for i in j if i not in k)


def sign(weights, i, j):
    """Double weights 6,7,8. Move j into the leading positions."""
    odd = [x for x in i if weights[x] % 2]
    order = [x for x in j + rest(i, j) if x in odd]
    assert sorted(order) == odd
    swaps = 0
    for at, x in enumerate(order):
        r = odd.index(x)
        odd[at:r+1] = [x] + odd[at:r]
        swaps += r - at
    return (-1)**swaps


def check_signs():
    checked = negative = 0
    for n in range(1, 7):
        full = tuple(range(n))
        for weights in product((6, 7, 8), repeat=n):
            for j in subsets(full):
                if sum(8-weights[x] for x in j) > 1:
                    continue
                s = sign(weights, full, j)
                for k in subsets(j):
                    second = rest(j, k)
                    a = sign(weights, full, k)
                    b = sign(weights, rest(full, k), second)
                    assert s == a*b
                    assert sign(weights, j, k) == 1
                    negative += s < 0
                    checked += 1
    assert negative
    return checked, negative


def matrix(m, n, lower=False):
    return [[int(i == j) if lower and i <= j else RNG.randint(-2, 2)
             for j in range(n)] for i in range(m)]


def vec(n):
    return [RNG.randint(-4, 4) for _ in range(n)]


def dot(u, v):
    assert len(u) == len(v)
    return sum(x*y for x, y in zip(u, v))


def apply(a, v):
    return [dot(row, v) for row in a]


def compose(a, b):
    return [[dot(row, col) for col in zip(*b)] for row in a]


def total(vectors):
    vectors = list(vectors)
    assert vectors and len({len(v) for v in vectors}) == 1
    return list(map(sum, zip(*vectors)))


def diff(u, v):
    return [x-y for x, y in zip(u, v)]


def solve(a, rhs):
    # Unit lower triangular. The gauge-to-Dirac block is allowed to mix.
    x = []
    for i, row in enumerate(a):
        assert row[i] == 1 and not any(row[i+1:])
        x.append(rhs[i] - dot(row[:i], x))
    assert apply(a, x) == rhs
    return x


def trial(p):
    weights = (8, 7, 8, 6, 7, 8, 7)
    full = tuple(range(len(weights)))

    def typ(t, j):
        return t - sum(8-weights[x] for x in j)

    allowed = [j for j in subsets(full) if typ(p, j) >= 0]

    @cache
    def basis(t, j):
        if t == 0 and not j:
            return [[int(i == k) for k in range(16)] for i in range(16)]
        return matrix(DIM[typ(t, j)], DIM[t], lower=not j)

    # The same singleton readings are used at every diagonal of that type.
    single = [matrix(n, n, lower=True) for n in DIM]

    @cache
    def raw_test(j, k):
        return (single[typ(p, j)] if j == k else
                matrix(DIM[typ(p, j)], DIM[typ(p, k)]))

    def a(j, k):
        return basis(typ(p, k), rest(j, k))

    c = {j: vec(DIM[typ(p, j)]) for j in allowed}
    d, measured = {}, {}
    for j in allowed:
        raw_rhs = c[j]
        for k in subsets(j):
            if k != j:
                raw_rhs = diff(raw_rhs, apply(a(j, k), d[k]))
        d[j] = solve(a(j, j), raw_rhs)
        # Compute (8) directly from unrelated detector values of the raw rows.
        y = total(apply(raw_test(j, u), c[u]) for u in subsets(j))
        for k in subsets(j):
            if k != j:
                for u in subsets(j):
                    if set(k) <= set(u):
                        y = diff(y, apply(raw_test(j, u), apply(a(u, k), measured[k])))
        measured[j] = solve(compose(raw_test(j, j), a(j, j)), y)
        assert measured[j] == d[j]

    # Independently compare both expansions on the full signed word.
    full_test = {j: vec(DIM[typ(p, j)]) for j in allowed}
    lhs = sum(sign(weights, full, j)*dot(full_test[j], c[j]) for j in allowed)
    rhs = 0
    for k in allowed:
        for second in subsets(rest(full, k)):
            t = typ(p, k)
            if typ(t, second) < 0:
                continue
            j = tuple(sorted(k+second))
            s = sign(weights, full, k) * sign(weights, rest(full, k), second)
            rhs += s * dot(full_test[j], apply(basis(t, second), d[k]))
    assert lhs == rhs

    # Check regrouping into ordinary spin responses (10)-(13).
    @cache
    def hit(j):
        return matrix(16, 16)

    spin_checked = 0
    for j in allowed:
        if typ(p, j):
            continue
        left, right = [], []
        for u in subsets(j):
            if typ(p, u):
                continue
            # Remove the completed odd columns first.
            b = c[u]
            for k in subsets(u):
                if typ(p, k):
                    b = diff(b, apply(a(u, k), d[k]))
            left.append(apply(hit(rest(j, u)), b))
        for k in subsets(j):
            if typ(p, k):
                continue
            h = rest(j, k)
            for x in subsets(h):
                right.append(apply(hit(rest(h, x)), apply(basis(0, x), d[k])))
        assert total(left) == total(right)
        spin_checked += 1
    return len(allowed), spin_checked


def main():
    print("Nested sign checks and negative cases", *check_signs())
    results = [trial(p) for _ in range(5) for p in (0, 1)]
    print("Recovered columns and spin checks", *total(results))


if __name__ == "__main__":
    main()
