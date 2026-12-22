"""Finite exact tests for Wilson contact series and intermediate tree rotations."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial, prod

counts = Counter()


def verify(name, expression):
    if not expression:
        raise AssertionError((name, counts[name]))
    counts[name] += 1


def perm_sign(x):
    return (-1) ** sum(u > v for u, v in combinations(x, 2))


# Signed permutations of determinant one. Only first and second moments
# of the adjoint and exact group-law changes are tested on this finite group.
def rotations():
    return [
        tuple(s * i for i, s in zip(p, signs, strict=True))
        for p in permutations((1, 2, 3))
        for signs in product((-1, 1), repeat=3)
        if perm_sign(p) * prod(signs) == 1
    ]


def rotate(g, x):
    return tuple((1 if i > 0 else -1) * x[abs(i) - 1] for i in g)


def compose(g, h):
    return rotate(g, h)


def dot(x, y):
    return sum(i * j for i, j in zip(x, y, strict=True))


def haar():
    group = rotations()
    verify("order", len(group) == 24)
    data = ((2, 1, 0), (1, -2, 3), (0, 2, -1), (0, 0, 1))
    for g, h in product(group, repeat=2):
        verify("closure", compose(g, h) in group)
        for x in data:
            verify("ordered", rotate(compose(g, h), x) == rotate(g, rotate(h, x)))
    for f, g, x, y in product(data, repeat=4):
        mean = sum(dot(f, rotate(v, x)) for v in group)
        square = sum(dot(f, rotate(v, x)) * dot(g, rotate(v, y)) for v in group)
        verify("pair", not mean and 3 * square == len(group) * dot(f, g) * dot(x, y))
    # Two constant Fourier terms with a common prefix. At fixed physical
    # links the conditional triangular map must be bijective joint Haar.
    for n, u in enumerate(group):
        r, middle, p = (group[(n + j) % 24] for j in (5, 11, 21))
        images = set()
        for v, w in product(group, repeat=2):
            first = compose(u, compose(v, r))
            second = compose(compose(first, middle), compose(w, p))
            images.add((first, second))
        verify("triangular", len(images) == 24**2)
        # Physical variables retain a nonconstant signed test weight.
        x, y, f, h = data
        price = (n - 9) * dot(x, rotate(u, y))
        verify(
            "two-roots",
            sum(price * dot(f, rotate(a, x)) * dot(h, rotate(b, y)) for a, b in images)
            == 0,
        )
    # One observation and a source through a shared matrix, independently
    # evaluated on the finite group with only the common adjoint Fourier block.
    for f, g, x, y in product(data, repeat=4):
        z = sum(dot(f, rotate(v, x)) * dot(g, rotate(v, y)) for v in group)
        verify("shared", Fraction(z, 24) == Fraction(dot(f, g) * dot(x, y), 3))


def path(site, side):
    u = [0] * len(site)
    vertices = [tuple(u)]
    while side > 1:
        side //= 3
        for i, x in enumerate(site):
            for _ in range(side * ((x // side) % 3)):
                u[i] += 1
                vertices.append(tuple(u))
    return tuple(vertices)


def distance(x, y):
    return sum(abs(u - v) for u, v in zip(x, y, strict=True))


def tree_checks():
    for dim, b, small in ((2, 27, 3), (2, 27, 9), (4, 9, 3)):
        sites = list(product(range(b), repeat=dim))
        paths = {u: path(u, b) for u in sites}
        corners = {u: tuple(i // small * small for i in u) for u in sites}
        for u, p in paths.items():
            verify(
                "prefix",
                p[-1] == u and paths[p[-2]] == p[:-1]
                if len(p) > 1
                else u == (0,) * dim,
            )
            root = corners[u]
            verify("suffix", p[: len(paths[root])] == paths[root])
            verify("suffix", all(corners[x] == root for x in p[len(paths[root]) - 1 :]))
            if root == (0,) * dim:
                first = u
                # This branch stays in the initial cell.
                verify("first-cell", all(max(x) < small for x in paths[first]))
            else:
                exits = {
                    tuple(small * int(i == axis) for i in range(dim))
                    for axis in range(dim)
                }
                verify("initial-exit", any(v in exits for v in p))
        # Exhaust all pairs in dimension two, vary all four-dimensional
        # endpoints against corners and a fixed set of interior offsets.
        targets = sites if dim == 2 else sites[::241] + [(2, 2, 2, 2), (8, 8, 8, 8)]
        for v in targets:
            q = paths[v]
            for u in sites:
                if corners[u] == corners[v]:
                    continue
                p = paths[u]
                n = 0
                while n + 1 < min(len(p), len(q)) and p[n + 1] == q[n + 1]:
                    n += 1
                d = len(p) + len(q) - 2 * n - 2
                verify(
                    "two-end",
                    any(
                        (w in p[n:] or w in q[n:])
                        and distance(u, w) + distance(v, w) <= d
                        for w in (corners[u], corners[v])
                    ),
                )
        # A face rooted one step to the transverse negative side can
        # touch an open fine bond of a middle third.
        for i, j in permutations(range(dim), 2):
            z = [small] * dim
            u = list(z)
            u[i] += small // 3
            u[j] -= 1
            other = corners[tuple(u)]
            verify("buffer", other != tuple(z) and distance(z, other) == small)
            for step in range(small // 3, 2 * small // 3):
                v = list(z)
                v[i] += step
                for offset in product((-1, 0, 1), repeat=dim):
                    x = tuple(a + t for a, t in zip(v, offset, strict=True))
                    verify(
                        "buffer",
                        max(abs(a - c) for a, c in zip(z, corners[x], strict=True))
                        <= small,
                    )


def spectra():
    for spin in range(17):
        for labels in product(range(4), repeat=3):
            spins = Counter({spin: 1})
            for k in labels:
                spins = Counter(
                    n for j in spins.elements() for n in range(abs(j - k), j + k + 1, 2)
                )
            dimension = (1 + spin) * prod(1 + k for k in labels)
            verify(
                "multiplicity",
                sum((n + 1) * count for n, count in spins.items()) == dimension,
            )
            verify("cutoff", min(spins) >= max(0, spin - sum(labels)))
            verify("multiplicity", sum(spins.values()) <= dimension)
    for m in range(1, 14):
        for lengths in product(range(m + 1), repeat=3):
            # A path can carry a constant matrix, retaining its whole dimension.
            slots = (2, 3, 5)
            raised = prod(d**length for d, length in zip(slots, lengths, strict=True))
            verify("cut-root", raised <= prod(slots) ** m)


def source_checks():
    for p in range(1, 25):
        total = sum(
            Fraction(2**k, factorial(i) * factorial(k) * factorial(p - i - 2 * k))
            for k in range(p // 2 + 1)
            for i in range(p - 2 * k + 1)
        )
        verify("degree", total <= 6**p)
        verify(
            "composition",
            sum(comb(p - 1, n - 1) for n in range(1, p + 1)) == 2 ** (p - 1),
        )
    # The t-polynomial is exp(Y) exp(-Q) exp(t Q).
    for r in range(21):
        for n in range(r // 2 + 1):
            value = sum(
                Fraction((-1) ** (n - j), factorial(j) * factorial(n - j))
                for j in range(n + 1)
            )
            verify("restore", value == int(n == 0))
    for beta in range(2, 13):
        for r in range(17):
            for n in range(r // 2 + 1):
                verify("radius", beta ** (5 * n) <= beta ** (5 * (r // 2)))
    # Exponential in left tags compared with the ordered field determinant.
    for k in range(8):
        for order in permutations(range(k)):
            tagged = [label for i, j in enumerate(order) for label in (i, k + j)]
            tag_sign = (-1) ** k * perm_sign(tagged)
            field_sign = (-1) ** (k * (k - 1) // 2) * perm_sign(order)
            verify("mixed-contact", tag_sign == (-1) ** (k * (2 * k - 1)) * field_sign)
    # Exact exponents (a, B, sqrt(beta)) in the integrated prices.
    v = (-4, -4, 0)
    w = (2, 0, 1)
    eta = (2, 4, 1)

    def add(*values):
        return tuple(map(sum, zip(*values, strict=True)))

    verify("cost", add(v, eta, eta, eta) == (2, 8, 3))
    verify("cost", add(v, w, w, (0, 0, 16)) == (0, -4, 18))
    verify("cost", add(v, w, w, (0, 4, -2)) == (0, 0, 0))
    verify(
        "cost", add(v, w, (Fraction(5, 2), 0, 0), (0, 4, 8)) == (Fraction(1, 2), 0, 9)
    )
    for k in range(5, 65):
        power = Fraction(1, k)
        verify("power", 2 - 8 * power > 0 and 2 - 4 * power > 0)
    for i, j in ((2, 8), (0, -4), (2, 4)):
        verify("floor", Fraction(i) - Fraction(j, 6) >= Fraction(1, 2))


def main():
    haar()
    tree_checks()
    spectra()
    source_checks()
    print(dict(sorted(counts.items())))
    print("PASS", sum(counts.values()))


if __name__ == "__main__":
    main()
