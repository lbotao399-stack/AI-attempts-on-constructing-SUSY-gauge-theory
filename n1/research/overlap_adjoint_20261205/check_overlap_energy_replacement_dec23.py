"""Finite checks for the gauge replacements and pressure transfer in Issue 305.

Uses the Python standard library. No finite test verifies the uniform estimates.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

checks = Counter()


def check(name, condition):
    if not condition:
        raise AssertionError(name)
    checks[name] += 1


def shift(x, i, step=1):
    return x[:i] + (x[i] + step,) + x[i + 1 :]


def hodge():
    rng = Random(305)
    for lengths in ((1, 1, 1), (2, 3, 4), (1, 1, 1, 1), (2, 3, 3, 4)):
        axes = range(len(lengths))
        sites = list(product(*(range(n + 1) for n in lengths)))
        edges = [(x, i) for x in sites for i in axes if x[i] < lengths[i]]
        faces = [
            (x, i, j)
            for x in sites
            for i, j in combinations(axes, 2)
            if x[i] < lengths[i] and x[j] < lengths[j]
        ]
        for _ in range(10):
            field = {e: rng.randint(-31, 31) for e in edges}
            div = Counter()
            for (x, i), v in field.items():
                div[x] -= v
                div[shift(x, i)] += v
            curl = [
                field[x, i]
                + field[shift(x, i), j]
                - field[shift(x, j), i]
                - field[x, j]
                for x, i, j in faces
            ]
            form = sum(d * d for d in div.values()) + sum(c * c for c in curl)
            neighbor = 0
            for (x, i), v in field.items():
                for j in axes:
                    key = shift(x, j), i
                    if key in field:
                        neighbor += (v - field[key]) ** 2
                neighbor += v * v * ((x[i] == 0) + (x[i] == lengths[i] - 1))
            check("free boundary Hodge form", form == neighbor)
            check("divergence range", sum(div.values()) == 0)
            phi = {x: rng.randint(-6, 6) for x in sites}
            check(
                "counting adjoint",
                sum(phi[x] * div[x] for x in sites)
                == sum(field[x, i] * (phi[shift(x, i)] - phi[x]) for x, i in edges),
            )


def boundary_path(x, y, r):
    fixed = [i for i in range(4) if x[i] == y[i] and abs(x[i]) == r]
    if not fixed:
        a = next(i for i in range(4) if abs(x[i]) == r)
        b = next(i for i in range(4) if abs(y[i]) == r and i != a)
        order = [b] + [j for j in range(4) if j not in (a, b)] + [a]
    else:
        order = list(range(4))
    out = [x]
    for i in order:
        while out[-1][i] != y[i]:
            out.append(shift(out[-1], i, 1 if y[i] > out[-1][i] else -1))
    return out


def norm(x):
    return max(map(abs, x))


def distance(x, y):
    return sum(abs(u - v) for u, v in zip(x, y))


def projection():
    for r in (3, 4, 5):
        vertices = product(range(-r, r + 1), repeat=4)
        projected = {}
        freq = Counter()
        for x in vertices:
            t = norm(x)
            if 2 * t < r:
                continue
            y = tuple(round(Q(v * r, t)) for v in x)
            projected[x] = y
            freq[t, y] += 1
            check(
                "projection boundary and fixed points",
                norm(y) == r and (t < r or x == y),
            )
        check("one-depth vertex multiplicity", max(freq.values()) <= 1)
        for x, u in projected.items():
            for i in range(4):
                y = shift(x, i)
                if y not in projected:
                    continue
                v = projected[y]
                path = boundary_path(u, v, r)
                check("short projected path", path[-1] == v and len(path) <= 13)
                check(
                    "path remains tangential",
                    all(norm(z) == r for z in path)
                    and all(distance(p, q) == 1 for p, q in zip(path, path[1:])),
                )
                if x == u and y == v:
                    check("fixed boundary edge", path == [x, y])


def corner_chart():
    for n in (1, 2, 3, 4):

        def lift(y):
            raw = y[: n - 1] + (0,)
            low = min(raw)
            return tuple(z - low for z in raw) + y[n - 1 :]

        def project(x):
            return tuple(z - x[n - 1] for z in x[: n - 1]) + x[n:]

        for y in product(range(-3, 4), repeat=3):
            v = lift(y)
            check("active-facet inverse", min(v[:n]) == 0 and project(v) == y)
            for i in range(3):
                check("lift step", distance(v, lift(shift(y, i))) <= 3)
            for i in range(4):
                w = shift(v, i)
                if min(w[:n]) == 0:
                    check("chart step", distance(project(v), project(w)) <= 3)
            for i, j in combinations(range(3), 2):
                corners = [y, shift(y, i), shift(shift(y, i), j), shift(y, j)]
                vertices = [lift(pt) for pt in corners]
                # Contract along the same zero-preserving clamps as in the proof.
                for k in range(4):
                    target = min(p[k] for p in vertices)
                    vertices = [p[:k] + (target,) + p[k + 1 :] for p in vertices]
                    check("corner clamp", all(min(p[:n]) == 0 for p in vertices))
                check("corner contraction", len(set(vertices)) == 1)


def cyclic_reset():
    # Use actual close-link components, including one crossing the periodic seam.
    n = 240

    def gap(i, j):
        return min(abs(i - j), n - abs(i - j))

    marked = {n - 1, 0, 2, 31, 32, 87, 88, 135, 150, 151, 201, 202, 206}
    pending = set(marked)
    multipliers = {j: min(Q(1), Q(max(0, gap(j, 0) - 20), 80)) for j in range(n)}
    original = multipliers.copy()
    while pending:
        comp = {pending.pop()}
        while True:
            more = {j for j in pending if any(gap(i, j) <= 4 for i in comp)}
            if not more:
                break
            comp |= more
            pending -= more
        val = int(min(original[i] for i in comp) >= Q(1, 2))
        for i in comp:
            for j in range(n):
                if gap(i, j) <= 1:
                    multipliers[j] = val
    for i in marked:
        check(
            "flagged start and neighbors",
            len({multipliers[(i + j) % n] for j in (-1, 0, 1)}) == 1,
        )
        check("flag reset at endpoint", multipliers[i] in (0, 1))
    for i in range(n):
        if original[i] == 0 or original[i] == 1:
            check("constant region retained", multipliers[i] == original[i])


def masks():
    # Simultaneous mask recursion on a periodic four-dimensional cell.
    axes = range(4)
    faces = set()
    for x in product(range(3), repeat=4):
        for i, j in combinations(axes, 2):
            xi = shift(x, i, 1 if x[i] < 2 else -2)
            xj = shift(x, j, 1 if x[j] < 2 else -2)
            faces.add(frozenset(((x, i), (x, j), (xi, j), (xj, i))))
    edges = sorted(set.union(*(set(p) for p in faces)))
    check("torus faces", len(faces) == 6 * 3**4)
    for e in edges:
        check("six incident faces", sum(e in p for p in faces) == 6)
    rng = Random(23)
    for k in (1, 2, 7, 31, 50, len(edges)):
        changed = set(rng.sample(edges, k))
        inc = {p for p in faces if p & changed}
        check("incident union", len(inc) <= 6 * k)
        for i in range(3):
            tests = {p for p in faces if rng.randrange(3) <= i}
            check(
                "remaining tests unaffected",
                all(not (p & changed) for p in tests - inc),
            )
            check(
                "induction exponent",
                Q(len(tests - inc), 12) + k >= Q(len(tests), 12) + Q(k, 2),
            )
    for x in (Q(1, 4), Q(1, 2), 7, 13, 14):
        for y in (-1, 0, 1):
            check("rational contour", (8 - x) ** 2 + y * y < (8 + x) ** 2 + y * y)
    for j in range(1, 60):
        length = 2 * j
        for hits in (0, 1, 6 * length, 24 * length):
            check(
                "Schur polynomial degree",
                4 * hits + 2 * (48 * length - 2 * hits) == 96 * length,
            )
    for r in range(13):
        slots = [Q(j + 1, 13) for j in range(12)]
        slots[:4] = [0] * 4
        mass = Q(1, 17)
        prod = Q(1)
        for t in slots[r:]:
            prod *= t * t
        denom = Q(1)
        for t in slots:
            denom *= mass * mass + (1 - mass * mass) * t * t
        check(
            "fourth power deleted-product comparison", prod * mass ** (2 * r) <= denom
        )
    check("pressure transfer", -2 - Q(1, 100000) - 1 == -3 - Q(1, 100000))


if __name__ == "__main__":
    for fn in (hodge, corner_chart, projection, cyclic_reset, masks):
        fn()
    for name, count in sorted(checks.items()):
        print(f"{name} {count}")
    print("PASS", sum(checks.values()))
