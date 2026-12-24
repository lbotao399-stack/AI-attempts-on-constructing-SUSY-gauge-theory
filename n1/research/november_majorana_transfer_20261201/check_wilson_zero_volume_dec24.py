"""Finite Wilson checks in exact arithmetic. No assertion about unbounded limits."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, prod

checks = Counter()


def verify(label, condition):
    if not condition:
        raise ArithmeticError((label, checks[label]))
    checks[label] += 1


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return list(map(list, zip(*a, strict=True)))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True) if a and b)


def mul(a, b):
    bt = transpose(b)
    return [[dot(row, col) for col in bt] for row in a]


def add(a, b, coefficient=1):
    return [
        [x + coefficient * y for x, y in zip(row, col, strict=True)]
        for row, col in zip(a, b, strict=True)
    ]


def scale(a, s):
    return [[s * x for x in row] for row in a]


def tensor(a, b):
    return [[x * y for x in r for y in s] for r in a for s in b]


def select(a, indices):
    return [[a[i][j] for j in indices] for i in indices]


def eliminate(matrix):
    n = len(matrix)
    a = [list(map(F, r + s)) for r, s in zip(matrix, eye(n), strict=True)]
    determinant = F(1)
    for k in range(n):
        i = next((i for i in range(k, n) if a[i][k]), None)
        if i is None:
            return 0, None
        if i != k:
            determinant *= -1
            a[k], a[i] = a[i], a[k]
        t = a[k][k]
        determinant *= t
        a[k] = [v / t for v in a[k]]
        for i in range(n):
            if i != k and (t := a[i][k]):
                a[i] = [v - t * w for v, w in zip(a[i], a[k], strict=True)]
    return determinant, [r[n:] for r in a]


def pfaffian(matrix):
    a = [list(map(F, r)) for r in matrix]
    n = len(a)
    verify("skew", n % 2 == 0 and a == scale(transpose(a), -1))
    result = F(1)
    for k in range(0, n, 2):
        j = next((i for i in range(k + 1, n) if a[k][i]), None)
        if j is None:
            return 0
        if j != k + 1:
            result *= -1
            a[j], a[k + 1] = a[k + 1], a[j]
            for row in a:
                row[j], row[k + 1] = row[k + 1], row[j]
        pivot = a[k][k + 1]
        result *= pivot
        for i in range(k + 2, n):
            for j in range(i + 1, n):
                a[i][j] -= (a[k][i] * a[k + 1][j] - a[k][j] * a[k + 1][i]) / pivot
                a[j][i] = -a[i][j]
    return result


def cross(u, v):
    return [u[i - 2] * v[i - 1] - u[i - 1] * v[i - 2] for i in range(3)]


def rotation(w):
    # A stereographic chart of the fundamental unit quaternion.
    s = dot(w, w)
    q = [F(2 * x, 1 + s) for x in w]
    t = F(1 - s, 1 + s)
    cols = []
    for v in eye(3):
        cv = cross(q, v)
        cols.append([v[i] + 2 * (t * cv[i] + cross(q, cv)[i]) for i in range(3)])
    return transpose(cols), q


def geometry():
    for w in product(range(-2, 3), repeat=3):
        a, q = rotation(w)
        verify("rotation", mul(a, transpose(a)) == eye(3))
        verify("orientation", eliminate(a)[0] == 1)
        for v in product(range(-1, 2), repeat=3):
            z = [dot(row, v) - x for row, x in zip(a, v, strict=True)]
            qv = cross(q, v)
            verify("curvature", dot(z, z) == 4 * dot(qv, qv))
    offsets = list(product(range(9), repeat=4))
    verify("offset count", sum(sum(i != 0 for i in x) < 2 for x in offsets) == 33)
    for offset in offsets:
        if sum(i != 0 for i in offset) < 2:
            continue
        runs = [(i, 3 * (j // 3)) for i, j in enumerate(offset) if j // 3]
        runs += [(i, j % 3) for i, j in enumerate(offset) if j % 3]
        last, length = runs[-1]
        verify("private line", length >= 1 and any(v for i, v in enumerate(offset) if i != last))
        verify("endpoints", all(sum(n for j, n in runs if i == j) == offset[i] for i in range(4)))
    # Integer edge lengths are the scaled two-sided inequalities on a cycle.
    for n in range(4, 11):
        for bit in product((0, 1), repeat=n):
            for twist in (0, n, -n):
                edges = []
                for i in range(n):
                    k = (i + 1) % n
                    shift = twist if k == 0 else 0
                    edges.extend(((i, k, 2 * bit[i] + shift), (k, i, 2 * bit[i] - shift)))
                labels = [0] * n
                for _ in range(n - 1):
                    for i, j, cost in edges:
                        labels[j] = min(labels[j], labels[i] + cost)
                feasible = all(labels[j] <= labels[i] + c for i, j, c in edges)
                verify("winding", feasible == (2 * sum(bit) >= abs(twist)))
    for n in range(8, 121):
        for width in range(2, n // 2 + 1):
            count = (n + width - 1) // width
            ends = [n * i // count for i in range(count + 1)]
            occupied = set()
            for left, right in zip(ends, ends[1:]):
                remaining = range(left, right - 2)
                image = {(i + k) % n for i in remaining for k in (-1, 0, 1)}
                verify("slice cut", len(remaining) <= width and not occupied.intersection(image))
                occupied.update(image)


def finite_stencil():
    # A time circle and one wrapped spatial direction. Two further shifts
    # are identity. Real four-spin Clifford representation on these axes.
    z = [[1, 0], [0, -1]]
    x = [[0, 1], [1, 0]]
    j = mul(z, x)
    g0 = tensor(tensor(z, eye(2)), eye(3))
    g1 = tensor(tensor(x, eye(2)), eye(3))
    c = tensor(j, eye(6))
    chirality = tensor(tensor(j, j), eye(3))
    one = eye(12)
    for gamma in (g0, g1):
        verify("Clifford", mul(gamma, gamma) == one)
        verify("conjugation", mul(c, gamma) == scale(mul(gamma, c), -1))
        verify("chirality", mul(chirality, gamma) == scale(mul(gamma, chirality), -1))
    pos = scale(add(one, g0), F(1, 2))
    neg = add(one, pos, -1)
    for a in (g1, chirality):
        verify("transverse", mul(mul(neg, a), neg) == scale(one, 0))
    n = 3
    dim = n * 12
    charge = tensor(eye(n), c)
    grade = tensor(eye(n), chirality)
    rotations = [eye(3), rotation([1, 1, 0])[0], rotation([1, 0, -1])[0]]
    verify("noncommuting", mul(rotations[1], rotations[2]) != mul(rotations[2], rotations[1]))

    def matrix(links, mass, seam):
        d = scale(eye(dim), 2 + mass)
        for r in range(n):
            for axis, gamma in enumerate((g0, g1)):
                dest = r if axis else (r + 1) % n
                factor = seam if not axis and dest == 0 else 1
                transport = tensor(eye(4), rotations[links[2 * r + axis]])
                for i, k, op, tr in (
                    (r, dest, add(one, gamma, -1), transport),
                    (dest, r, add(one, gamma), transpose(transport)),
                ):
                    hop = mul(op, tr)
                    for u, row in enumerate(hop):
                        for v, value in enumerate(row):
                            d[12 * i + u][12 * k + v] -= F(factor * value, 2)
        return d

    for mass, seam in product((F(0), F(1, 2592), -F(1, 2592)), (-1, 1)):
        base = [1, 2, 0, 1, 2, 0]
        fields = (base, [0] + base[1:], [0, 1] + base[2:])
        values = []
        for field in fields:
            d = matrix(field, mass, seam)
            verify("Hermitian", mul(grade, d) == transpose(mul(grade, d)))
            value = pfaffian(scale(mul(charge, d), -1)) / pfaffian(charge)
            det, green = eliminate(d)
            verify("Pfaffian", value**2 == det and det > 0)
            if mass >= 0:
                verify("divisor sign", value > 0)
            verify("inverse", mul(d, green) == eye(dim))
            values.append((d, value, green))
        support = list(range(24))
        ratios = []
        for i, k in ((0, 1), (1, 2), (0, 2)):
            d, p, g = values[i]
            new, p2, g2 = values[k]
            delta = add(new, d, -1)
            verify("change support", all(not any(row) for row in delta[24:] + transpose(delta)[24:]))
            h = select(g, support)
            change = select(delta, support)
            det, inv = eliminate(add(eye(24), mul(change, h)))
            verify("finite update", mul(h, inv) == select(g2, support))
            verify("density", det == (p2 / p) ** 2)
            ratios.append(det)
        verify("composition", ratios[0] * ratios[1] == ratios[2])
    # An actual zero at flat, massless periodic spin.
    flat = matrix([0] * (2 * n), 0, 1)
    verify("zero", eliminate(flat)[0] == 0 and pfaffian(mul(charge, flat)) == 0)
    verify("thermal", eliminate(matrix([0] * (2 * n), 0, -1))[0] > 0)


def marks():
    # Coincident singular values and distinct labels. Compare expansion
    # by Pfaffians of the filtered inverse and by selected paired minors.
    singular = [F(1, 8), F(1, 8), F(1, 3), F(2)]
    for k in range(1, 5):
        for seed in range(3):
            rows = [
                [((i + 2) ** (j + 1) + seed * j + i) % 17 - 8 for j in range(8)]
                for i in range(2 * k)
            ]
            for q in range(1, 5):
                for h in ([1, 0, 0], [1, 1, 1], [1, -2, 3], [0, 1, -1]):
                    weights = [
                        h[j] * max(1 / s, 1 / s**q)
                        for j, s in zip((0, 0, 1, 2), singular, strict=True)
                    ]
                    form = scale(eye(8), 0)
                    for j, w in enumerate(weights):
                        form[2 * j][2 * j + 1] = w
                        form[2 * j + 1][2 * j] = -w
                    lhs = pfaffian(mul(mul(rows, form), transpose(rows)))
                    rhs = 0
                    charge = 0
                    gram = [F(sum(r[2 * j] ** 2 + r[2 * j + 1] ** 2 for r in rows), 2)
                            * abs(weights[j]) for j in range(4)]
                    for pairs in combinations(range(4), k):
                        columns = [i for j in pairs for i in (2 * j, 2 * j + 1)]
                        minor = [[row[i] for i in columns] for row in rows]
                        term = eliminate(minor)[0] * prod(weights[j] for j in pairs)
                        verify("weighted columns", abs(term) <= prod(gram[j] for j in pairs))
                        rhs += term
                        charge += abs(term)
                    verify("grouped Pfaffian", lhs == rhs)
                    verify("variation", factorial(k) * charge <= sum(gram)**k)
    for scale_index in range(2, 15):
        for root in range(1, 200):
            for q in range(1, 5):
                order = root**2
                verify("series", (scale_index + root)**q <= (2 * scale_index)**q * order**2)


def contact():
    # Exact linear curls on a four-site periodic grid per axis.
    # cos(k) for frequencies k=0, pi/2, pi, 3pi/2.
    cosines = [1, 0, -1, 0]
    for i, j in combinations(range(4), 2):
        raw = clover = mixed = 0
        for modes in product(range(4), repeat=4):
            c = [cosines[k] for k in modes]
            u = [2 - 2 * t for t in c]
            if not sum(u):
                continue
            var = F(u[i] + u[j], sum(u))
            raw += var
            clover += F((1 + c[i]) * (1 + c[j]), 4) * var
            mixed += F(1 + c[i] + c[j] + cosines[(modes[i] + modes[j]) % 4], 4) * var
        verify("leaf", raw == F(255, 2))
        verify("regression", mixed == clover and 0 < clover < raw)
    # Use pi>3 and 0<kappa<1/2 for strict positivity.
    for k in range(1, 512):
        kappa = F(k, 1024)
        verify("color Gram", 3 * kappa > 16 * kappa**2 / 3)


def thermal():
    # Noncommuting even and odd insertions, fixed ordered gaps.
    v = [F(1), F(2, 3), F(1, 4), F(2, 7)]
    parity = [0, 0, 1, 1]
    odd = [[int(parity[i] != parity[j]) * (i - 2 * j) for j in range(4)] for i in range(4)]
    even = [[int(parity[i] == parity[j]) * (i + 2 * j) for j in range(4)] for i in range(4)]

    def power(n):
        return [[int(i == j) * v[i]**n for j in range(4)] for i in range(4)]

    def trace(matrix):
        return sum(row[i] for i, row in enumerate(matrix))

    for n in range(8, 41, 2):
        denom = trace(power(n))
        ratio = sum(t**n for t in v[2:]) / denom
        signs = [1, 1, -1, -1]
        verify("spin trace", 2 * ratio == 1 - dot(signs, [t**n for t in v]) / denom)
        for d in range(1, 4):
            word = mul(mul(odd, power(d)), even)
            w = mul(word, power(n // 2 - d))
            for l in range(n // 2 - d + 1):
                moments = []
                for a in (0, 1):
                    moments.append(sum(
                        w[i][j] ** 2 * (v[i] / v[j])**l
                        for i in range(4) for j in range(4) if parity[j] == a
                    ))
                rhs = trace(mul(mul(transpose(word), power(l)), mul(word, power(n - 2 * d - l))))
                verify("thermal ratio", rhs == sum(moments))
                verify("odd output", moments[0] <= sum(t**l for t in v[2:]) *
                       sum(elt**2 for row in word for elt in row))
                verify("odd input", moments[1] <= sum(t**(n - 2 * d - l) for t in v[2:]) *
                       sum(elt**2 for row in word for elt in row))
            inverse_moment = sum(w[i][j]**2 * v[j] / v[i] for i, j in product(range(4), repeat=2))
            verify("domain", inverse_moment == trace(mul(mul(transpose(w), power(-1)), mul(w, power(1)))))
    verify("long cylinder", 2 * 6 < 19 < F(176, 9))
    for s in range(2, 31):
        eps = F(1, s)
        d = eps**13
        verify("box cost", eps**10 < eps**5 and eps**5 < eps**4)
        for j in range(21):
            b = eps**12 * j
            verify("ground margin", d / (4 * (1 + b + d / 4)) - d / 16 > d / 16)
    # Rank-one joint invariants on a finite collection of component
    # representations. A zero-energy nonzero-momentum state is retained.
    for n in (4, 8, 16):
        for time, space in product((F(1), F(1, 2)), (1, -1)):
            avg = sum(time**i for i in range(n, 2 * n)) * sum(space**i for i in range(n)) / n**2
            if space == -1:
                verify("spatial average", avg == 0)
            elif time == 1:
                verify("invariant", avg == 1)
            else:
                verify("time average", 0 < avg < F(1, 2**n))


if __name__ == "__main__":
    geometry()
    finite_stencil()
    marks()
    contact()
    thermal()
    for name, count in sorted(checks.items()):
        print(name, count)
    print("PASS", sum(checks.values()), "exact checks in", len(checks), "groups")
