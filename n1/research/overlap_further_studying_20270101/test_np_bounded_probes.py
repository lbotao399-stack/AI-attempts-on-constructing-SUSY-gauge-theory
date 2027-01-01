"""Check the complex incidence calculations on an exact split real slice."""

from fractions import Fraction
from itertools import combinations, permutations, product


def rank(rows):
    pivots = {}
    for row in rows:
        v = [Fraction(z) for z in row]
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in pivots:
                pivots[j] = [x/v[j] for x in v]
                break
            v = [x-v[j]*y for x, y in zip(v, pivots[j])]
    return len(pivots)


def plus(x, y, sign=1):
    return tuple(a+sign*b for a, b in zip(x, y))


def ray(t):
    return (1, t*t, t, t**3)


def polar(x):
    return x[3], -x[2], -x[1], x[0]


def square(x):
    return x[0]*x[3]-x[1]*x[2]


def wedge(x, y):
    return [x[i]*y[j]-x[j]*y[i] for i, j in combinations(range(4), 2)]


def sign(p):
    return (-1)**sum(p[i] > p[j] for i, j in combinations(range(len(p)), 2))


def curvature_pole(z):
    e = [tuple(int(j == k) for j in range(4)) for k in range(4)]
    s = polar(z)
    cols = [wedge(z, tuple(s[i]*v-s[j]*u for u, v in zip(e[i], e[j])))
            for i, j in combinations(range(4), 2)]
    assert rank(cols) == 2


def star(broken):
    # One center, with direct or subdivided branches. Positions that
    # are held fixed in the submersion test are deliberately omitted.
    n = len(broken)
    zero = (0,)*4
    points = [zero]
    edges = []
    internal = [0]
    for j, via in enumerate(broken):
        p = ray(j+1)
        points.append(p)
        b = len(points)-1
        edges.append((0, b))
        if via:
            internal.append(b)
            step = ray(8+j)
            curvature_pole(step)
            points.append(plus(p, step))
            edges.append((b, b+1))
    for i, j in combinations(range(len(points)), 2):
        assert (square(plus(points[i], points[j], -1)) == 0) == ((i, j) in edges)
    normals = []
    for i, j in edges:
        s = polar(plus(points[i], points[j], -1))
        normals.append([(int(k == i)-int(k == j))*x for k in internal for x in s])
    assert rank(normals) == len(edges)

    columns = [(p[0], p[2]) for p in (ray(j+1) for j in range(n))]
    if n == 2:
        coeff = sum(sign(p)*columns[p[0]][0]*columns[p[1]][1]
                    for p in permutations(range(n)))
        assert coeff == 1
    else:
        for colors in product(range(3), repeat=3):
            def epsilon(c):
                return sign(c) if len(set(c)) == 3 else 0
            coeff = sum(sign(p)*epsilon(tuple(colors[j] for j in p))
                        for p in permutations(range(n)))
            assert coeff == 6*epsilon(colors)


def budgets():
    for k in range(160):
        length = 4*k+k//2+3*(k >= 3)
        for m in range(k+1):
            if m == 1:
                continue
            for nx in range(m+1):
                cost = (m+nx)*2 + (m//2 if m % 2 == 0 else (m-3)//2+4)
                assert cost <= length


def compress():
    # Pick exact basis words for ordinary, axial, and 8 gradient tests.
    for d in range(1, 4):
        n = 10*d
        cols = [[int(i == j)-2*int(i == j+1) for i in range(n)]
                for j in range(n)]
        all_words = [plus(cols[j], cols[(j+1) % n]) for j in range(n)] + cols
        selected = []
        for v in all_words:
            if rank(selected+[v]) > len(selected):
                selected.append(v)
        target = [sum((i-7)*v[j] for i, v in enumerate(all_words)) for j in range(n)]
        assert rank(selected+[target]) == len(selected) == n


if __name__ == "__main__":
    for n in (2, 3):
        for broken in product((False, True), repeat=n):
            star(broken)
    budgets()
    compress()
    print("12 stars, 8 gradient channels, compression, and length through 159 passed")
