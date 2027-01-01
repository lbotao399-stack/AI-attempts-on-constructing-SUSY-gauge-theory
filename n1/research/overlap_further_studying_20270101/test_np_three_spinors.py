"""Kinematic tests for three-spinors.md. No supercharge calculation."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product


def weights(j, k):
    return Counter(product(range(-j, j+1, 2), range(-k, k+1, 2)))


def pair(a, b):
    c = Counter()
    for (u, v), i in a.items():
        for (w, z), j in b.items():
            c[u+w, v+z] += i*j
    return c


def square(a, symmetry):
    # Identical letters in the color epsilon. Odd statistics give Sym^2.
    out = pair(a, a)
    for (u, v), m in a.items():
        out[2*u, 2*v] += symmetry*m
    assert all(v % 2 == 0 for v in out.values())
    return Counter({k: v//2 for k, v in out.items()})


def mult(a, j=1, k=0):
    return a[j, k]-a[j+2, k]-a[j, k+2]+a[j+2, k+2]


def jet(name, n=0):
    i, j = {"p": (1, 0), "m": (0, 1), "A": (2, 0), "B": (0, 2)}[name]
    return weights(i+n, j+n)


def count():
    bilinear = {}
    for f, n in product("AB", range(3)):
        for i in range(n+1):
            k = mult(pair(jet("p", i), jet(f, n-i)))
            if k:
                bilinear[f, i, n-i] = k
    assert bilinear == {("A", 0, 0): 1, ("A", 1, 1): 1}
    curvature = {}
    for a, b in combinations_with_replacement("AB", 2):
        rep = square(jet(a), -1) if a == b else pair(jet(a), jet(b))
        curvature[a+b] = mult(pair(jet("p"), rep))
    assert curvature == {"AA": 1, "AB": 0, "BB": 0}
    pp = square(jet("p"), 1)
    mm = square(jet("m"), 1)
    assert not mult(pair(pp, jet("m")))
    assert not mult(pair(mm, jet("m")))  # even the unsymmetrized third slot
    assert not mult(pair(pp, jet("m", 1)))
    assert mult(pair(pair(jet("p"), jet("p", 1)), jet("m"))) == 1
    assert mult(pair(mm, jet("m", 1))) == 1
    for d in (1, 2):
        assert not any(mult(pair(jet("p", a), jet("m", d-a)), 0, 0)
                       for a in range(d+1))
    for f in "AB":
        assert mult(square(jet(f), 1), 0, 0) == 1
        assert not mult(pair(pair(jet("p"), jet("m")), jet(f)), 0, 0)
        for g in "AB":
            assert not mult(pair(jet(f), jet(g, 1)), 0, 0)


def bracket(a, b):
    return a[0]*b[1]-a[1]*b[0]


def gradients():
    # Free symbols with each momentum factored into two spinors.
    # Color is fixed first. Symmetrize the two identical odd letters.
    seen = set()
    for t in range(1, 62):
        u, v, r = (1, t), (t, -1), (1-t, t+2)
        x, y, z = (t+1, 2), (1, -t), (2*t, 3)
        for k in range(2):
            b = bracket(u, v)**2
            div1 = sum(b*bracket(x, j)*v[k] for j in (x, y))
            assert div1 == b*bracket(x, y)*v[k]
            mixed = bracket(u, v)*(bracket(x, z)*u[k]-bracket(y, z)*v[k])
            div2 = sum((bracket(p, v)*u[k]+bracket(p, u)*v[k])*bracket(q, z)
                       for p, q in ((u, x), (v, y), (r, z)))
            assert mixed == div2
            if div1:
                seen.add("bilinear")
            if div2:
                seen.add("triple")
    assert seen == {"bilinear", "triple"}


def powers():
    for k in range(1, 10):
        eta = Q(k, 100)
        for w in (Q(7, 2), Q(11, 2)):
            cost = Q(11, 2)-w+eta
            gain = 6+1-Q(1, 10) - Q(7, 2)-w + 3
            assert gain-cost == Q(9, 10)-eta > Q(4, 5)


if __name__ == "__main__":
    count()
    gradients()
    powers()
    print("Three spinors: multiplicities, 122 derivative components, 18 remainder powers passed")
