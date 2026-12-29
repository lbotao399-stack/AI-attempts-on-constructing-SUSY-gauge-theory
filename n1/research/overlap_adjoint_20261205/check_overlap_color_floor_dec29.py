"""Exact finite controls for the conditional cell and color estimates.

Run with Python 3.11 or later. No sampling or RG estimates are certified.
"""

from collections import Counter
from fractions import Fraction as Q
from hashlib import sha1
from itertools import combinations, product
from math import factorial, prod
from pathlib import Path
from random import Random
import re


HERE = Path(__file__).resolve().parent
BASE = "e2fc2681774adf8dee2a0175cefb03b0f4b91b61"
NOTES = ("overlap_cell_tails_dec29.md", "overlap_color_floor_dec29.md",
         "overlap_conditioned_stencils_dec29.md")
COUNTS = Counter()


def check(flag, name, detail=None):
    if not flag:
        raise AssertionError((name, detail))
    COUNTS[name] += 1


def sources():
    found = {}
    for note in NOTES:
        text = (HERE / note).read_text()
        check(BASE in text, "source revision", note)
        for link in re.findall(r"\]\(([^)]+\.md)\)", text):
            check((HERE / link).is_file(), "local link", link)
            if link in NOTES:
                continue
            m = re.search(r"\]\(" + re.escape(link) + r"\)\s+\*\*([0-9a-f]{40})\*\*", text)
            check(bool(m), "documented pin", link)
            data = (HERE / link).read_bytes()
            actual = sha1(b"blob %d\0" % len(data) + data).hexdigest()
            check(actual == m[1], "pinned blob", (link, m[1], actual))
            found[link] = actual
    check(len(found) >= 20, "input count", len(found))
    print(f"Base {BASE}, {len(found)} distinct pinned files")


def majorants():
    # m = l^5 and u = q^10 make all lattice powers rational.
    for l, q in product(range(1, 26), range(1, 12)):
        m, u, r = l**5, q**10, q**25
        per = Q(r * l**6, u**4)
        total = Q(r, l**14)
        mixed = Q(r**2, u**4 * l**8)
        check(min(per, total) <= Q(1, q**3), "joint radius", (m, u))
        check(per * total == mixed, "distinguished join")
        check((per <= total) == (m <= u), "root crossover")
        for v in range(2, 7):
            # Linear transfer at half the available bound and one merged term.
            check(per * v**6 / 2 <= Q(r*(l*v)**6, 2*u**4), "child count")
            check(total / (2*v**14) == Q(r, 2*(l*v)**14), "no child count")
            check(mixed / (2*v**14) + total*per/(2*v**8)
                  <= Q(r**2, u**4*(l*v)**8), "degree at least two")
    for j in range(1, 22):
        for n in range(4, 23):
            z = Q(1, n)
            check(sum(k*z**(k-2) for k in range(2, j+2))
                  < (2-z)/(1-z)**2 <= Q(28, 9)+Q(1, 100), "root series")
    for m in range(16, 1025):
        n = m // 8
        check(Q(m, 16) <= n and Q(2*n, m) <= Q(1, 4), "tail order")
    check(Q(9, 20)*Q(5, 2) == Q(9, 8) > 1, "entropy margin")
    check(Q(9, 20)-Q(1, 2) == -Q(1, 20), "cell margin")
    check(Q(5, 2)-Q(14, 5) == -Q(3, 10), "smallness")
    check(Q(1, 2)-Q(7, 10) == -Q(1, 5), "descendants")
    check(Q(1, 20)*2 < Q(1, 5) < Q(1, 2), "ordered expansions")
    check(Q(1, 100) < Q(1, 40) < Q(1, 20), "first levels")
    # A single square-zero variable cannot be reused for the moment.
    # Use different variables for every copy, also at identical sites.
    for n in range(1, 5):
        full = (1 << (2*n))-1
        for values in ((2, 2, -1), (1, -3, 4), (0, 2, 2)):
            for center in (Q(1, 3), Q(-3, 4)):
                coeff = {0: Q(1)}
                for term in (*values, -center):
                    for j in range(2*n):
                        for key, c in tuple(coeff.items()):
                            if not key & (1 << j):
                                mask = key | (1 << j)
                                coeff[mask] = coeff.get(mask, 0) + term*c
                check(coeff[full] == (sum(values)-center)**(2*n),
                      "centered exponential")
                check(factorial(2*n)*Q(1, factorial(2*n)) == 1, "label permutations")


def walk_counts():
    for sides in product((2, 3), repeat=4):
        sites = list(product(*(range(length) for length in sides)))
        counts = Counter()
        for x, z in product(sites, repeat=2):
            for axis in range(4):
                a, b = sorted((x[axis], z[axis]))
                for k in range(a, b):
                    counts[(axis, z[:axis]+(k,)+x[axis+1:])] += 1
        for (axis, edge), v in counts.items():
            j, n = edge[axis], sides[axis]
            expect = 2*(j+1)*(n-1-j)*prod(sides)//n
            check(v == expect <= n*len(sites), "path congestion")
    for n in range(3, 7):
        counts = Counter()
        for x in product(range(n), repeat=4):
            for i, j in combinations(range(4), 2):
                path = ((i, 1), (j, 1), (i, -1), (j, -1))
                for t in range(4):
                    y = list(x)
                    seam = 1
                    for k, d in path[t:]+path[:t]:
                        if y[k]+d not in range(n):
                            seam = -seam
                        if d < 0:
                            y[k] = (y[k]-1) % n
                        counts[(tuple(y), k)] += 1
                        if d > 0:
                            y[k] = (y[k]+1) % n
                    check(tuple(y) == x and seam == 1, "oriented clover seam")
        check(len(counts) == 4*n**4 and set(counts.values()) == {24}, "link multiplicity")
    for u in range(1, 20):
        for side in range(u, 20*u):
            widths = [u] * (side//u)
            widths[-1] += side % u
            check(sum(widths) == side and min(widths) >= u and max(widths) <= 2*u,
                  "last cell")


def transpose(a):
    return tuple(zip(*a))


def mm(a, b):
    return tuple(tuple(sum(i*j for i, j in zip(row, col, strict=True))
                       for col in transpose(b)) for row in a)


def sub(a, b):
    return tuple(tuple(i-j for i, j in zip(row, col, strict=True))
                 for row, col in zip(a, b, strict=True))


def dot(a, b):
    return sum(i*j for x, y in zip(a, b, strict=True) for i, j in zip(x, y, strict=True))


def norm2(a):
    return dot(a, a)


def tr(a):
    return sum(a[i][i] for i in range(3))


def identity(v=1):
    return tuple(tuple(v if i == j else 0 for j in range(3)) for i in range(3))


def tracefree(a):
    return sub(a, identity(Q(tr(a), 3)))


def cross(n):
    x, y, z = n
    return ((0, -z, y), (z, 0, -x), (-y, x, 0))


def bracket(j, a):
    return sub(mm(j, a), mm(a, j))


def rot(c, v):
    # Ad of the unit quaternion (c,v). d pi(U-U^-1) on vectors is 4[v]_x.
    x = cross(v)
    return tuple(tuple((i == j)+2*c*x[i][j]+2*mm(x, x)[i][j] for j in range(3))
                 for i in range(3))


def quat(a, b):
    t, x, y, z = a
    u, i, j, k = b
    return (t*u-x*i-y*j-z*k, t*i+u*x+y*k-z*j,
            t*j+u*y+z*i-x*k, t*k+u*z+x*j-y*i)


def conj(x):
    return (x[0], -x[1], -x[2], -x[3])


def color():
    check(6*371**2 > 900**2 and Q(27, 16)+Q(8, 9) == Q(371, 144),
          "Gaussian trace margin")
    check((Q(1, 4)-Q(1, 8))**2/7 == Q(1, 448), "clover density")
    check(2/(1-Q(1, 2*120**2)) < 3, "collar factor")
    basis = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    generators = list(map(cross, identity()))
    rng = Random(305)
    for _ in range(160):
        p, w = (tuple(tuple(rng.randint(-4, 4) for _ in range(4)) for _ in range(3))
                for _ in range(2))
        P, W = (mm(x, transpose(x)) for x in (p, w))
        S = tracefree(P)
        check(sum(norm2(mm(j, p)) for j in generators) == 2*norm2(p), "adjoint Casimir")
        check(sum(norm2(bracket(j, S)) for j in generators) == 6*norm2(S),
              "traceless Casimir")
        deriv = 0
        for i, j in combinations(range(3), 2):
            for q in basis:
                left = quat(quat(conj(w[i]), q), p[j])
                right = quat(quat(conj(w[j]), q), p[i])
                deriv += sum((l-r)**2 for l, r in zip(left, right, strict=True))
        check(Q(deriv, 4)+dot(S, tracefree(W)) == Q(2, 3)*tr(P)*tr(W),
              "opposite Gram identity")
        v = [rng.randint(-3, 3) for _ in range(3)]
        n, b = sum(i*i for i in v), 2048
        c = Q(b*b-n, b*b+n)
        imag = tuple(Q(2*b*i, b*b+n) for i in v)
        a = rot(c, imag)
        j = cross([4*t for t in imag])
        check(mm(a, transpose(a)) == identity() and 2-2*c < Q(1, 120**2), "admitted leaf")
        check(norm2(mm(j, p)) <= 9*norm2(sub(p, mm(a, p))), "adjoint leaf")
        check(norm2(bracket(j, S)) <= 9*norm2(sub(S, mm(mm(a, S), transpose(a)))),
              "tensor leaf")


if __name__ == "__main__":
    sources()
    majorants()
    walk_counts()
    color()
    for group, count in sorted(COUNTS.items()):
        print(f"{group} {count}")
    print(f"PASS {sum(COUNTS.values())} finite checks in {len(COUNTS)} groups")
