"""Exact tests for sparse, probe, margin and witness. No lattice limit is simulated.

Python standard library only. Two full roots have three adjoint lines of
each chirality. Paired occupations are computed independently of the
ordinary complementary minors, and Wick contacts are expanded by Pfaffians.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb

counts = Counter()


def check(key, ok):
    if not ok:
        raise ArithmeticError(key)
    counts[key] += 1


def matrix(n, m, f):
    return [[f(i, j) for j in range(m)] for i in range(n)]


def identity(n):
    return matrix(n, n, lambda i, j: int(i == j))


def transpose(a):
    return list(map(list, zip(*a)))


def multiply(a, b):
    return [[sum(x*y for x, y in zip(r, c)) for c in zip(*b)] for r in a]


def plus(a, b, scale=1):
    return [[x+scale*y for x, y in zip(r, t)] for r, t in zip(a, b)]


def inv(a):
    n = len(a)
    u = [list(map(Q, r + t)) for r, t in zip(a, identity(n))]
    for j in range(n):
        k = next(i for i in range(j, n) if u[i][j])
        u[j], u[k] = u[k], u[j]
        p = u[j][j]
        u[j] = [x / p for x in u[j]]
        for i in range(n):
            if i != j:
                u[i] = [x-u[i][j]*y for x, y in zip(u[i], u[j])]
    return [r[n:] for r in u]


def det(a):
    # Exact fraction-free elimination on integer data.
    if not a:
        return 1
    u = [r[:] for r in a]
    prev = sign = 1
    for j in range(len(a)-1):
        if not u[j][j]:
            k = next((i for i in range(j+1, len(a)) if u[i][j]), None)
            if k is None:
                return 0
            u[k], u[j] = u[j], u[k]
            sign = -sign
        for i in range(j+1, len(a)):
            for k in range(j+1, len(a)):
                value = u[j][j]*u[i][k]-u[i][j]*u[j][k]
                u[i][k], rem = divmod(value, prev)
                if rem:
                    raise ArithmeticError("Bareiss remainder")
        prev = u[j][j]
    return sign*u[-1][-1]


def minor(a, rows, cols):
    return det([[a[i][j] for j in cols] for i in rows])


def sign(k):
    return 1 - 2*(k % 2)


def subsets(items):
    t = tuple(items)
    for k in range(len(t)+1):
        yield from combinations(t, k)


def pfaffian(a):
    @lru_cache(None)
    def pf(t):
        if not t:
            return 1
        if len(t) % 2:
            return 0
        return sum(sign(j+1)*a[t[0]][t[j]]*pf(t[1:j]+t[j+1:])
                   for j in range(1, len(t)) if a[t[0]][t[j]])
    return pf


def contact_polynomial():
    # Two roots, three lines of one chirality and one of the other per
    # root. The linear maps are nonorthogonal. Their supports are disjoint.
    for seed, orientation in product((1, 3), (-1, 1)):
        sides = [orientation*s for s in (1, 1, 1, -1)]*2
        b = matrix(8, 10, lambda i, j:
                   (1 + ((i % 4+1)**2 + seed*j + i*j*j) % 9)
                   * int(i//4 == j//5))
        gram = multiply(b, transpose(b))
        def entry(i, j, simple=False):
            r, s = i//2, j//2
            g = int(r == s) if simple else gram[r][s]
            return sides[r]*g*sign(i)*int(sides[r] == sides[s] and i%2 != j%2)
        mixed = matrix(16, 16, lambda i, j:
                       (i+1)*(j+2)+((seed*i+j*j+3*i*j) % 29)
                       if sides[i//2] > sides[j//2] else 0)
        mixed = plus(mixed, transpose(mixed), -1)
        plain = pfaffian(plus(matrix(16, 16, entry), mixed))
        expected = pfaffian(mixed)
        exact = pfaffian(matrix(16, 16, lambda i, j: -entry(i, j)))
        wrong = pfaffian(matrix(16, 16, lambda i, j: -entry(i, j, True)))
        for labels in subsets(range(8)):
            t = tuple(k for l in labels for k in (2*l, 2*l+1))
            actual = unit = 0
            for selected in subsets(labels):
                # Include partial spin choices separately below. For this
                # loop the complete selected lines have even shuffle sign.
                a = tuple(k for l in selected for k in (2*l, 2*l+1))
                b0 = tuple(k for k in t if k not in a)
                unit += wrong(a)*plain(b0)
            # The true contact can contract distinct colors in the same root.
            for a in subsets(t):
                if len(a) % 2 or not exact(a):
                    continue
                b0 = tuple(k for k in t if k not in a)
                actual += sign(sum(i > j for i in a for j in b0))*exact(a)*plain(b0)
            check("full contact shuffle", actual == expected(t))
            charge = 2*sum(sides[l] for l in labels)
            if charge:
                check("Wick selection", actual == 0)
            if abs(charge) == 8:
                check("surplus-eight Wick", not actual)
                counts["unit contact detected"] += int(unit != 0)
            if actual and labels:
                counts["mixed Wick survives"] += 1
        for r in range(4):
            order = tuple(i+j*r for i in range(r) for j in range(2))
            changes = sum(i > j for i, j in combinations(order, 2))
            check("partner permutation", changes == comb(r, 2))


def occupations():
    # Spin-duplicated real plane W = A tensor 1_2. Positive Wilson-band
    # ranks are mimicked by complementary ranks 4 and 20 in 24 slots.
    # D here denotes the half-overlap on the 12 line labels.
    sites = tuple(range(12))
    plus_set = set(range(6))
    for seed in (1, 3):
        a = [[1+(i*seed+2*i*i) % 13, (i**3+seed*i+4) % 17] for i in sites]
        g = multiply(transpose(a), a)
        gdet = det(g)
        p = multiply(multiply(a, [[g[1][1], -g[0][1]], [-g[1][0], g[0][0]]]),
                     transpose(a))
        check("scaled projection", multiply(p, p) == [[gdet*x for x in r] for r in p])
        for dual in (False, True):
            proj = plus([[gdet*x for x in row] for row in identity(12)], p, -1) if dual else p
            d = matrix(12, 12, lambda i, j: proj[i][j] if i < 6
                       else int(i == j)*gdet-proj[i][j])
            # Paired order: Pf(CD) on the complement equals det(D_sub)
            # after the source orientation, including all original contacts.
            raw = {}
            for pair in combinations(sites, 2):
                filled = set(sites).difference(pair) if dual else set(pair)
                labels = tuple(sorted(plus_set.symmetric_difference(filled)))
                raw[labels] = minor(a, pair, (0, 1))**2
            check("zero vacuum", () not in raw and not det(d))
            zeta = [0]*(1 << 12)
            for labels, val in raw.items():
                zeta[sum(1 << l for l in labels)] = val
            for j in sites:
                for m in range(1 << 12):
                    if m & (1 << j):
                        zeta[m] += zeta[m ^ (1 << j)]
            for m, val in enumerate(zeta):
                subset = [i for i in sites if not (m >> i) & 1]
                check("Berezin complement", gdet*minor(d, subset, subset) ==
                      val*gdet**len(subset))
            # A common unimodular but nonorthogonal row map on both
            # chiralities. Compare every paired amplitude after substitution
            # with the displaced plane and with all individual minors.
            u = matrix(6, 6, lambda i, j: int(i == j) + int(i//3 == j//3 and i < j)
                       *(1+(seed+2*i+j) % 3))
            ui = transpose(inv(u))
            check("unit determinant", det(u) == 1 and all(q.denominator == 1 for row in ui for q in row))
            ui = [[int(q) for q in row] for row in ui]
            b = matrix(12, 12, lambda i, j: int(i//6 == j//6)*u[i%6][j%6])
            left, right = (u, ui) if dual else (ui, u)
            w = multiply(left, a[:6])+multiply(right, a[6:])
            total = Counter()
            for pair in combinations(sites, 2):
                filled = set(sites).difference(pair) if dual else set(pair)
                out = tuple(sorted(plus_set.symmetric_difference(filled)))
                val = minor(w, pair, (0, 1))**2
                # Complementary minor signs come from interlacing the two
                # spin sets. Use the complemented chirality, exchanged
                # when taking the complementary occupied plane.
                amp = 0
                for old in combinations(sites, 2):
                    occ = set(sites).difference(old) if dual else set(old)
                    inp = tuple(sorted(plus_set.symmetric_difference(occ)))
                    if len(inp) == len(out):
                        amp += minor(b, out, inp)*sign(sum(i for i in old if (i < 6) != dual)
                                + sum(i for i in pair if (i < 6) != dual))*minor(a, old, (0, 1))
                check("smeared paired amplitude", val == amp*amp)
                r = tuple(sum(i//3 == j for i in out) for j in range(4))
                check("both roots needed", r[0]+r[2] > 0 and r[1]+r[3] > 0 and
                      2*(r[0]+r[1]-r[2]-r[3]) == (-8 if dual else 8))
                total[r] += val
            duplicated = matrix(24, 4, lambda i, j: w[i//2][j//2]*int(i%2 == j%2))
            norm2 = sum(minor(duplicated, row, range(4))**2 for row in combinations(range(24), 4))
            check("charge norm", sum(total.values())**2 == norm2 > 0)
            check("Gram", norm2 == det(multiply(transpose(w), w))**2)
            counts["individual minors"] += comb(24, 4)
            counts["nonzero patterns"] += sum(x > 0 for x in total.values())


def sparse():
    # Coordinates O, R, E. The first o rows pivot on the O slots.
    # Both end ranks and interior ranks occur. No orthonormalization
    # is assumed. Use Gram inverses for orthogonal projections.
    n = 6
    for o, e, seed in product((1, 2), (1, 2), (1, 4)):
        for rank in range(o, n-e+1):
            w = matrix(n, rank, lambda i, j: int(i == j) if i < rank
                       else (2*i + j*j + seed*i*j) % 7 - 3)
            # W_0 is generated by columns o through rank-1.
            f = matrix(n, rank, lambda i, j: int(i == j) if j < o
                       else w[i][j] * int(i < n-e))
            wt, ft = transpose(w), transpose(f)
            gw, gf, mix = multiply(wt, w), multiply(ft, f), multiply(ft, w)
            check("sparse overlap", 0 < det(mix)**2 <= det(gw)*det(gf))
            pw = multiply(multiply(w, inv(gw)), wt)
            # Projection onto W along F-perp is (P_F|W)^(-1)P_F.
            oblique = multiply(multiply(w, inv(mix)), ft)
            diff = plus(oblique, pw, -1)
            t, ti = plus(identity(n), diff, -1), plus(identity(n), diff)
            check("triangular shear", multiply(t, ti) == identity(n))
            check("ket", multiply(t, w) == w)
            check("bra", multiply(ft, t) == multiply(ft, pw))
            check("complement", multiply(diff, diff) == [[0]*n for _ in range(n)])
            # The relative coefficient of every single creation-removal
            # pair is also the directional derivative of an overlap.
            for i, j in product(range(n), repeat=2):
                change = matrix(n, rank, lambda k, l: int(i == k)*w[j][l])
                ratio = Q(det(multiply(ft, plus(w, change))), det(mix))-1
                transformed = multiply(multiply(t, pw), ti)[j][i]
                check("relative two-letter coefficient", ratio == transformed == oblique[j][i])
            counts["nontrivial shears"] += int(any(any(row) for row in diff))


def seams():
    # Link phases are integers modulo n^2. The seam in the second
    # direction makes the plaquette exponent exactly +/-1 everywhere.
    for n in (4, 8, 32, 96):
        for direction in (-1, 1):
            def u(x, y):
                return -direction*y

            def v(x, y):
                return direction*n*x*int(y == n-1)

            for x, y in product(range(n), repeat=2):
                plaquette = u(x, y)+v((x+1) % n, y)-u(x, (y+1) % n)-v(x, y)
                check("flux including seams", (plaquette-direction) % (n*n) == 0)
                check("adjoint degrees", sum(z*z for z in (2*direction, 0, -2*direction)) == 8)
    for k in (3, 9):
        loads = Counter()
        for end in product(range(k), repeat=4):
            pos = [0]*4
            path = []
            for j in range(4):
                for _ in range(end[j]):
                    path.append((tuple(pos), j))
                    pos[j] += 1
            check("sparse corner path", tuple(pos) == end and len(path) < 4*k)
            for edge in path:
                loads[edge] += len(path)
        check("edge load", max(loads.values()) <= 4*k**5)


if __name__ == "__main__":
    contact_polynomial()
    occupations()
    sparse()
    seams()
    for key in ("unit contact detected", "mixed Wick survives", "nonzero patterns",
                "nontrivial shears"):
        check("controls", counts[key] > 0)
    print("PASS", dict(sorted(counts.items())))
