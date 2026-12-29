#!/usr/bin/env python3
"""Exact tests for the cell comparison. No gauge ensemble is simulated."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha1
from itertools import combinations, product
from math import comb
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
CASES = Counter()


def check(ok, name):
    if not ok:
        raise AssertionError(name)
    CASES[name] += 1


def pins():
    local = {f"overlap_cell_{n}_dec29.md" for n in
             ("inverse", "moments", "sharp", "physical", "control")}
    paths = {"check_overlap_window_tight_dec29.py"}
    for name in local:
        body = (HERE / name).read_text()
        for url in re.findall(r"\]\(([^()\s]+\.md)(?:#[^)]*)?\)", body):
            if url not in local and not url.startswith("https://"):
                paths.add(url)
    manifest = {}
    for line in (HERE / "overlap_cell_inputs_dec29.txt").read_text().splitlines():
        digest, name = line.split(maxsplit=1)
        check(name not in manifest, "distinct pin")
        manifest[name] = digest
    check(set(manifest) == paths, "cited inputs")
    for name, digest in manifest.items():
        data = (HERE / name).read_bytes()
        check(sha1(b"blob %d\0" % len(data) + data).hexdigest() == digest, "blob")


def cube():
    # All Walsh modes of every product of pairs and singletons.
    for d in range(5):
        for k in range(1 << d):
            v = [(-1)**((x & k).bit_count()) for x in range(1 << d)]
            for x in range(1 << d):
                y = sum(v[x]-v[x ^ (1 << j)] for j in range(d))
                check(y == 2*k.bit_count()*v[x], "cell Laplacian")
            check((sum(v) == 0) == bool(k), "zero mean")
    check(2*F(3, 60)**2 < F(1, 10)**2, "transport")
    check((F(81, 100)-F(1, 2))/14 >= F(1, 50), "Wilson")
    check(F(3, 4)*(F(1, 50)-F(16, 64**2)) >= F(1, 100), "compression")


def kernel(t, m):
    # 1 + 2 sum_{j=1}^{m-1} (1-j/m) cos(2 j arcsin c), divided by m.
    prev, curr = F(1), 1-2*t
    total = F(m)
    for j in range(1, m):
        total += 2*(m-j)*curr
        prev, curr = curr, 2*(1-2*t)*curr-prev
    return total / m**2


def binomial(p, r):
    return sum(comb(2*r-1, j)*p**j*(1-p)**(2*r-1-j) for j in range(r, 2*r))


def filters():
    for m in (64, 65, 79, 128):
        for c in (F(0), F(1, 80*m), F(1, 8*m), F(1, m), F(4, m),
                  F(5, m), F(3, 5), F(1)):
            p = kernel(c*c, m)
            check(0 <= p <= 1 and 1-p <= 2*m*m*c*c and p*m*m*c*c <= 1,
                  "polynomial phase")
            for r in (1, 2, 3, 4, 9):
                g = binomial(p, r)
                check(g + binomial(1-p, r) == 1, "complement")
                check(0 <= g <= 1 and (1-g) <= 8*m*c, "removed row")
                if 8*m*c <= 1:
                    check(1-g <= F(1, 4)**r, "bottom")
                if m*c >= 4:
                    check(g <= F(1, 4)**r, "top")
    for den in (1, 2, 13, 113, 1024):
        t = F(1, den)
        for n in (1, 2, 3, 9, 17):
            check(sum(t*(1-t)**i for i in range(n)) == 1-(1-t)**n,
                  "high inverse polynomial")


def diag(ds):
    return tuple(tuple(d*F(i == j) for j in range(len(ds))) for i, d in enumerate(ds))


def compress(g, q):
    eye = unit(len(q))
    s = add(eye, g, -1)
    u = mul(inv(add(eye, mul(mul(q, g), q), -1)), q)
    t = add(g, mul(mul(g, u), s), -1)
    check(mul(mul(u, s), q) == q, "compressed inverse")
    check(not norm2(mul(t, q)), "only cell means")
    check(add(eye, t, -1) == mul(add(eye, mul(g, u)), s), "ordered residual")
    return t


def matrices():
    # Two parity cells, a non-diagonal selection of the eliminated directions
    # in the height frame. The 3:4 rotation keeps at least 16/25 in the tail.
    for r in (1, 2, 5, 17):
        eps = F(1, 4**r)
        for a, b in ((F(3, 5), F(4, 5)), (F(5, 13), F(12, 13)), (0, 1)):
            x = ((a, F(0), b, F(0)), (F(0), a, F(0), b))
            q = mul(transpose(x), x)
            check(mul(q, q) == q, "projection")
            for bottom in ((1, 1-eps), (1-eps, 1-eps), (1, 1)):
                g = diag([*bottom, eps, 0])
                t = compress(g, q)
                for row in unit(4)+rand(6, 4):
                    out = mul((row,), t)
                    check(norm2(out) <= 101**2*norm2(mul((row,), g)), "size")
                    check(sum((row[i]-out[0][i])**2 for i in (0, 1)) <=
                          101**2*eps**2*norm2((row,)), "whole low interval")
                    for i in range(2):
                        if bottom[i] == 1:
                            check(row[i] == out[0][i], "kernel preserved")


def ranked_words():
    # Bordered Pfaffians with two signs, ties, exact zero and opposite
    # compulsory lines. We use two spin copies for each list of heights.
    def pf(a):
        @lru_cache(None)
        def rec(ids):
            if not ids:
                return F(1)
            if len(ids) % 2:
                return F(0)
            return sum((-1)**(i+1)*a[ids[0]][ids[i]]*rec(ids[1:i]+ids[i+1:])
                       for i in range(1, len(ids)))
        return rec(tuple(range(len(a))))

    def word(rows):
        k = len(rows)
        a = [[F(0)]*(k+len(ker)) for _ in range(k+len(ker))]
        for i, j in combinations(range(k), 2):
            u, v = rows[i], rows[j]
            a[i][j] = sum(weights[tags[l]]*(u[l]*v[half+l]-v[l]*u[half+l])
                          for l in range(half))
            a[j][i] = -a[i][j]
        for i, row in enumerate(rows):
            for j, z in enumerate(ker, k):
                a[i][j], a[j][i] = row[z], -row[z]
        return pf(a)

    for heights in ((1, 2, 3, 4), (1, 1, 3, 3), (0, 1, 3, 4), (0, 0, 3, 4)):
        tags = heights*2
        half = len(tags)
        dim = 2*half
        ker = [i for i, c in enumerate(tags*2) if c == 0]
        weights = (F(0), F(12), F(15), F(3, 4), F(4, 3))
        angles = {h: F(1)-F(h, 4096) if h <= 2 else F(1, 4096) for h in tags}
        q = mul(transpose(((F(3, 5), 0, F(4, 5), 0),
                          (0, F(3, 5), 0, F(4, 5)))),
                ((F(3, 5), 0, F(4, 5), 0), (0, F(3, 5), 0, F(4, 5))))
        t = compress(diag([angles[h] for h in heights]), q)
        block = tuple(tuple(t[i % 4][j % 4] if i//4 == j//4 else F(0)
                            for j in range(dim)) for i in range(dim))
        # The bottom atom is mapped to the means. The remaining arguments
        # stay original. No test reconstructs separate low Wick matchings.
        rows = [tuple(F(i//half == j % 2)*v
                      for i, v in enumerate(rand(1, dim)[0])) for j in range(8)]
        changed = mul(rows, block)
        for i in ker:
            check(all(x[i] == y[i] for x, y in zip(rows, changed)), "zero in word")
        def mask(row, h):
            return tuple(x if c == h else F(0) for x, c in zip(row, tags*2))
        active = sorted(set(heights))
        low = [h for h in active if h <= 2]
        for length in (2, 4, 6, 8):
            observed = []
            for c, d in product(low, active):
                x = mask(rows[0], c)
                y = mask(rows[1], d)
                u = mask(changed[0], c)
                v = mask(changed[1], d) if d in low else y
                rest = rows[2:length]
                diff = word([x, y]+rest)-word([u, v]+rest)
                first = tuple(s-t for s, t in zip(x, u))
                second = tuple(s-t for s, t in zip(y, v))
                check(diff == word([first, y]+rest)+word([u, second]+rest),
                      "whole word telescope")
                observed.append(diff)
            a = sum(abs(v) for v in observed)
            check(abs(sum(observed)) <= a, "joint coarsening")
            for j in range(len(observed)):
                check(abs(sum(observed[:j]))+abs(sum(observed[j:])) <= a,
                      "partition variation")
        # Laplace identity on the remaining uncut ket.
        for i in ker:
            for size in (2, 4, 6):
                f, rest = rows[0], rows[1:1+size]
                check(f[i]*word(rest) == sum((-1)**j * y[i] *
                      word([f]+rest[:j]+rest[j+1:]) for j, y in enumerate(rest)),
                      "compulsory Laplace")
                if f[i]*word(rest):
                    CASES["nonzero Laplace"] += 1


def oblique():
    # Packet 121, dimensionless s and s/2. The localized vector p is
    # one coordinate of a 16-site cell. g is the unit constant of another.
    # The 3 coordinates are g, p, and the sum of the other 15 coordinates.
    # Coordinates of a column (u,v,w) are constant w at those 15 sites.
    # Row coefficients are dual, so the third component is a SUM.
    q = ((F(0), F(0), F(0)), (F(0), F(15, 16), F(-15, 16)),
         (F(0), F(-1, 16), F(1, 16)))
    v1 = ((F(1), F(1), F(0)),)
    v2 = ((F(1), F(-1), F(0)),)
    proj = [scale(F(1, 2), mul(transpose(x), x)) for x in (v1, v2)]
    check(mul(q, q) == q, "oblique cell")
    for s in (2, 10, 1000, 10**6, 10**12):
        # A = 3s/2. Retained and two test rows all have height
        # coordinates (1,1). The divided vacuum component of the
        # off-diagonal term is A*s*(s/2)/s^2 times the relative change.
        a = F(3*s, 2)
        old = a*F(s, 2)*s*F(1, s**2)*F(1, s)
        check(old == F(3, 4), "sampled obstruction")
        for exponent in (3, 4, 6):
            eps = F(1, 16*s**exponent)
            g = add(scale(1-eps, proj[0]), scale(1-2*eps, proj[1]))
            t = compress(g, q)
            row = t[0]
            d1 = 1-row[0]-row[1]
            d2 = 1-row[0]+row[1]
            check(max(abs(d1), abs(d2)) <= 202*eps, "oblique reconstruction")
            check(abs(a*F(1, 2)*(1-(1-d1)*(1-d2))) <= 305*s*eps,
                  "six-slot off diagonal")
    # A full low space containing a discarded vector violates the cell
    # floor. Such a compression must not be inverted by the algorithm.
    try:
        compress(unit(3), q)
    except StopIteration:
        check(True, "singular negative control")
    else:
        raise AssertionError("missing singular rejection")


if __name__ == "__main__":
    pins()
    helpers = runpy.run_path(str(HERE / "check_overlap_window_tight_dec29.py"))
    unit, mul, scale, add, inv, transpose, norm2, rand = (
        helpers[key] for key in ("unit", "mul", "scale", "add", "inv",
                                  "transpose", "norm2", "rand"))
    cube()
    filters()
    matrices()
    ranked_words()
    check(CASES["nonzero Laplace"] > 0, "nonvacuous kernel test")
    oblique()
    print("PASS", sum(CASES.values()), dict(CASES))
