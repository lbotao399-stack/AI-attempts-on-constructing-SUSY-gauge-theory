#!/usr/bin/env python3
"""Exact finite regressions for the critical window. No continuum input is tested."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha1
from itertools import combinations, product
from pathlib import Path
from random import Random
import re

HERE = Path(__file__).resolve().parent
CASES = Counter()
RNG = Random(20261229)


def check(ok, name):
    if not ok:
        raise AssertionError(name)
    CASES[name] += 1


def pins():
    paths = set()
    local = {f"overlap_window_{n}_dec29.md" for n in
             ("square", "rotation", "mass_unit", "carry", "tight", "spectator")}
    for name in local:
        body = (HERE / name).read_text()
        for url in re.findall(r"\]\(([^()\s]+\.md)\)", body):
            if url not in local and not url.startswith("https://"):
                paths.add(url)
    expected = {}
    for line in (HERE / "overlap_window_tight_inputs_dec29.txt").read_text().splitlines():
        digest, path = line.split(maxsplit=1)
        check(path not in expected, "unique pins")
        expected[path] = digest
    check(set(expected) == paths and len(paths) == 50, "reference set")
    for path, digest in expected.items():
        data = (HERE / path).read_bytes()
        check(sha1(b"blob %d\0" % len(data) + data).hexdigest() == digest, "source blobs")


def transpose(a):
    return tuple(zip(*a))


def dot(x, y):
    return sum(i*j for i, j in zip(x, y, strict=True))


def mul(a, b):
    cols = transpose(b)
    return tuple(tuple(dot(row, col) for col in cols) for row in a)


def scale(t, a):
    return tuple(tuple(t*x for x in row) for row in a)


def add(a, b, t=1):
    return tuple(tuple(x+t*y for x, y in zip(u, v, strict=True))
                 for u, v in zip(a, b, strict=True))


def unit(n):
    return tuple(tuple(Q(i == j) for j in range(n)) for i in range(n))


def inv(a):
    n = len(a)
    u = [list(x+y) for x, y in zip(a, unit(n), strict=True)]
    for j in range(n):
        k = next(i for i in range(j, n) if u[i][j])
        u[j], u[k] = u[k], u[j]
        u[j] = [x/u[j][j] for x in u[j]]
        for i in range(n):
            if i != j:
                u[i] = [x-u[i][j]*y for x, y in zip(u[i], u[j], strict=True)]
    return tuple(tuple(row[n:]) for row in u)


def rand(m, n):
    return tuple(tuple(Q(RNG.randint(-5, 5), RNG.randint(1, 5))
                       for _ in range(n)) for _ in range(m))


def norm2(a):
    return sum(dot(v, v) for v in a)


def tr(a):
    return sum(row[i] for i, row in enumerate(a))


def skew(n):
    a = rand(n, n)
    return add(a, transpose(a), -1)


def cayley(w):
    u = unit(len(w))
    return mul(inv(add(u, w, Q(-1, 2))), add(u, w, Q(1, 2)))


def jets():
    # Normalized four-child column with two real components per site.
    j = scale(Q(1, 2), unit(2)*4)
    for _ in range(32):
        raw = rand(8, 2)
        delta = add(raw, mul(j, mul(transpose(j), raw)), -1)
        a = mul(delta, transpose(j))
        w = add(a, transpose(a), -1)
        check(mul(w, j) == delta and not norm2(mul(transpose(j), delta)), "tangent")
        c = cayley(w)
        check(mul(transpose(c), c) == unit(8), "isometry")
        # Cayley(z W) J = J + z delta + z^2 W delta / 2 mod z^3.
        v2 = scale(Q(1, 2), mul(w, delta))
        check(norm2(delta)+2*tr(mul(transpose(j), v2)) == 0, "second order")
        trial, quadratic = rand(8, 2), rand(8, 2)
        direct = norm2(add(trial, delta, -1))
        total = norm2(trial)+2*tr(mul(transpose(j), quadratic))
        cross = tr(mul(transpose(delta), trial))+tr(mul(transpose(j), add(quadratic, v2)))
        check(total-2*cross == direct, "pole square")
        k = skew(8)
        d = inv(add(unit(8), k))
        check(add(d, transpose(d)) == scale(2, mul(transpose(d), d)), "half overlap")
        m = Q(9)
        mass = mul(transpose(k), k)
        # Test the exact divided difference at nonzero mass on the same k.
        mu = Q(1, 7)
        resolvent = inv(add(unit(8), k, mu/m))
        shifted = mul(resolvent, k)
        check(add(shifted, k, -1) == scale(mu/m, mul(resolvent, mass)), "mass sign")
        s = rand(2, 8)
        t = scale(Q(1, 3), transpose(mul(c, j)))
        p = Q(2, 7)
        jp = ((Q(0), p/2), (-p/2, Q(0)))
        f = scale(Q(1, 3), mul(k, mul(transpose(s), jp)))
        v = scale(3, transpose(t))
        rhs = 1+p*p/(8*m)*tr(mul(s, mul(mass, transpose(s))))
        rhs -= tr(mul(t, mul(k, mul(transpose(s), jp))))
        check(norm2(add(f, v, -1))/2 == rhs, "finite trace")
    # Right division of two charged columns. Neither scalarization nor a
    # simultaneous eigenbasis is used across a change of ratio.
    for i in range(1, 19):
        factors = [((Q(1), Q(i, 41)), (Q(0), Q(1))),
                   ((Q(1), Q(0)), (Q(1, i+4), Q(1))),
                   ((Q(1), Q(-1, 29)), (Q(1, 13), Q(1)))]
        lengths, weights = [3, 9, 27], [1, 2, 3, 5]
        prod = left = unit(2)
        spacing = Q(1, 11)
        step = spacing
        for j, (lam, length) in enumerate(zip(factors, lengths, strict=True)):
            ms = scale(Q(weights[j]**2, length**3*weights[j+1]**2), lam)
            prod = mul(prod, lam)
            left = mul(inv(ms), left)
            step /= length
        physical = scale(step**4*weights[0]**2/(weights[-1]**2*spacing**3), left)
        check(physical == scale(step, inv(prod)), "ordered mass")
        check(physical != scale(step, inv(mul(factors[2], mul(factors[1], factors[0])))),
              "order sensitivity")


def subsets(n):
    return tuple(a for k in range(n+1) for a in combinations(range(n), k))


def exterior():
    # Rational heights 3/5 and 5/13 give 4/3 and 12/5. Each line has a
    # partner. Append compulsory kernel columns by an augmented Pfaffian.
    for heights, kp, km in [((3, 3, 5), 0, 0), ((3, 5), 1, 1),
                             ((3,), 2, 0), ((5,), 0, 2), ((), 1, 1)]:
        weights = {3: Q(4, 3), 5: Q(12, 5)}
        values = {3: Q(3, 5), 5: Q(5, 13)}
        n = 2*len(heights)
        off = n+2*kp
        dim = off+n+2*km
        kernel = list(range(n, off))+list(range(off+n, dim))
        tags = [t for h in heights for t in (h, h)]
        tags = tags+[0]*(2*kp)+tags+[0]*(2*km)
        for _ in range(2):
            # Four retained rows, a discrepancy on either sign and all probes.
            base = []
            for start, stop in ((0, off), (off, dim)):
                r = rand(1, stop-start)[0]
                partner = tuple((-1 if i % 2 == 0 else 1)*r[i ^ 1] for i in range(len(r)))
                for a in (r, partner):
                    base.append((Q(0),)*start+a+(Q(0),)*(dim-stop))
            for side in (0, 1):
                f = tuple(z if int(i >= off) == side else Q(0)
                          for i, z in enumerate(rand(1, dim)[0]))
                rows = base+[f]+list(unit(dim))

                def pairing(x, y, height=None):
                    return sum(weights[tags[k]]*(x[k]*y[off+k]-x[off+k]*y[k])
                               for k in range(n) if height is None or tags[k] == height)

                np = len(rows)
                form = [[Q(0)]*(np+len(kernel)) for _ in range(np+len(kernel))]
                for i, j in combinations(range(np), 2):
                    form[i][j] = pairing(rows[i], rows[j])
                for i, row in enumerate(rows):
                    for j, index in enumerate(kernel):
                        form[i][np+j] = row[index]
                for i, j in combinations(range(len(form)), 2):
                    form[j][i] = -form[i][j]

                @lru_cache(None)
                def pf(indices):
                    if not indices:
                        return Q(1)
                    if len(indices) % 2:
                        return Q(0)
                    return sum((-1)**(i+1)*form[indices[0]][indices[i]]*
                               pf(indices[1:i]+indices[i+1:])
                               for i in range(1, len(indices)))

                def word(ids):
                    return pf(ids+tuple(range(np, len(form))))

                output = subsets(4)
                p2 = sum(word(r)**2 for r in output)
                f2 = sum(word((4,)+r)**2 for r in output)
                for lam, q in product((1, 7, 43), (Q(1, 11), Q(2, 5))):
                    rho = {t: min(Q(1), values[t]/(lam*q)) for t in set(heights)}
                    rho[0] = Q(0)
                    direct = remainder = probed = rowcost = Q(0)
                    for idx, tag in enumerate(tags):
                        y = 5+idx
                        price = rho[tag]**2
                        if not price:
                            continue
                        rowcost += price*sum(form[i][y]**2 for i in range(4))
                        direct += price*form[4][y]**2
                        wedge = Q(0)
                        for r in output:
                            cross = sum((-1)**i*form[j][y]*word(r[:i]+r[i+1:]+(4,))
                                        for i, j in enumerate(r))
                            full = word(r+(4, y))
                            check(full == form[4][y]*word(r)+cross, "exterior expansion")
                            probed += price*full**2
                            wedge += cross**2
                        remainder += price*wedge
                    check(remainder <= rowcost*f2, "wedge norm")
                    check(p2*direct <= 2*(probed+remainder), "common draw")
                    check(q*q*lam**2*direct <= dot(f, f), "weighted row")
                    for g in base:
                        absolute = sum(rho[t]*abs(pairing(f, g, t)) for t in set(heights))
                        check(absolute**2 <= direct*dot(g, g), "all heights")
                # Independent labels are inserted into a full ordered word,
                # with the zero atom left on the compulsory top. Compare
                # multilinear projection with signed transport and removal.
                slots = tuple(sorted(set(tags)))

                @lru_cache(None)
                def projected(ids, marks):
                    if not marks:
                        return word(ids)
                    (pos, height), *rest = marks
                    return sum(rows[ids[pos]][i] *
                               projected(ids[:pos]+(5+i,)+ids[pos+1:], tuple(rest))
                               for i, t in enumerate(tags)
                               if t == height and rows[ids[pos]][i])

                for r in output:
                    for height in set(heights):
                        ids = (4,)+r
                        moved = sum((1 if (row >= 2) != side else -1) *
                                    projected(ids, ((p, height),))
                                    for p, row in enumerate(r, 1))
                        check(projected(ids, ((0, height),)) == moved, "signed count")
                    for spectator in range(4):
                        ids = (4, spectator)+r
                        total = Q(0)
                        for c, d in product(slots, repeat=2):
                            literal = projected(ids, ((0, c), (1, d)))
                            total += literal
                            if c:
                                first = int(c == d)*pairing(f, rows[spectator], c)*word(r)
                                hits = sum((-1)**(i+1)*pairing(f, rows[row], c) *
                                           projected((spectator,)+r[:i]+r[i+1:], ((0, d),))
                                           for i, row in enumerate(r))
                                check(literal == first+hits, "independent heights")
                        check(total == word(ids), "zero atom and ties")
                projected.cache_clear()
                pf.cache_clear()


def estimates():
    theta = Q(1, 256)
    prices = {"i": 0, "m": -1+theta, "im": -1+4*theta,
              "ii": 3*theta, "iim": -1+8*theta}
    splits = {"im": [("i", "m")], "ii": [("i", "i")],
              "iim": [("i", "im"), ("ii", "m"), ("i", "i", "m")]}
    for name, options in splits.items():
        for parts in options:
            check(theta+sum(prices[key] for key in parts) <= prices[name], "partition powers")
        exponent = Q(1, 32)-(name != "im")+prices[name]+Q(3, 4)
        check(exponent < 0, "homogeneous power")
    for z, lam in product((1, 2, 5, 18), (1, 3, 11, 175)):
        levels = [1]
        for ratio in (3, 3, 9, 9, 27, 27, 81, 243, 729, 729):
            levels.append(levels[-1]*ratio)
        threshold = (2*z*lam)**4
        for last in range(len(levels)):
            k = next((j for j in range(last+1) if levels[j] >= threshold), last)
            check(levels[k] <= 3*threshold**2, "overshoot")
            check(k == last or levels[k] >= threshold, "absorption")
    check(4+2*Q(7, 8)-128*Q(1, 8) <= -10, "stencil power")
    check(2*Q(3, 4)*Q(7, 8) > Q(5, 4) > 1, "summable loss")
    for m, eta in product(range(2, 33), (Q(1, 997), Q(1, 3), Q(17, 18))):
        lam = min(eta/2, Q(1, 4))
        eps = lam/(16*m)
        for pairs in range(m//2, m):
            check(m*eps+lam <= min(eta, Q(1, 2)) and
                  2*m*eps-lam/4 <= -lam/8 and
                  -pairs+m*eps+lam <= -(m//2)+eta, "spectator interpolation")


if __name__ == "__main__":
    pins()
    jets()
    exterior()
    estimates()
    print("PASS", sum(CASES.values()), dict(CASES))
