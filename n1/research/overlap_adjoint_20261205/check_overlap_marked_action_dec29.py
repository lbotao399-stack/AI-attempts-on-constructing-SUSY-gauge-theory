"""Exact finite checks of the marked variations for Issue 305.

The finite rotation group tests a conditional averaging identity. The
Laurent calculation uses the actual four oriented plaquettes. Neither
test verifies a bound uniform in the interacting lattice parameters.
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha1
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
import re
import runpy


HERE = Path(__file__).resolve().parent
COUNT = Counter()


def check(label, condition):
    if not condition:
        raise AssertionError(label)
    COUNT[label] += 1


def blob(path):
    b = path.read_bytes()
    return sha1(b"blob %d\0" % len(b) + b).hexdigest()


def sources():
    for name, n, expected in (
        ("action", 17, "40c9600e83c27cd5b4ae3c06609997c85d815ed0"),
        ("transport", 18, "7b07887228391c13993ede273bcf76d724252bdf"),
        ("clover", 17, "469c57e93bb9c063db6802c9ac06e4dbb7a154b1"),
    ):
        f = HERE / f"overlap_marked_{name}_dec29.md"
        check("proof", blob(f) == expected)
        pins = re.findall(r"\]\(([\w./-]+\.md)\)\s+\*\*([a-f0-9]{40})\*\*", f.read_text())
        check("input count", len(pins) == len(set(pins)) == n)
        for filename, digest in pins:
            check("input", blob(HERE / filename) == digest)
    for name, revision, digest in (
        ("individual_scope", "f79c4a622b62b55f03f20207e1eccaf26c5430c6",
         "0566b6cd3c74ec6981a2edb331ec0655a3f2fbe1"),
        ("marked_action", "154bbfe5b36468ff5b50bcac7fb98ecbde00cc2f",
         "84e8a1c883512587ab6d3eb159c7dbea0b12f75e"),
        ("marked_transport", "670363ab205d93560eb8c30523dc9b05111b2c63",
         "8260b586ccffb5a3d030f8a5e55727aaaec3348a"),
        ("marked_clover", "6f2d078b1ace32d80a4badba67e424df8d5d7ff0",
         "a3eb3bd1d5f8d88f8a457b7aadeb9907cf2be32f"),
    ):
        f = HERE / f"{name}_review_dec29.md"
        check("review", blob(f) == digest and revision in f.read_text())
        for link in re.findall(r"\]\(([\w./-]+\.(?:md|py|json))(?:#[^)]*)?\)", f.read_text()):
            check("review link", (HERE / link).is_file())


def algebra():
    f = HERE / "check_overlap_local_ward_dec28.py"
    check("exterior source", blob(f) == "bcca577c2b8c037aa8b67d5a5cada10fe7998168")
    alg = runpy.run_path(str(f))
    wedge, add, scale, subsets = (alg[k] for k in ("wedge", "add", "scale", "subsets"))

    def delete(i, poly):
        return {tuple(j for j in w if i != j): (-1)**w.index(i)*c
                for w, c in poly.items() if i in w}

    def skew(poly, i, j):
        return add(delete(i, delete(j, poly)), scale(-1, delete(j, delete(i, poly))))

    # Ordered monomials include overlapping supports. A zero product may
    # have nonzero split terms canceling each other after differentiation.
    even = [{w: 1} for w in subsets(tuple(range(5))) if len(w) % 2 == 0]
    for a, b in product(even, repeat=2):
        for i, j in combinations(range(5), 2):
            diff = add(skew(wedge(a, b), i, j), scale(-1, wedge(skew(a, i, j), b)))
            cross = add(wedge(delete(i, a), delete(j, b)),
                        scale(-1, wedge(delete(j, a), delete(i, b))))
            check("left deletions", diff == add(scale(2, cross), wedge(a, skew(b, i, j))))

    # Factored variation of an even polynomial with both single and joint
    # source terms. Check the removal of whole supports before division.
    e = [{(i,): 1} for i in range(8)]
    terms = [wedge(e[i], e[i+4]) for i in range(4)]
    one = {(): 1}
    total = add(one, *terms, *(scale(i+j+3, wedge(terms[i], terms[j]))
                              for i, j in combinations(range(4), 2)))

    def inv(p):
        s = add(one, scale(-1, p))
        return add(*(wedge(*([s]*i)) for i in range(5)))

    for marks in subsets(range(4)):
        rest = {w: c for w, c in total.items() if set(w).isdisjoint(marks)}
        u = wedge(inv(rest), total)
        check("source inverse", wedge(rest, u) == total)
        for i, j in combinations(range(4, 8), 2):
            factored = wedge(skew(total, i, j), inv(total))
            kept = {w: c for w, c in factored.items() if not set(w).isdisjoint(marks)}
            direct = add(skew(total, i, j), scale(-1, wedge(skew(rest, i, j), u)))
            check("whole support", direct == wedge(kept, total))

    # Signed triangular propagation, with two different relative jets.
    sets = [frozenset(s) for s in subsets(range(6)) if s]
    rows = {a: [(b, (-1)**(sum(b)+j*len(a))*(sum(a-b)+3+j))
                for b in sets if b < a for j in range(2)] for a in sets}
    for mark in sets:
        k, m, hit = {}, {}, {a: int(bool(a & mark)) for a in sets}
        for a in sets:
            base = (1+sum(a))**2
            k[a] = base+sum(w*k[b] for b, w in rows[a])
            m[a] = hit[a]*base + sum(w*(m[b]+(hit[a]-hit[b])*k[b]) for b, w in rows[a])
            check("earlier incidence", m[a] == hit[a]*k[a])
        all_hits = {b: sum((-1)**(len(l)+1)*hit[l] for l in sets if l <= b) for b in sets}
        for b in sets:
            check("all specified", all_hits[b] == int(b <= mark))
            check("exact set", sum((-1)**len(c-b)*all_hits[c] for c in sets if b <= c)
                  == int(mark == b))

    for p, r, z, q in product(range(-4, 5), range(-4, 5), (Q(5, 9), Q(4)), (Q(7, 6), Q(1))):
        beta, lam = p+r/q, r/(z*q)
        if beta:
            pure = (z*(p+lam*z)/beta, z*(r-lam*z*q)/beta)
            check("two normalized rows", pure == (z, 0) and
                  ((pure[0]-z)/q, (pure[1]+z*q)/q) == (0, z))


def tangents():
    axes = range(3)
    group = []
    for p in permutations(axes):
        det = (-1)**sum(p[i] > p[j] for i, j in combinations(axes, 2))
        for s in product((-1, 1), repeat=3):
            if prod(s) == det:
                group.append(tuple(s[i]*int(j == p[i]) for i in axes for j in axes))

    def mul(a, b):
        return tuple(sum(a[3*i+k]*b[3*k+j] for k in axes) for i in axes for j in axes)

    def tr(a):
        return tuple(a[3*j+i] for i in axes for j in axes)

    def neg(a):
        return tuple(-x for x in a)

    def avg_zero(readings):
        return all(sum(x) == 0 for x in zip(*readings))

    gen = (0, -1, 0, 1, 0, 0, 0, 0, 0)
    check("rotation group", len(set(group)) == 24)
    for u in group[::5]:
        for du in (mul(gen, u), mul(u, gen)):
            bins = {h: [] for h in group}
            for left, right in product(group, repeat=2):
                h = mul(mul(left, u), right)
                dh = mul(mul(left, du), right)
                di = neg(mul(mul(tr(h), dh), tr(h)))
                check("inverse slope", di == tr(dh))
                bins[h].append((dh, di))
            for h, pairs in bins.items():
                check("fixed total", len(pairs) == len(group))
                check("one varied occurrence", avg_zero([a for a, _ in pairs])
                      and avg_zero([b for _, b in pairs]))
                # Distinguish an unvaried inverse from a second tangent.
                check("repeated inverse", avg_zero([mul(mul(h, b), h) for _, b in pairs]))
                check("two tangents survive",
                      sum(sum(mul(a, b)[::4]) for a, b in pairs) == 2*len(group))


# Rational Laurent polynomials in four Fourier phases. In the separate
# comparison below we use a fifth coordinate for omega.
def add(*args):
    c = Counter()
    for a in args:
        c.update(a)
    return {k: v for k, v in c.items() if v}


def scale(q, a):
    return {k: q*v for k, v in a.items() if q*v}


def mul(*args):
    out = {(0,)*5: 1}
    for a in args:
        c = Counter()
        for i, x in out.items():
            for j, y in a.items():
                c[tuple(k+l for k, l in zip(i, j))] += x*y
        out = {k: v for k, v in c.items() if v}
    return out


def mon(i, power=1):
    return {tuple(power*int(j == i) for j in range(5)): 1}


def leaves():
    axes = range(4)
    one = mul()
    twice_i_sin = [add(mon(i), scale(-1, mon(i, -1))) for i in axes]
    cos_sq = [scale(Q(1, 4), add(scale(2, one), mon(i), mon(i, -1))) for i in axes]
    sin_sq = [scale(Q(-1, 4), mul(t, t)) for t in twice_i_sin]
    for rho, sigma in combinations(axes, 2):
        # Start each oriented boundary at the clover center.
        positive = [(rho, 1), (sigma, 1), (rho, -1), (sigma, -1)]
        row = {rho: {}, sigma: {}}
        for shift in range(4):
            x = one
            for mu, sign in positive[shift:]+positive[:shift]:
                y = mul(x, mon(mu, sign))
                row[mu] = add(row[mu], scale(Q(sign, 4), add(x, y)))
                x = y
            check("closed leaf", x == one)
        check("sigma endpoints", row[sigma] == mul(twice_i_sin[rho], cos_sq[sigma]))
        check("rho endpoints", row[rho] == scale(-1, mul(twice_i_sin[sigma], cos_sq[rho])))

        # The free inverse has -i sin, the contraction a minus and the
        # velocity a half. Reflect the selected numerator in each axis.
        def project(a):
            for i in axes:
                flipped = {w[:i]+(-w[i],)+w[i+1:]: c for w, c in a.items()}
                a = scale(Q(1, 2), add(a, flipped))
            return a

        result = {}
        for mu, slope in row.items():
            check("constant contact", not project(slope))
            for nu in axes:
                v = scale(Q(1, 4), project(mul(slope, twice_i_sin[nu])))
                if {mu, nu} != {rho, sigma}:
                    check("off plane", not v)
                else:
                    result = add(result, scale(1 if mu < nu else -1, v))
        target = add(mul(sin_sq[rho], cos_sq[sigma]), mul(sin_sq[sigma], cos_sq[rho]))
        check("Clifford order", result == target)

        u = [add(scale(2, one), scale(-1, mon(i)), scale(-1, mon(i, -1))) for i in axes]
        plane = mul(cos_sq[rho], cos_sq[sigma], add(u[rho], u[sigma]))
        check("lattice sine", plane == result)
        pair_sum = add(*(mul(u[i], u[j]) for i, j in combinations(axes, 2)))
        total = add(*u)
        k = add(scale(-1, one), scale(Q(1, 2), total))
        check("dispersion", add(mul(k, k), *sin_sq) == add(one, scale(Q(1, 2), pair_sum)))
        omega = mon(4)
        check("common denominator",
              add(scale(2, mul(plane, add(omega, k))), scale(-1, mul(plane, total)))
              == scale(2, mul(plane, add(omega, scale(-1, one)))))
        # Since 0 <= u <= 4, omega <= 7, omega + k <= 14,
        # and sum u <= 16. Integrating a Laurent polynomial extracts
        # its constant coefficient under the normalized zone measure.
        check("upper bounds", 1+6*4*4//2 == 7**2 and 7-1+16//2 == 14)
        check("lower margin", plane[(0,)*5]/Q(14) == Q(1, 28))
        check("strict deficit", mul(plane, pair_sum)[(0,)*5]/Q(16*14*8) == Q(9, 1792))
    f = HERE / "check_overlap_completed_curvature_dec28.py"
    check("spin source", blob(f) == "4638f988cdf488f9c546906f9bdb2be09c4d8444")
    runpy.run_path(str(f))["spin"]()


if __name__ == "__main__":
    sources()
    algebra()
    tangents()
    leaves()
    print("PASS", sum(COUNT.values()), dict(COUNT))
