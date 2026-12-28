#!/usr/bin/env python3
"""Issue 305. Exact finite checks of the joint current prescription.

Use python3 -I -B -W error. The optional --frozen argument also checks
the two external research references after fetching PR 1105 at 08109838.
The cutoff estimates use the proofs, not these finite samples.
"""

import argparse
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha1
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from pathlib import Path
import re
import subprocess

PINS = {
    "probes": "489d482a536ee97083e6ef81aaf548cd6744b97e",
    "averages": "19418ac368518e453f997f8a0937614a54ba0354",
    "sites": "34ebae9a8c9042c1402926c2be9c16d449e5fcca",
    "curvature": "4c3c8af31f9a9cb92cc69ed726e386abb620a015",
    "ordered": "a2106e98cc36c0c0179f8c95f14cdcdd39bf1bb8",
}
EXTERNAL = "0810983859ac1fa74809c9d54b8213dfa763704e"
COUNT = Counter()


def check(label, condition):
    if not condition:
        raise AssertionError(label)
    COUNT[label] += 1


def sources(frozen):
    here = Path(__file__).resolve().parent

    def pin(raw, target):
        check("source blob", sha1(b"blob %d\0" % len(raw) + raw).hexdigest() == target)

    outside = 0
    for name, target in PINS.items():
        raw = (here / f"overlap_joint_currents_{name}_dec28.md").read_bytes()
        pin(raw, target)
        body = raw.decode()
        refs = re.findall(r"\]\(([^)\s]+\.md)\)\s+\*\*([0-9a-f]{40})\*\*", body)
        check("every markdown input", len(refs) >= 10 and len(refs) == body.count(".md)"))
        check("display pairs", len(re.findall(r"(?m)^ *\$\$ *$", body)) == body.count("$$")
              and body.count("$$") % 2 == 0)
        for path, digest in refs:
            if path.startswith("https://"):
                outside += 1
                suffix = path.split(f"/blob/{EXTERNAL}/")[1]
                check("frozen review", suffix.startswith(
                    "n1/research/overlap_adjoint_20261205/e16_enlarged_family_20261228/"))
                if frozen:
                    pin(subprocess.check_output(["git", "show", EXTERNAL + ":" + suffix],
                                                cwd=here), digest)
            else:
                pin((here / path).read_bytes(), digest)
    check("external sources", outside == 2)


def subsets(word):
    for n in range(len(word) + 1):
        yield from combinations(word, n)


def sign(word):
    return (-1)**sum(i > j for k, j in enumerate(word) for i in word[:k])


def exponents():
    # Test the two factors of Probes (7) independently, including k > 2 lambda.
    lam = 3 - Q(1, 10**9)
    for k, j in product(range(1, 30), range(81)):
        w = Q(j, 80)
        check("probe forcing", lam*w + (1-w)*Q(k, 2) >= Q(1, 2))
    check("incorrect exponent at large k", lam < Q(7, 2))
    check("short average", Q(4, 3)-Q(2, 5) == Q(14, 15) < 1)
    check("ordinary scalar", 4-1-2*(Q(21, 10)-Q(1, 2)) == -Q(1, 5))
    for j in range(81):
        u = Q(j, 80)
        check("leaf deletion", Q(1, 2)+2*u-min(4*u, Q(1, 4)) >= Q(3, 8))
        if u >= Q(3, 4):
            check("site strip", min(u-Q(1, 4), Q(1, 4), u) >= Q(1, 4))
            check("direct deletion", 2*u-Q(1, 4) >= Q(5, 4))
    # 0 tree or extra direct, 1 Y, 2 ordinary, 3 ray.
    for b in range(2, 9):
        for vertices in product(range(4), repeat=b):
            p = sum(v >= 2 for v in vertices)
            if p:
                # The free site at the smallest side consumes two inverse squares.
                check("mixed cycle", 2*p-vertices.count(3) >= p)
            elif b >= 3:
                check("large cycle", 3*(b-2) >= 3)
            elif vertices == (0, 0):
                check("seam loss", 1-Q(3, 2)*(b-1) <= -Q(1, 2))
            else:
                check("paired exception", 1 in vertices)


def geometry():
    # All ternary paths in two coordinates, with the same digit order.
    # The earlier time segment is tested even when the paired sites differ.
    for side in (27, 81):
        B = 9
        for x, t in product(range(side), repeat=2):
            X = T = 0
            times = []
            place = side // 3
            while place:
                X += x // place % 3 * place
                end = T + t // place % 3 * place
                times.extend((X, y) for y in range(T, end))
                T = end
                place //= 3
            check("digits", (X, T) == (x, t))
            for dx, dt in product(range(-2, 3), repeat=2):
                u = x + dx - 3
                if (t+dt < 4*B or u % B == 0):
                    continue
                check("spare interval", all(r != u or y < t+dt-4*B or y >= t+dt-3*B
                                            for r, y in times))
    # Check the nonperiodic alternative and count the boundary strips.
    n, margin = 9, 1
    samples = [(x, y) for x in range(n) for y in range(n)]
    cycles = 0
    for v, w in combinations(samples, 2):
        for h, k in product((3, 9), repeat=2):
            def meets(z, end, width):
                start = tuple(i-i % width for i in end)
                return [shift for shift in product((-n, 0, n), repeat=2)
                        if all(lo-margin <= p+d <= hi+margin
                               for lo, p, d, hi in zip(start, z, shift, end))]
            choices = (meets(v, w, k), meets(w, v, h))
            for shift1, shift2 in product(*choices):
                if any(shift1+shift2):
                    cycles += 1
                    check("seam witness", all(not d or min(z, n-1-z) < margin
                          for z, d in zip(v+w, shift1+shift2)))
                else:
                    check("same lift", max(abs(i-j) for i, j in zip(v,w)) <= margin)
    check("nonempty seam test", cycles > 0)


def masks():
    # One factor per unpaired column, with coincident slots allowed.
    for n in range(1, 5):
        for row in product((Q(0), Q(1, 3), Q(2, 3), Q(1)), repeat=n):
            for cols in subsets(tuple(range(n))):
                g = prod(1-row[j] for j in cols)
                selected = sum((-1)**len(J)*prod(row[j] for j in J) for J in subsets(cols))
                check("one slot", selected == g)
                check("two repeated slots", selected**2 == g*g)
                vals = {J: 1+sum(3**j for j in J) for J in subsets(cols)}

                def shift(data, direction):
                    return {J: sum(prod(direction*row[i] for i in L) *
                                   data[tuple(sorted(J+L))]
                                   for L in subsets(tuple(i for i in cols if i not in J)))
                            for J in data}
                check("designated insertion inverse", shift(shift(vals, -1), 1) == vals)
    # Verify the support after two subset sums by keeping their monomials separate.
    for n in range(1, 6):
        word = tuple(range(n))
        for J, K in product(subsets(word), repeat=2):
            incident = set(J+K)
            # Keep one choice per shared close factor, not one per label.
            for event in ((), word[:2], word[-1:]):
                touched = incident.union(event)
                coeff = sum((-1)**len(A) for A in subsets(word) if not touched.intersection(A))
                check("all positions incident", coeff == int(touched == set(word)))
    check("losing shared incidence changes answer",
          1-(1-Q(2, 3))*(1-Q(1, 3)) != Q(2, 3)+Q(1, 3))


def rotations():
    # A finite second-moment design, with a shared right factor and two prefixes.
    group = [(p, s) for p in permutations(range(3))
             for s in product((-1, 1), repeat=3) if sign(p)*prod(s) == 1]
    check("adjoint design", len(group) == 24)

    def act(g, x):
        p, s = g
        return tuple(s[i]*x[p[i]] for i in range(3))

    x, y = (2, -3, 5), (-7, -11, 13)
    dot = sum(a*b for a, b in zip(x, y))
    for g, h in product(group, repeat=2):
        pairs = [(act(g, act(k, x)), act(h, act(k, y))) for k in group]
        for i, j in product(range(3), repeat=2):
            connector = int(g[0][i] == h[0][j])*g[1][i]*h[1][j]
            check("shared connector", sum(u[i]*v[j] for u, v in pairs) == 8*dot*connector)
    check("independent rotations lose the entry",
          dot and sum(act(g, x)[0]*act(h, y)[0] for g, h in product(group, repeat=2)) == 0)


# Test the odd exterior signs in fixed physical order and the even Y labels
# in the same algebra. Odd bits 0,2,4 are currents and 1,3,5 equations.
# Labels 6,7,8 are even. The inverse is applied on all sublists at once.
def shuffle(i, j, odd):
    return (-1)**sum((j & odd & ((1 << k)-1)).bit_count()
                     for k in range(odd.bit_length()) if i & odd & (1 << k))


def contact():
    all_odd = 63
    def mul(a, b):
        z = Counter()
        for i, u in a.items():
            for j, v in b.items():
                if not i & j:
                    z[i | j] += shuffle(i, j, all_odd)*u*v
        return {k: v for k, v in z.items() if v}

    def exponential(L):
        power, result = {0: 1}, Counter({0: 1})
        for degree in range(1, 5):
            power = mul(power, L)
            for k, a in power.items():
                result[k] += Q(a, factorial(degree))
        check("triple nilpotence", not power)
        return {k: v for k, v in result.items() if v}

    L = {}
    for i, j, k in product(range(0, 6, 2), range(1, 6, 2), range(6, 9)):
        L[2**i+2**j+2**k] = sign((i, j))*(2**(i+j)+3**(k-j)+i*k+j)
    fwd = exponential(L)
    inv = exponential({k: -v for k, v in L.items()})
    check("nonzero third order", fwd.get(511, 0) != 0)
    check("exponential inverse", mul(inv, fwd) == {0: 1})
    check("odd source sign", shuffle(2, 1, all_odd) == -1)
    check("wrong sign survives", mul(fwd, fwd) != {0: 1})
    old = {i: (i+1)**3 + 2*(-1)**i for i in range(512)}
    new = mul(fwd, old)
    check("proper complement", mul(inv, new) == old)
    for S in range(512):
        def restrict(a):
            return {k: v for k, v in a.items() if k | S == S}
        check("restriction", mul(restrict(fwd), restrict(old)) == restrict(new))
    # An angle of 2 pi on an unrotated contact is sensitive to the charge
    # of the incoming label; the comparison has the same phase.
    for k in range(-12, 13, 4):
        for charge in (-1, 1):
            check("transported phase", (k-k+charge) % 4 == charge % 4 != 0)


# Divergence-free examples on Laurent polynomials times an exterior algebra.
# Integrate by taking the constant Laurent coefficient and top fermion degree.
# Each entry is (frequency, word), with the variation markers on the left.
def add(*args):
    c = Counter()
    for a in args:
        c.update(a)
    return {k: v for k, v in c.items() if v}


def scale(a, n):
    return {k: v*n for k, v in a.items() if v*n}


def times(a, b):
    z = Counter()
    for (n, i), u in a.items():
        for (m, j), v in b.items():
            if not i & j:
                z[n+m, i | j] += shuffle(i, j, 255)*u*v
    return {k: v for k, v in z.items() if v}


def odd_derivative(a, j):
    bit = 2**j
    return {(n, i-bit): v * (-1)**((i & (bit-1)).bit_count())
            for (n, i), v in a.items() if i & bit}


def D(i, a):
    v = {(0, 2**i): 1}
    dtheta = odd_derivative(a, i+4)
    shifted = times({(1, 0): i+1, (-1, 0): -1}, dtheta)
    rotated = times({(0, 2**(4+(i+1) % 4)): i+2},
                    {k: n*t for k, t in a.items() for n in (k[0],)})
    return times(v, add(shifted, rotated))


def current(i):
    return times({(0, 2**i): 1},
                 {(n, 2**(4+j)): (j+1)**i + (j == i) + n*(i-2)
                  for j in range(4) for n in (-1, 0, 1)})


def ward():
    one = {(0, 0): 1}
    letters = [current(i) for i in range(4)]
    density = {(n, j*16): 2+j*j + n**3 for j in range(16) for n in range(-4, 5)}

    def integrate(a):
        return sum(v for (n, j), v in a.items() if n == 0 and j & 240 == 240)

    def evaluate(seq, u, F, mode):
        if not seq:
            return integrate(times(u, F))
        j, rest = seq[0], seq[1:]
        W = add(times(letters[j], F), scale(D(j, F), -1))
        value = evaluate(rest, u, W, mode)
        if mode != "velocity":
            value -= evaluate(rest, D(j, u), F, mode)
        if mode != "contact":
            for k, i in enumerate(rest):
                value -= evaluate(rest[:k]+rest[k+1:], times(u, D(j, letters[i])), F, mode)
        return value

    errors = Counter()
    for n in range(1, 5):
        for seq in permutations(range(4), n):
            raw = density
            for i in seq:
                raw = times(letters[i], raw)
            target = integrate(raw)
            check("ordered transpose", evaluate(seq, one, density, "") == target)
            for mode in ("contact", "velocity"):
                errors[mode] += evaluate(seq, one, density, mode) != target
    for mode in ("contact", "velocity"):
        check("omitted " + mode + " detected", errors[mode] > 0)
    for x, y, p, q, r in product(range(-2, 3), repeat=5):
        check("difference on mask", p*(x-y) == q*x-r*y - ((q-p)*x-(r-p)*y))
    # On x^m, 0 <= x <= 1, the averaging representation gives
    # the sharp cubic constant, and all the higher Taylor terms.
    for m, x, a in product(range(1, 11), (Q(1, 5), Q(1, 2)), (Q(1, 20), Q(1, 7))):
        derivative = m*x**(m-1)
        central = ((x+a)**m - (x-a)**m)/(2*a)
        series = sum(comb(m, j)*x**(m-j)*a**(j-1) for j in range(1, m+1, 2))
        bound = a*a*m*(m-1)*(m-2)*(x+a)**max(0, m-3)/6
        check("symmetric profile moments", central == series and abs(central-derivative) <= bound)
        if m == 3:
            check("sharp cubic", central-derivative == bound > 0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--frozen", action="store_true")
    sources(parser.parse_args().frozen)
    exponents()
    geometry()
    masks()
    rotations()
    contact()
    ward()
    for name, count in sorted(COUNT.items()):
        print("PASS", name, count)
    print("PASS", sum(COUNT.values()), "checks in", len(COUNT), "groups")
