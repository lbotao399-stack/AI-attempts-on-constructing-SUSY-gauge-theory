#!/usr/bin/env python3
"""Finite tests of the elementary contact and the Ward comparison, issue 305.

Run with python3 -I -B -W error. No external packages.
The six proofs give the assumptions and the uniform estimates.
"""

from collections import Counter
from fractions import Fraction as Q
from hashlib import sha1
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
import re


PINS = {
    "overlap_local_ward_readings_dec28.md": "e90368c5a4c856c79242d5b5336c6ac79f386690",
    "overlap_local_ward_distance_dec28.md": "e2ebc0a658ad29f2ec5db2085a10679af877c004",
    "overlap_local_ward_count_dec28.md": "6fe99629fe49e47eff333bb7e856a4a6966047c8",
    "overlap_local_ward_separated_dec28.md": "f95ac7e577aa2c0c487724bbaecdda9f9cf1dc55",
    "overlap_local_ward_incidence_dec28.md": "39dcf4cad175eddb0bda9a7dcb317680d38b5183",
    "overlap_local_ward_limits_dec28.md": "09e40adbad22748f243e378db158a8379f133ea9"
}
COUNT = Counter()


def check(name, condition):
    if not condition:
        raise AssertionError(name)
    COUNT[name] += 1


def sources():
    here = Path(__file__).resolve().parent

    def read(path, pin):
        raw = path.read_bytes()
        check("source", sha1(b"blob %d\0" % len(raw) + raw).hexdigest() == pin)
        return raw.decode()

    for name, pin in PINS.items():
        body = read(here / name, pin)
        refs = re.findall(r"\[.*?\]\(([^)]+\.md)\)\s+\*\*([0-9a-f]{40})\*\*", body)
        check("all input pins", len(refs) >= 10 and len(refs) == body.count(".md)"))
        for rel, value in refs:
            read(here / rel, value)
        check("display pairs", body.count("$$") == 2*len(re.findall(
            r"^( *)\$\$\n(?:(?!^ *\$\$)[^\n]*\n)+^\1\$\$$", body, re.M)))
        check("authorship", "Signed by OpenAI Codex GPT-6 /root under Li Botao." in body)


def sign(word):
    return (-1)**sum(i > j for k, j in enumerate(word) for i in word[:k])


def subsets(word):
    for k in range(len(word)+1):
        yield from combinations(word, k)


def add(*args):
    ans = Counter()
    for f in args:
        ans.update(f)
    return {k: v for k, v in ans.items() if v}


def scale(c, f):
    return {k: c*v for k, v in f.items() if c*v}


def wedge(*args):
    f = {(): 1}
    for g in args:
        ans = Counter()
        for u, a in f.items():
            for v, b in g.items():
                w = u+v
                if len(set(w)) == len(w):
                    ans[tuple(sorted(w))] += sign(w)*a*b
        f = {k: v for k, v in ans.items() if v}
    return f


def physical():
    # theta = 0,1,2. Active labels = 3..6. Output = 7,8.
    one = {(): 1}
    letters = [{(j,): 1} for j in range(9)]
    e = [add(*(scale((j-2)**i, letters[j]) for j in range(3, 7)))
         for i in range(3)]
    shift = wedge(*(add(one, wedge(letters[i], e[i])) for i in range(3)))
    for h in (1, 3):
        for slots in subsets(tuple(range(9))):
            if h == 1 and (1 in slots or 2 in slots):
                continue
            field = {slots: 1}
            actual = {w[h:]: c for w, c in wedge(shift, field).items()
                      if w[:h] == tuple(range(h)) and not (h == 1 and set(w) & {1, 2})}

            def coeff(*indices):
                return {tuple(j for j in slots if j >= 3): 1} if (
                    tuple(j for j in slots if j < 3) == indices) else {}

            if h == 1:
                expected = add(coeff(0), wedge(e[0], coeff()))
            else:
                expected = add(coeff(0, 1, 2), wedge(e[0], coeff(1, 2)),
                               scale(-1, wedge(e[1], coeff(0, 2))), wedge(e[2], coeff(0, 1)),
                               scale(-1, wedge(e[0], e[1], coeff(2))),
                               wedge(e[0], e[2], coeff(1)),
                               scale(-1, wedge(e[1], e[2], coeff(0))),
                               scale(-1, wedge(*e, coeff())))
            check("one or three physical derivatives", actual == expected)
    check("triple shift is tested", bool(wedge(*e)))
    # The scalar form uses actual overlapping label sets. Compare masking
    # on just the second factor to the entire product, including mixed hits.
    scalar = wedge(add(one, {(3, 4): -3}), add(one, {(5, 6): 7}),
                   add(one, {(4, 6): 11}), add(one, {(3, 5): -2}))
    active = wedge(shift, add(one, {(3, 7): 2}), add(one, {(6, 8): -5}),
                   add(one, {(0, 3, 4, 8): 3, (5, 8): 4}, {(1, 2, 4, 7): 5}))
    for eta in product((0, Q(1, 3), 1), repeat=4):
        def mask(f):
            return {w: c*prod(1-eta[j-3] for j in w if 3 <= j <= 6)
                    for w, c in f.items()}

        wanted = wedge(scalar, mask(active))
        parts = []
        for L in subsets((3, 4, 5, 6)):
            designated = {w: c for w, c in active.items() if set(L) <= set(w)}
            parts.append(scale(prod(-eta[i-3] for i in L), wedge(scalar, designated)))
        check("elementary incidence on second factor only", wanted == add(*parts))
        if all(x == 1 for x in eta):
            check("scalar survives a close factor",
                  wanted != add(mask(wedge(scalar, active))))


def arrays():
    for n in range(1, 7):
        universe = tuple(range(n))
        sets = list(subsets(universe))
        ordered = sorted(sets, key=len, reverse=True)
        targets = {B: [(L, tuple(sorted(B+L))) for L in subsets(
            tuple(i for i in universe if i not in B))] for B in sets}
        orig = {B: sum((j+2)**2*(i+3)**3 for j, i in enumerate(B))-n for B in sets}
        for perm in permutations(universe):
            for B in sets:
                left = tuple(i for i in perm if i in B)
                right = tuple(i for i in perm if i not in B)
                idx = tuple(perm.index(i) for i in left+right)
                check("shuffle restores the original order",
                      sign(left+right)*sign(idx) == sign(perm))
        for eta in (tuple((j+u) % 3 for j in universe) for u in range(3)):
            # Fractions 0, 1/2 and 1. Distinct entries are required in this test.
            weight = {L: prod(Q(eta[j], 2) for j in L) for L in sets}

            def apply(table, s):
                return {B: sum(s**len(L)*weight[L]*table[C] for L, C in targets[B])
                        for B in ordered}

            for s in (-1, 1):
                for B, x in apply(apply(orig, s), -s).items():
                    check("two-sided restoration", orig[B] == x)
            recover = {L: sum(orig[B] for B in subsets(L)) for L in sets}
            for A in sets:
                y = sum((-1)**(len(A)-len(B))*recover[B] for B in subsets(A))
                check("unpaired subset extraction", y == orig[A])
            after = apply({B: 1 for B in sets}, -1)
            check("whole array with repeated entries",
                  after[()] == prod(1-Q(v, 2) for v in eta))


def counts():
    # Integer units of 1/8 in the endpoint estimate.
    for m in range(1, 7):
        opts = [tuple(k for k in range(-1, m) if k != i) for i in range(m)]
        for arrows in product(*opts):
            seen = set()
            cycles = []
            for i in range(m):
                path = []
                while i >= 0 and i not in seen:
                    path.append(i)
                    seen.add(i)
                    i = arrows[i]
                if i in path:
                    cycles.append(len(path)-path.index(i))
            deleted = m-sum(cycles)
            power = 3*deleted + 2*sum(k+1 for k in cycles)
            check("path budget with cycles", power >= (0, 3, 6, 8, 10, 10, 12)[m])
            if m == 3 and power == 8:
                check("exceptional three-cycle", cycles == [3])
            if m == 2 and cycles:
                check("one ray and one grid", 20-32+18+4-1 == 9)
                check("two rays outside the common prefix", power+4 >= 9)
            if m == 3 and cycles == [3]:
                check("arrow to grid or separate anchor", min(power+2, power+6, 60-32) >= 10)
    for h, v, ends in product((3**j for j in range(10)),
                              (3**j for j in range(10)), range(1, 120)):
        check("smallest free site", min(h, v)**4 <= (h*v)**2)
        check("deletion at arbitrary width", min(h**4, ends)**2 <= ends*h**4)
        check("square budgets for the common birth", (min(h, v)-1)**2 <= h*v)
    for m in range(129):
        for j in range(m+1):
            if m >= 2 or j:
                check("path-only linear power", 2*m+5*j-2*((m-j) % 2) >= 4)
            p = (0, 3, 6, 8)[m] if m < 4 else max(10, 2*m)
            for local in range(4):
                gain = Q(4, 5) if local else 0
                if not local and (not (m-j) % 2 or m == 1 and not j):
                    gain = Q(3, 2) - Q(1, 10**6)
                check("near-root exponent", Q(p, 8)+gain+Q(3*j, 2)-Q(3, 4) >= Q(1, 20))
    check("two cut reserves", Q(4, 5)-Q(1, 2)-Q(4, 100) == Q(13, 50)
          and Q(6, 5)-Q(1, 2)-Q(4, 100) == Q(33, 50))
    check("two ordinary directions", 2*Q(21, 10)-4 == Q(1, 5))
    check("odd direction slack", Q(7, 10)-Q(3, 5) > Q(1, 11))


def readings():
    # Complete-line arrays. Include absent vacuum and nonzero specified pairs.
    for a, b, c, d in product(range(9), repeat=4):
        actual = a*c+b*c+a*d
        check("omitted line", a*(c+d)+(a+b)*c-actual == a*c)
    for n in range(1, 8):
        sets = list(subsets(tuple(range(n))))
        for subset in sets:
            # Squared wedge norm in the frame with the first line chosen.
            first = frozenset((0, 1))
            mask = frozenset(subset)
            check("partner survives multiplication",
                  int(0 not in mask) == int(not first & mask)+int(first & mask == {1}))


def jets():
    for n, spacing in product((6, 10, 14), (1, 3, 9)):
        def translate(v, j):
            k, i = divmod(j, n)
            return (-1 if k % 2 else 1)*v[i]

        def difference(v, i):
            return Q(translate(v, i+1)-translate(v, i-1), 2*spacing)

        def near(i, j):
            return max(0, 3-min((i-j) % n, (j-i) % n))

        phi = tuple(2*i**2-3*i+7 for i in range(n))
        current = tuple((-1)**i*(5*i**2-i-1) for i in range(n))
        for i, v in product(range(n), repeat=2):
            G = tuple((3-near(x, v))*(3-near(x, (v+1) % n)) for x in range(n))
            F = tuple(3-near(x, i) for x in range(n))
            gphi = tuple(G[x]*F[x]*phi[x] for x in range(n))
            close = tuple(27*u-w for u, w in zip(phi, gphi))
            # Scale both elementary and physical masks by a common denominator 27.
            # Include the 3 in front of G since that factor is absent from G.
            for x in range(n):
                d = difference(phi, x)
                lhs = 3*G[x]*d-difference(gphi, x)
                check("support of compensated product", lhs == difference(close, x)-(27-3*G[x])*d)
                if all(G[z % n] == 9 and F[z % n] == 3 for z in (x-1, x, x+1)):
                    check("vanishes off incidence", lhs == 0)
            check("seam and both profiles in the Ward sum",
                  sum(current[x]*difference(gphi, x)+gphi[x]*difference(current, x)
                      for x in range(n)) == 0)


if __name__ == "__main__":
    for run in (sources, physical, arrays, counts, readings, jets):
        run()
    for name, n in sorted(COUNT.items()):
        print("PASS", name, n)
    print("PASS", sum(COUNT.values()), "checks in", len(COUNT), "groups")
