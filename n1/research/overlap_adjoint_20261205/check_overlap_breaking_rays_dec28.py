"""Exact finite controls for the signed-path reduction. No analytic certification."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import reduce
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path
from random import Random
import hashlib
import re

ROOT = Path(__file__).resolve().parent
INPUT = "59a83ec706e6ebdb779475e105e82b3679de1201"
NOTES = {
    "rotation": "c81b702ec127c166124c8b09445f9807ffc71e57",
    "layers": "77801b597d00225f884e3fefb325d12a82e7ef5b",
    "graph": "ff60536f019acea0e09020f47f0f534009ff0869",
    "contacts": "f49dbe7b9e69e638c3c9f44890d7ba02c853df76",
}
COUNTS = Counter()
RNG = Random(202612280943)
I = range(3)


def check(label, condition):
    if not condition:
        raise AssertionError(label)
    COUNTS[label] += 1


def sources():
    def blob(p):
        b = p.read_bytes()
        return hashlib.sha1(b"blob %d\0" % len(b) + b).hexdigest()

    pinned = set()
    for key, value in NOTES.items():
        file = ROOT / f"overlap_breaking_rays_{key}_dec28.md"
        check("article blob", blob(file) == value)
        s = file.read_text(encoding="utf-8")
        check("article input", INPUT in s and "693327be07b624cd7c98344da10f6c6bab533fbb" in s)
        check("author", s.rstrip().endswith("Signed by OpenAI Codex GPT-6 /root under Li Botao."))
        check("displays", s.splitlines().count("$$") % 2 == 0)
        for link in re.findall(r"\]\(([\w./-]+\.md)\)", s):
            check("relative link", (ROOT / link).is_file())
        for link, pin in re.findall(r"\]\(([\w./-]+\.md)\)\s+\*\*([0-9a-f]{40})\*\*", s):
            check("source body", blob(ROOT / link) == pin)
            pinned.add(link)
    print(len(NOTES), "new notes,", len(pinned), "distinct dependencies")


def sign(p):
    return (-1) ** sum(p[i] > p[j] for i, j in combinations(I, 2))


# The 24 proper signed permutation rotations in the adjoint color frame.
O = [tuple(tuple(int(j == p[i]) * s[i] for j in I) for i in I)
     for p in permutations(I) for s in product((-1, 1), repeat=3)
     if sign(p) * s[0] * s[1] * s[2] == 1]
ID = tuple(tuple(int(i == j) for j in I) for i in I)


def transpose(r):
    return tuple(zip(*r))


def mul(a, b):
    return tuple(tuple(sum(a[i][l] * b[l][j] for l in I) for j in I) for i in I)


def bracket(x, y):
    return tuple(x[t + (i+1) % 3] * y[t + (i+2) % 3]
                 - x[t + (i+2) % 3] * y[t + (i+1) % 3]
                 for t in range(0, len(x), 3) for i in I)


def rank_closure(signs, conjugators):
    # Exact integer elimination. The bracket is a common nonzero
    # scalar multiple of the Lie bracket in the source frame.
    basis = {}
    pending = []
    for e in range(len(signs[0])):
        for j in I:
            pending.append(tuple(row[e] * conjugators[i][e][h][j]
                                 for i, row in enumerate(signs) for h in I))
    while pending:
        v = pending.pop()
        for r, w in sorted(basis.items()):
            if v[r]:
                v = tuple(w[r] * z - v[r] * a for z, a in zip(v, w))
        if not any(v):
            continue
        pivot = next(i for i, z in enumerate(v) if z)
        m = reduce(gcd, v)
        v = tuple(z // m for z in v)
        pending.extend(bracket(v, w) for w in basis.values())
        basis[pivot] = v
        if len(basis) == 3 * len(signs):
            break
    return len(basis)


def rotations():
    check("proper signed permutations", len(set(O)) == 24)
    for r in O:
        check("inverse", mul(r, transpose(r)) == ID)
        for i, j in product(I, repeat=2):
            x, y = ID[i], ID[j]
            check("adjoint bracket", bracket(r[i], r[j]) ==
                  tuple(sum(bracket(x, y)[k] * r[k][n] for k in I) for n in I))
    for i, j, k, l in product(I, repeat=4):
        check("common orientation second moment",
              3 * sum(r[i][j] * r[k][l] for r in O) == len(O) * (i == k) * (j == l))
        check("opposite traversal second moment",
              3 * sum(r[i][j] * r[l][k] for r in O) == len(O) * (i == l) * (j == k))
    check("diagonal pairing survives", sum(r[0][0]**2 for r in O) == 8)
    check("independent pairing vanishes", sum(r[0][0]*t[0][0] for r in O for t in O) == 0)
    for n in (1, 2, 3):
        rows = [p for p in product((-1, 0, 1), repeat=n) if any(p)]
        for k in range(1, 4):
            for selected in combinations(rows, k):
                for twisted in (False, True):
                    h = [[RNG.choice(O) if twisted else ID for _ in range(n)] for _ in selected]
                    check("full signed Lie projection", rank_closure(selected, h) == 3*k)
    # Two controls where forgetting orientation would give the wrong dimension.
    check("identical derivative rows", rank_closure([(1,), (1,)], [[ID], [ID]]) == 3)
    check("opposite derivative rows", rank_closure([(1,), (-1,)], [[ID], [ID]]) == 6)
    # Identity (2) of Graph at degree one in the finite rotation group.
    f = {g: RNG.randrange(-23, 30) for g in O}
    coeff = {g: sum((1 + 3 * sum(g[i][j] * h[i][j] for i in I for j in I))
                    * f[h] for h in O) for g in O}
    for u in O:
        v = RNG.choice(O)
        for inv in (False, True):
            residual = {}
            for g in O:
                w = mul(mul(u, transpose(g) if inv else g), v)
                residual[g] = 24 * f[w] - coeff[w]
            check("translated constant", sum(residual.values()) == 0)
            for i, j in product(I, repeat=2):
                check("translated projection", sum(z*g[i][j] for g, z in residual.items()) == 0)


def ray(x, z, ticks):
    p = x
    out = []
    for n in range(1, ticks + 1):
        goal = tuple((2*((ticks-n)*a+n*b)+ticks)//(2*ticks) for a, b in zip(x, z))
        for j in range(4):
            while p[j] != goal[j]:
                q = list(p)
                q[j] += 1 if goal[j] > p[j] else -1
                q = tuple(q)
                out.append((p, q))
                p = q
    return tuple(out)


def undirected(edge):
    return tuple(sorted(edge))


def reverse(path):
    return tuple((b, a) for a, b in reversed(path))


def incidence(paths):
    table = defaultdict(lambda: [0] * len(paths))
    for i, path in enumerate(paths):
        for edge in path:
            key = undirected(edge)
            check("no repeated edge in a monotone path", not table[key][i])
            table[key][i] = 1 if key == edge else -1
    return {e: tuple(v) for e, v in table.items()}


def layer(edge, d):
    return edge[0][d] + edge[1][d]


def intervals(word, limit):
    # Toy threshold for checking the combinatorial statement only.
    if not word:
        return []
    if len(word) == 1:
        return [(False, word)]
    target = frozenset().union(*(value for _, value in word))
    seen, start, stops = set(), 0, []
    for i, (_, value) in enumerate(word):
        seen.update(value)
        if seen == target:
            stops.append(i)
            seen.clear()
            if len(stops) >= limit:
                return [(True, word)]
    result = []
    for i in stops + [len(word)]:
        part = word[start:i]
        check("strict alphabet decrease", frozenset().union(*(s for _, s in part)) < target)
        result.extend(intervals(part, limit))
        if i < len(word):
            result.append((False, [word[i]]))
        start = i + 1
    return result

def decompose(paths, protected, d=0):
    if not any(paths) or d == 3:
        return paths
    flip = [bool(p) and p[0][0][d] > p[-1][1][d] for p in paths]
    paths = [reverse(p) if b else p for p, b in zip(paths, flip)]
    marks = set()
    for line in protected:
        if not line:
            continue
        marks.update([2*line[0][0][d], 2*line[-1][1][d]])
        for path in paths:
            overlap = [e for e in path if undirected(e) in line]
            if overlap:
                marks.update([2*overlap[0][0][d], 2*overlap[-1][1][d]])
    busy = set().union(*protected)
    out = [() for p in paths]

    def one(subpaths, single):
        if single % 2:
            check("one axial step", all(len(p) <= 1 for p in subpaths))
            return subpaths
        child = [tuple(e for e in line if layer(e, d) == single) for line in protected]
        return decompose(subpaths, child, d+1)

    def append(chunk):
        for i, p in enumerate(chunk):
            out[i] += p

    def gap(left, right):
        parts = [tuple(e for e in p if left < layer(e, d) < right) for p in paths]
        kept = []
        for p in parts:
            if any(undirected(e) in busy for e in p):
                check("entire protected gap", all(undirected(e) in busy for e in p))
                check("straight protected gap", all(a[d]+1 == b[d] for a, b in p))
                kept.append(p)
            else:
                kept.append(())
        append(kept)
        active = [() if h else p for p, h in zip(parts, kept)]
        patterns = defaultdict(set)
        for edge, v in incidence(active).items():
            patterns[layer(edge, d)].add(v)
        for replace, entries in intervals(sorted(patterns.items()), 3):
            keys = {j for j, _ in entries}
            chunk = [tuple(e for e in p if layer(e, d) in keys) for p in active]
            if replace:
                table = incidence(chunk)
                rows = list(zip(*table.values()))
                for i, j in combinations(range(len(paths)), 2):
                    check("same rows give same path", (rows[i] == rows[j]) == (chunk[i] == chunk[j]))
                check("no protected selection", busy.isdisjoint(table))
                # Three full consecutive pattern sets must induce the same partition.
                all_patterns = set(table.values())
                seen = set()
                first = entries[0][0]
                n = 0
                for step, ss in entries:
                    seen.update(ss)
                    if seen == all_patterns:
                        cut = [tuple(e for e in p if first <= layer(e, d) <= step) for p in chunk]
                        for i, j in combinations(range(len(paths)), 2):
                            check("class stability", (cut[i] == cut[j]) == (chunk[i] == chunk[j]))
                        first = step+1
                        n += 1
                        seen.clear()
                check("repeated full intervals", n >= 3)
                append(chunk)
            else:
                check("singleton", len(keys) == 1)
                append(one(chunk, next(iter(keys))))

    left = -10**6
    for single in sorted(marks):
        gap(left, single)
        append(one([tuple(e for e in p if layer(e, d) == single) for p in paths], single))
        left = single
    gap(left, 10**6)
    check("all factors, in order", out == paths)
    return [reverse(p) if b else p for p, b in zip(out, flip)]


def geometry():
    zero = (0, 0, 0, 0)
    for n in range(1, 9):
        for letters in product((1, 2, 3), repeat=n):
            word = [(i, {v}) for i, v in enumerate(letters)]
            blocks = intervals(word, 3)
            check("ordered partition", [v for _, part in blocks for v in part] == word)
            check("part count", len(blocks) <= 8**(len(set(letters))+1))
    for k in range(240):
        end = lambda: tuple(RNG.randrange(-9, 10) for _ in range(4))
        p = ray(zero, end(), 5)
        paths = [p, reverse(p), ray(zero, end(), 7), ray(end(), end(), 6), ()]
        if k % 2:
            paths[2] = p
        chosen = list(p[::5]) if k % 3 else []
        lines = []
        for a, b in chosen:
            j = next(i for i in range(4) if a[i] != b[i])
            lo = a[:j]+(a[j]-3,)+a[j+1:]
            hi = a[:j]+(a[j]+4,)+a[j+1:]
            lines.append(tuple(map(undirected, ray(lo, hi, 1))))
        check("reversal restoration", decompose(paths, lines) == paths)


def powers():
    check("layer selection budget", 4+1+1+Q(1,128) < 9)
    check("three transverse coordinates", 3*(1-Q(1,4)) == Q(9,4))
    check("square summability", 2+(-4+Q(9,4))/2 == Q(9,8))
    check("deleted vertex", Q(1,2)-Q(1,4)/2 == Q(3,8))
    check("strict margin", Q(3,8) > Q(1,4))
    for s in range(2, 601):
        check("cycles", Q(s,2)-Q(s-1,4) == Q(s+1,4) > Q(1,4))
    for h in range(1, 91):
        for m in range(1, 151):
            check("minimum at the endpoint", min(h**4, m)**2 <= h**4 * m)


if __name__ == "__main__":
    sources()
    rotations()
    geometry()
    powers()
    for name, value in sorted(COUNTS.items()):
        print(name, value)
    print("PASS", sum(COUNTS.values()), "exact checks in", len(COUNTS), "groups")
    print("Finite identities and sample geometries only. No uniform analytic or physical certification.")
