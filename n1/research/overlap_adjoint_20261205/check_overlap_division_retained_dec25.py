"""Finite retained-vector, forest, path and Fourier checks for Issue 305.

OpenAI Codex GPT-6 /root under Li Botao, 25 December 2026 UTC.
The two modular evaluations check polynomial identities, not positivity.
The rotation group is a finite test, not an integration rule for SU(2).
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
import runpy


counts = Counter()


def check(key, value):
    if not value:
        raise AssertionError((key, counts[key]))
    counts[key] += 1


def library():
    directory = Path(__file__).resolve().parent
    for name, digest in [
        ("check_overlap_occupied_words_dec24.py",
         "db2d9f37b83483faae53aab143c5d86ea804e2bc07a53989564c80551b3ef3ff"),
        ("check_overlap_division_square_dec24.py",
         "0143bc6a0d5e9acf648553272f8c7b98c554f57fc471cf5afeb16c8092258c8e")
    ]:
        path = directory/name
        check("pinned algebra", sha256(path.read_bytes()).hexdigest() == digest)
    return runpy.run_path(str(path))


def sublists(labels):
    for i in range(len(labels)+1):
        yield from combinations(labels, i)


def retained():
    lib = library()
    mod, unit, sides = (lib[k] for k in ("P", "unit", "sides"))
    stats = Counter()
    # Preserve every occupation of the three retained lines in both factors.
    # Two splits include a repeated row. One split contains a zero output row.
    for t in (0, 1, 4, 7):
        for rank in range(0, 9, 2):
            x, xb = (lib["single"](t, rank, w) for w in (unit, -unit))
            pair = lib["pairing"](t, rank)
            for output in ((1, 2, 4), (0, 3, 5), (2, 3, 6), (0, 1, 4)):
                origin = tuple(i for i in range(len(sides)) if i not in output)
                slots = tuple(product(output, (0, 1)))
                rest = tuple(sublists(slots))
                p = {}
                for labels in sublists(origin):
                    p[labels] = sum(pair(tuple(sorted(labels+d)))
                                    for d in sublists(output)) % mod
                    linear = 0
                    for d in sublists(output):
                        groups = labels+d
                        w = tuple(product(groups, (0, 1)))
                        linear += prod(sides[i] for i in groups)*x(w)
                    check("complete-line reading", p[labels] == linear % mod)
                    total = 0
                    for choices in product((0, 1), repeat=len(labels)):
                        a = tuple(zip(labels, choices, strict=True))
                        total += sum(x(a+b)*xb(a+b) for b in rest if len(a+b) <= 8)
                    right = sum(p[s]*p[tuple(i for i in labels if i not in s)]
                                for s in sublists(labels))
                    check("retained coefficient square", (total-right) % mod == 0)
                    if total % mod:
                        stats["nonzero"] += 1
                        stats["odd"] += len(labels) % 2
                        stats["overfull"] += int(len(output)+len(labels) > 4)
                        stats["rank change four"] += int(abs(rank-4) == 4)
                        stats["null vacuum"] += int(not x(()))
                        if labels:
                            stats["missing output"] += int((total-p[labels]*pair(())) % mod != 0)
    for key in ("nonzero", "odd", "overfull", "rank change four", "null vacuum", "missing output"):
        check("retained coverage", stats[key] > 0)
    print("retained coverage", dict(stats))


def act(a, i):
    return a[abs(i)-1]*(1 if i > 0 else -1)


def mul(a, b):
    return tuple(act(a, i) for i in b)


def rev(a):
    return tuple((a.index(i)+1) if i in a else -a.index(-i)-1 for i in range(1, 4))


def forest():
    group = []
    for p in permutations(range(1, 4)):
        s = (-1)**sum(i > j for i, j in combinations(p, 2))
        for signs in product((1, -1), repeat=3):
            if s*prod(signs) == 1:
                group.append(tuple(i*z for i, z in zip(p, signs, strict=True)))
    ident = (1, 2, 3)
    check("proper rotations", len(group) == 24 and ident in group)
    for a, b in product(group, repeat=2):
        check("adjoint group", mul(a, b) in group and mul(rev(a), a) == ident)
    # Leaves 0 and 1 map to 2, and 2 to root 3. Actual lower paths
    # can share a microscopic matrix. End rotations still act independently.
    a, b, c = group[7], group[11], group[19]
    check("order matters", mul(a, b) != mul(b, a))
    base = (mul(b, a), mul(c, a), b)
    for k in (0, 2, 3):
        hits = Counter()
        for rotations in product(group, repeat=k):
            r = rotations+(ident,)*(4-k)
            edges = tuple(mul(mul(r[j], base[i]), rev(r[i]))
                          for i, j in enumerate((2, 2, 3)))
            hits[edges[:k]] += 1
            check("unaveraged edges", edges[k:] == base[k:])
            # Common coarse edge cancels in simultaneous cross pairing.
            u = mul(edges[2], edges[0])
            v = mul(edges[2], edges[1])
            check("shared edge contraction", mul(rev(v), u) == mul(rev(edges[1]), edges[0]))
        check("joint independent edges", len(hits) == len(group)**k and set(hits.values()) == {1})
    for i, j, h, l in product(range(3), repeat=4):
        def entry(a, u, v):
            return int(a[v] == u+1)-int(a[v] == -u-1)
        check("two uses", sum(entry(a, i, j)*entry(a, h, l) for a in group)
              == 8*int(i == h and j == l))
    for m, n in product(range(25), repeat=2):
        h, l = 3**m, 3**n
        shared = sum(3**k for k in range(min(m, n)))
        check("birth", 2*shared == min(h, l)-1)
        check("fine plus noise", Q(1+shared, min(h, l))
              == (1+Q(1, min(h, l)))/2)

def paths():
    def route(root, point, kind, p):
        delta = tuple(x-y for x, y in zip(point, root, strict=True))
        u, v, w, t = delta
        if kind == "tree":
            moves = [(j, x//b % 3*b) for b in (81, 27, 9, 3, 1)
                     for j, x in enumerate(delta)]
        elif kind == "four":
            moves = list(enumerate(delta))
        else:
            moves = [(1, v), (2, w), (0, max(u-p, 0)), (3, max(t-p, 0)),
                     (0, min(u, p)), (3, min(t, p))]
        data = []
        z = list(root)
        for j, length in moves:
            for _ in range(length):
                data.append((tuple(z), j))
                z[j] += 1
        check("terminal", tuple(z) == point)
        return data

    origin = (0,)*4
    p = 7
    for corner in product((0, 81), repeat=4):
        for local in product((23, 34, 46, 57), repeat=4):
            point = tuple(a+b for a, b in zip(corner, local, strict=True))
            for kind, order in [("tree", ()), ("four", (0, 1, 2, 3)), ("six", (1, 2, 0, 3))]:
                large = route(origin, point, kind, p)
                small = route(corner, point, kind, p)
                if kind == "tree":
                    check("nested tree", large == route(origin, corner, kind, p)+small)
                else:
                    while small and large and small[-1] == large[-1]:
                        small.pop()
                        large.pop()
                    differing = [j for j in order if corner[j]]
                    if not differing or differing == [order[0]]:
                        check("fixed connector", not small and large == [
                            (tuple(l if i == order[0] else 0 for i in range(4)), order[0])
                            for l in range(corner[order[0]])])
                    else:
                        check("moving connector", all(j == differing[-1] for z, j in large[-81:])
                              and not set(large[-81:]).intersection(small))
    # Make B_0=3 (where p=31), on a larger cell.
    p = 31
    for end in product((101, 112, 127, 139), repeat=4):
        tree, four, six = [route(origin, end, name, p) for name in ("tree", "four", "six")]
        check("six private", len(set(six[-2*p:-p])-set(four)) == p)
        for path in (four, six):
            check("time private", not set(path[-p:-((p+1)//2)]).intersection(tree))


def frequencies():
    for d in range(2, 258):
        check("Casimir", 3*sum((d-1-2*k)**2 for k in range(d)) == d*(d*d-1))
        for n in range(1, 90):
            beta = n*n
            k = min(Q(d, beta), Q(1, n))
            gap = min(Q(d*d, beta), 1)
            check("telescope", k/gap == Q(1, min(d, n)))
    for target in range(1, 201):
        b = 32*(target+13)+1
        p = target+14
        check("frequencies", max(12-Q(b, 32), 12-2*p) < -target)
    for m, a in product(range(1, 100), range(1, 6)):
        check("gauge powers", (1+m+a)**2 <= (1+m)**2*(1+a)**2)


if __name__ == "__main__":
    retained()
    forest()
    paths()
    frequencies()
    print("PASS", sum(counts.values()), dict(counts))
