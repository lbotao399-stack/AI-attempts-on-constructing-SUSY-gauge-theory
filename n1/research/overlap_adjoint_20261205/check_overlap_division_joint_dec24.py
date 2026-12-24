"""Exact finite checks for the zero-mass physical ratios of Issue 305.

OpenAI Codex GPT-6 /root under Li Botao, 24 December 2026 UTC.
These finite algebraic and counting tests do not verify a uniform limit.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import prod

counts = Counter()


def check(name, ok):
    if not ok:
        raise AssertionError((name, counts[name]))
    counts[name] += 1


def sign(n):
    return 1-2*(n % 2)


def dot(u, v):
    return sum(x*y for x, y in zip(u, v, strict=True))


def cov(u, v):
    # J on a plus line and -J on a minus line, C inverse.
    return u[0]*v[1]-u[1]*v[0]-u[2]*v[3]+u[3]*v[2]


def colsum(v, start):
    return tuple(map(sum, zip(*v[start:], strict=True)))


def matmul(u, a):
    return tuple(dot(u, w) for w in zip(*a, strict=True))


def pf(a):
    @lru_cache(None)
    def at(ix):
        if not ix:
            return 1
        if len(ix) % 2:
            return 0
        i = ix[0]
        return sum(sign(k+1)*a[i][ix[k]]*at(ix[1:k]+ix[k+1:])
                   for k in range(1, len(ix)) if a[i][ix[k]])
    return at


def subsets(v):
    for k in range(0, len(v)+1):
        yield from combinations(v, k)


def parity(v):
    return sign(sum(i > j for i, j in combinations(v, 2)))


def det(v):
    return sum(parity(p)*prod(row[i] for row, i in zip(v, p, strict=True))
               for p in permutations(range(len(v))))


def endpoints():
    # One principal-angle block. Its local Pf(C) is -1.
    for t in (0, Q(1, 3), Q(2, 3), 1, Q(4, 3)):
        c, s = Q(1-t*t, 1+t*t), Q(2*t, 1+t*t)
        d = ((c*c, 0, c*s, 0), (0, c*c, 0, c*s),
             (-c*s, 0, c*c, 0), (0, -c*s, 0, c*c))
        yield d, {(): c*c, (0, 3): c*s, (1, 2): -c*s, (0, 1, 2, 3): -s*s}
    for v in ((1, 0), (0, 1)):
        yield tuple(tuple(int(i == j)*v[i//2] for j in range(4))
                    for i in range(4)), {(0, 1) if v[0] == 0 else (2, 3): sign(v[0])}


def polynomials():
    labels = tuple(range(8))
    fields = tuple(range(8, 12))
    widths = (1, 3, 9, 27)
    fine_c = ((0, -1, 0, 0), (1, 0, 0, 0),
              (0, 0, 0, 1), (0, 0, -1, 0))
    mutations = Counter()
    for seed in range(1, 5):
        r = Q(1, seed+3)
        a = r*r
        # Lifted columns on one four-dimensional test slice.
        v = [tuple(tuple(Q((seed*(i+1)*(k+j+1)+i**j+(k+j)**(i % 3+1)) % 17-8,
                           3**(k+1)) for j in range(4)) for k in range(4))
             for i in labels]
        w = [colsum(cols, 0) for cols in v]

        def noise(i, j):
            birth = sum(a*3**(k-1)*cov(colsum(v[i], k), colsum(v[j], k))
                        for k in range(1, len(widths)))
            full = sum(a*(min(h, b)-1)/2*cov(v[i][k], v[j][l])
                       for k, h in enumerate(widths) for l, b in enumerate(widths))
            check("ordered births", birth == full)
            return birth

        n = [[noise(i, j) if min(i, j) >= 2 else 0 for j in labels] for i in labels]
        for d, modes in endpoints():
            full = [[0]*12 for _ in range(12)]
            g = [[0]*8 for _ in labels]
            for i in range(4):
                full[i+8][8:] = matmul(fine_c[i], d)
            for i in labels:
                row = ([x/r for x in matmul(w[i], d)] if i < 2
                       else [x*r for x in w[i]])
                for j, x in enumerate(row):
                    full[i][8+j], full[8+j][i] = x, -x
                for j in labels:
                    full[i][j] = (-cov(matmul(w[i], d), w[j])/a
                                  if max(i, j) < 2 else n[i][j])
                    g[i][j] = (0 if max(i, j) < 2 else cov(w[i], w[j])
                               if min(i, j) < 2 else n[i][j]+a*cov(w[i], w[j]))
            check("combined skew", all(full[i][j] == -full[j][i]
                                       for i, j in product(range(12), repeat=2)))
            direct, gauss = pf(full), pf(g)
            wrong = pf([[0 if min(i, j) < 2 else g[i][j] for j in labels]
                        for i in labels])
            missing = pf([[g[i][j]-n[i][j] for j in labels] for i in labels])

            @lru_cache(None)
            def centered(ix):
                if any(i < 2 for i in ix):
                    return 0
                return r**len(ix)*sum(x*det([[w[i][j] for j in cols] for i in ix])
                                      for cols, x in modes.items() if len(cols) == len(ix))

            for ix in subsets(labels):
                value = -direct(ix+fields)
                target = mixed = bare = 0
                for s in subsets(ix):
                    if len(s) % 2 or len(s) > 4:
                        continue
                    z = centered(s)
                    if not z:
                        continue
                    q = tuple(i for i in ix if i not in s)
                    gain = parity(q+s)*z
                    target += gain*gauss(q)
                    mixed += gain*wrong(q)
                    bare += gain*missing(q)
                check("ordered full polynomial", value == target)
                mutations["mixed"] += int(value != mixed)
                mutations["birth"] += int(value != bare)
                if not modes.get((), 0) and value:
                    mutations["saturation"] += 1
                    if (0, 1, 2, 3) in modes:
                        mutations["quartet"] += 1
    for kind in ("mixed", "birth", "saturation", "quartet"):
        check("mutation detection", mutations[kind] > 0)
    print("mutation counts", dict(mutations))


def powers():
    eps = Q(1, 10**9)
    cutoff = Q(1, 10**6)
    p = Q(3, 2)-eps
    s = Q(6, 5)
    tube = 3*(Q(1, 8)-Q(1, 20))
    check("cycle square", 2*p*s < 4)
    check("tube and Holder", tube*(1-1/s)/4 == Q(3, 320))
    check("small widths", Q(1, 2)-(2-p)/8 > Q(2, 5))
    check("short lists", Q(3, 320)-2*eps-4*cutoff > Q(1, 500))
    check("long lists", Q(13, 100)+p/2 < Q(88, 100))
    check("change of bounds", Q(2, 100)*cutoff > 3*eps)
    check("tower sum", (1+eps/4)*eps/3 < eps/2)
    t = Q(1, 100)
    check("harmonic tail", (1+t)/(1-t)**3-1 == Q(39701, 970299) < Q(1, 16))
    for i in range(1, 129):
        for j in range(1, 6):
            u = Q(i, j)
            check("fourth moment", 6*u*u/16 + 4*u/64 + Q(1, 256) < 2*u*u+1)
    for m in range(1, 7):
        # A self arrow is the terminal test. Delete one nontrivial
        # cycle edge at a time and integrate vertices of indegree zero.
        for arrows in product(range(m), repeat=m):
            active = set(range(m))
            cuts = 0
            while active:
                incoming = {arrows[u] for u in active if arrows[u] != u}
                dead = active-incoming
                if not dead:
                    dead = {min(active)}
                    cuts += 1
                active -= dead
            check("path records", m >= 2*cuts)


def towers():
    # Mixing a zero vacuum with nonzero fibers can move mass
    # into the absolutely continuous part of the coarse image.
    moved = 0
    for p in product(range(2), repeat=6):
        if sum(p) == 0:
            continue
        for error in product(range(-1, 2), repeat=6):
            fine = sum(map(abs, error))
            singular = sum(abs(z) for z, body in zip(error, p, strict=True) if not body)
            previous = fine
            for n in (1, 2, 6):
                groups = [(sum(error[i:i+n]), sum(p[i:i+n])) for i in range(0, 6, n)]
                total = sum(abs(z) for z, _ in groups)
                ac = sum(abs(z) for z, body in groups if body)
                missing = sum(abs(z) for z, body in groups if not body)
                check("whole push", total == ac+missing <= previous)
                if n == 2 and fine == singular and ac:
                    moved += 1
                previous = total
    check("singular transfers", moved > 0)
    print("purely singular inputs with coarse density", moved)


if __name__ == "__main__":
    powers()
    polynomials()
    towers()
    print(dict(sorted(counts.items())))
    print("passed", sum(counts.values()))
