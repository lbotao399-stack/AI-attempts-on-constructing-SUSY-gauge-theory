"""Exact labeled checks for overlap_division_square_dec24.md.

Use two maps of Gaussian rationals to F_1009, interchanged by conjugation.
The singleton side acts in Fock space. The paired side takes minors of
the original Berezin coefficients with the contact removed. These finite
checks are not a positivity argument or a bound on a family of lattices.
"""
from functools import lru_cache
from itertools import product
from math import prod
from pathlib import Path
import runpy


lib = runpy.run_path(str(Path(__file__).with_name("check_overlap_occupied_words_dec24.py")))
P, unit, inv, sign, chir, charge, mat, mul, transpose, loops, frame, wedge, direct, X, add, read = (
    lib[k] for k in "P I inv sign chir charge mat mul transpose loops frame wedge direct X add read".split()
)
n = 8
# A repeated line, four-dimensional kernel saturation, and a zero row
# on a list longer than the total quaternionic dimension.
sides = (1, -1, 1, -1, 1, 1, -1)


def rows(t, z):
    # Nonorthogonal rows varying with the test frame. The first plus
    # line and its repeat share one row, and the last row vanishes.
    def first(j, w):
        a = 0 if sides[j] == 1 else n//2
        v = [0]*n
        if j == 6:
            return v
        j = 0 if j == 5 else j
        for i in range(n//2):
            v[a+i] = ((3+i+j*t)*(i+j+1) + w*(i*i+j*j+2*j+t*i)) % P
        if j == 4:
            v = [int(i == 1) for i in range(n)]
        return v

    return [(first(j, z), [(-sign(i)*b) % P for i, b in
                           enumerate(first(j, -z)[i ^ 1] for i in range(n))])
            for j in range(len(sides))]


def single(t, rank, z):
    ket = wedge(transpose(frame(n, t, z))[:rank])
    f = rows(t, z)

    @lru_cache(None)
    def act(word):
        if not word:
            return ket
        j, a = word[0]
        v = act(word[1:])
        return add((c, X(n, i, v)) for i, c in enumerate(f[j][a]) if c and v)

    return lambda word: read(n, act(word))


def pairing(t, rank):
    W = transpose(frame(n, t, unit))[:rank]
    Wbar = transpose(frame(n, t, -unit))[:rank]
    proj = mul(transpose(W), Wbar) if W else [[0]*n for _ in range(n)]
    D = mat(n, n, lambda i, j: proj[i][j] if i < n//2 else int(i == j)-proj[i][j])
    ordinary = direct(n, D, [1]*n)

    @lru_cache(None)
    def remove(indices, offset=0):
        for k in range(offset, len(indices)-1):
            i, j = indices[k:k+2]
            if i ^ 1 == j:
                return (remove(indices, k+2) + charge(n, i, j)
                        * remove(indices[:k]+indices[k+2:], k)) % P
        return ordinary(indices)

    f = rows(t, unit)

    @lru_cache(None)
    def minors(word):
        if not word:
            return {(): 1}
        out = {}
        j, a = word[-1]
        for u, det in minors(word[:-1]).items():
            for i, c in enumerate(f[j][a]):
                if i in u or not c:
                    continue
                k = tuple(sorted((*u, i)))
                out[k] = (out.get(k, 0)+sign(sum(x > i for x in u))*c*det) % P
        return {k: v for k, v in out.items() if v}

    @lru_cache(None)
    def coeff(labels):
        term = tuple((j, a) for j in labels for a in (0, 1))
        return prod(sides[j] for j in labels)*sum(c*remove(k)
                              for k, c in minors(term).items()) % P

    return coeff


def test():
    stats = dict(identity=0, sign=0, exterior_square=0, nonzero=0, zero_vacuum=0, long=0, charged=0,
                 detects_sign=0, detects_factor=0)
    lists = tuple(loops(len(sides)))
    for t in (0, 1, 2, 4, 7, 9):
        for rank in range(0, n+1, 2):
            A, B, p = single(t, rank, unit), single(t, rank, -unit), pairing(t, rank)
            for labels in lists:
                paired = tuple((j, a) for j in labels for a in (0, 1))
                orientation = prod(sides[j] for j in labels)
                if p(labels) != orientation*A(paired) % P:
                    raise ValueError(("pair", t, rank, labels))
                stats["sign"] += 1
                left = 0
                for bits in product((0, 1), repeat=len(labels)):
                    word = tuple(zip(labels, bits))
                    left += A(word)*B(word)
                right = 0
                for take in product((0, 1), repeat=len(labels)):
                    sub = tuple(j for j, v in zip(labels, take) if v)
                    other = tuple(j for j, v in zip(labels, take) if not v)
                    right += p(sub)*p(other)
                if (left-right) % P:
                    raise ValueError(("square", t, rank, labels, left % P, right % P))
                stats["identity"] += 1
                if left % P:
                    stats["nonzero"] += 1
                    stats["zero_vacuum"] += int(not p(()))
                    stats["long"] += int(len(labels) > n//2)
                    stats["charged"] += int(abs(rank-n//2) == 4)
                    stats["detects_sign"] += int((left-orientation*right) % P != 0)
                    stats["detects_factor"] += int((left-2*right) % P != 0)
            # Use both slots in the full exterior norm, also on repeats.
            for seed in (0, 1, 3):
                weights = [(seed+j*j if seed else 1) % P for j in range(len(sides))]
                small = tuple(range(6))
                whole = sum(p(labels)*prod(weights[j] for j in labels)
                            for labels in lists if 6 not in labels)
                norm = 0
                for choice in product((0, 1, 2, 3), repeat=len(small)):
                    w = tuple((j, a) for j, c in enumerate(choice)
                              for a in (0, 1) if (c >> a) & 1)
                    if len(w) <= n and len(w) % 2 == 0:
                        norm += A(w)*B(w)*prod(weights[j] for j, a in w)
                if (whole**2-norm) % P:
                    raise ValueError(("exterior", t, rank, seed))
                stats["exterior_square"] += 1
    if not all(stats.values()):
        raise ValueError(("coverage", stats))
    print("PASS", stats, "mod", P)


if __name__ == "__main__":
    test()
