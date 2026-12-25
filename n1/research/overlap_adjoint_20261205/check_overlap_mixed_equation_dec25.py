"""Exact finite checks for overlap_mixed_equation_dec25.md and its raw adjoints.

The two maps i -> +/-sqrt(-1) modulo 1009 evaluate conjugate rational
data. No numerical tolerances. No test of positivity or of asymptotics.
"""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import runpy

lib = runpy.run_path(str(Path(__file__).with_name("check_overlap_occupied_words_dec24.py")))
P, unit, sign, loops, frame, transpose, wedge, X, read, add, mul, direct, mat, charge = (
    lib[k] for k in "P I sign loops frame transpose wedge X read add mul direct mat charge".split()
)
n = 8
stats = Counter()
subsets = list(loops(n))
masks = {s: sum(1 << i for i in s) for s in subsets}


def equal(label, left, right):
    if (left - right) % P:
        raise ValueError((label, left % P, right % P))
    stats[label] += 1


def multiply(row, poly):
    # Left exterior multiplication in source order.
    out = Counter()
    for k, a in poly.items():
        for j, b in enumerate(row):
            bit = 1 << j
            if not (bit & k) and b:
                out[bit | k] += sign((k & (bit-1)).bit_count()) * a * b
    return {k: v % P for k, v in out.items() if v % P}


def line_sum(poly):
    return sum(v * sign((k >> 4).bit_count()//2)
               for k, v in poly.items() if not (k ^ (k >> 1)) & 0x55) % P


def push(B, poly):
    # Direct substitution in the microscopic source polynomial.
    out = Counter()
    for s in subsets:
        term = {0: poly.get(masks[s], 0)}
        if not term[0]:
            continue
        for j in reversed(s):
            term = multiply([b[j] for b in B], term)
        out.update(term)
    return {k: v % P for k, v in out.items() if v % P}


def read_all(ket):
    @lru_cache(None)
    def act(s):
        return X(n, s[0], act(s[1:])) if s else ket
    return {masks[s]: read(n, act(s)) for s in subsets}


def raw(ket, row):
    return add((f, X(n, i, ket, True)) for i, f in enumerate(row) if f)


def bare(t, rank, z):
    W = transpose(frame(n, t, z))[:rank]
    barW = transpose(frame(n, t, -z))[:rank]
    proj = mul(transpose(W), barW) if rank else [[0]*n for _ in range(n)]
    D = mat(n, n, lambda i, j: proj[i][j] if i < 4 else int(i == j) - proj[i][j])
    ordinary = direct(n, D, [1]*n)

    @lru_cache(None)
    def centered(s, start=0):
        for j in range(start, len(s)-1):
            a, b = s[j:j+2]
            if a ^ 1 == b:
                return (centered(s, j+2) + charge(n, a, b)
                        * centered(s[:j]+s[j+2:], j)) % P
        return ordinary(s)

    return wedge(W), {masks[s]: centered(s) for s in subsets}


def block(M):
    # Same real mixing on the two sites of each chirality and both partners.
    return mat(n, n, lambda i, j: M[(i//2) % 2][(j//2) % 2]
               if i//4 == j//4 and i % 2 == j % 2 else 0)


def test():
    for t in (0, 1, 2, 4, 7, 9):
        for rank in range(0, n+1, 2):
            ket, plus = bare(t, rank, unit)
            _, bar = bare(t, rank, -unit)
            for trunc, B in enumerate(map(block, ([[1, 0], [0, 1]],
                                                   [[1, 2], [-3, 1]],
                                                   [[3, 2], [6, 4]]))):
                T, barT = push(B, plus), push(B, bar)
                norm = line_sum(T)
                equal("complete square", norm**2,
                      sum(x * barT.get(k, 0) for k, x in T.items()))
                for sigma in (1, -1):
                    for seed in (0, 1, 4):
                        def first(z):
                            weights = [0]*n
                            start = 0 if sigma == 1 else 4
                            weights[start:start+4] = (
                                [1, 0, 0, 0] if not seed else
                                [(seed+j+z*(j*seed+t)) % P for j in range(4)])
                            return weights

                        f, barf = first(unit), first(-unit)
                        partner = [(-sign(i)*barf[i ^ 1]) % P for i in range(n)]
                        e, bare_, ep = mul([f, barf, partner], transpose(B))
                        marked, conj = multiply(e, T), multiply(bare_, barT)
                        two = multiply(e, multiply(ep, T))
                        one_raw = push(B, read_all(raw(ket, f)))
                        both_raw = push(B, read_all(raw(raw(ket, f), partner)))
                        for key in range(1 << n):
                            equal("one adjoint", marked.get(key, 0), one_raw.get(key, 0))
                            equal("two reversed adjoints", two.get(key, 0), both_raw.get(key, 0))
                        lhs = sum(x * conj.get(k, 0) for k, x in marked.items()) % P
                        rhs = norm * sigma * line_sum(two) % P
                        equal("missing line", lhs, rhs)
                        if lhs:
                            stats["nonzero"] += 1
                            stats["zero vacuum"] += int(not plus[0])
                            stats["four excess"] += int(abs(rank - 4) == 4)
                            stats["dependent rows"] += int(trunc == 2)
                            stats["minus sign detected"] += int(sigma < 0 and lhs != (-rhs) % P)
                            stats["reversal detected"] += int(lhs != (-rhs) % P)
                        if any(e) and T and not marked:
                            stats["forced slot"] += 1
    for name in ("zero vacuum", "four excess", "dependent rows", "minus sign detected",
                 "reversal detected", "forced slot"):
        if not stats[name]:
            raise ValueError(("missing coverage", name))
    print("PASS", dict(stats), "mod", P)


if __name__ == "__main__":
    test()
