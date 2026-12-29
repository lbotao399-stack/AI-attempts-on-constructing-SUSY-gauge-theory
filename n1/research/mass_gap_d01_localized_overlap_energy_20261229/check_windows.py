#!/usr/bin/env python3
"""Exact, finite checks of the height split and the native site weight."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import prod
from random import Random

rng = Random(20261229)


def subsets(s, size):
    return combinations(range(s), size)


def pfaffian(matrix):
    """Recursive signed expansion of the skew matrix at the first row."""
    @cache
    def pf(ids):
        if not ids:
            return 1
        i, *tail = ids
        return sum((-1)**rank * matrix[i][j] * pf(tuple(tail[:rank] + tail[rank+1:]))
                   for rank, j in enumerate(tail) if matrix[i][j])
    return pf(tuple(range(len(matrix))))


def companion(row):
    return tuple(y for a, b in zip(row[::2], row[1::2], strict=True) for y in (-b, a))


def basis(length, i):
    return tuple(int(i == j) for j in range(length))


def frame(k, lines):
    """Paired bases. The factor 5 is removed after each pair insertion."""
    dim = (k + len(lines)) * 2
    rows = [basis(dim, i) for i in range(0, dim, 2)]
    rng.shuffle(rows)
    ans = []
    for i in range(0, len(rows)-1, 2):
        left, right = rows[i], companion(rows[i+1])
        ans += [tuple(a*x + b*y for x, y in zip(left, right, strict=True))
                for a, b in ((3, 4), (-4, 3))]
    if len(rows) % 2:
        ans.append(tuple(5*x for x in rows[-1]))
    full = [v for u in ans for v in (u, companion(u))]
    assert all(sum(a*b for a, b in zip(x, y, strict=True)) == 25*(i == j)
               for i, x in enumerate(full) for j, y in enumerate(full))
    return ans


def word(ks, lines, rows):
    """Bordered Pfaffian. Kernel columns are compulsory, never inverted."""
    k = sum(ks)
    m = len(rows)
    n = m + 2*k
    if n % 2:
        return 0
    a = [[0]*n for _ in range(n)]
    for i, (side, r) in enumerate(rows):
        for j in range(i+1, m):
            sign, t = rows[j]
            if sign == side:
                continue
            x, y = r[2*ks[side]:], t[2*ks[sign]:]
            e = sum(s*(x[2*g]*y[2*g+1] - x[2*g+1]*y[2*g])
                    for g, s in enumerate(lines))
            a[i][j], a[j][i] = e, -e
        for j in range(2*ks[side]):
            l = m + j + (2*ks[0] if side == 1 else 0)
            a[i][l], a[l][i] = r[j], -r[j]
    # Order the kernel first. A minus kernel pair has negative raw sign.
    return (-1)**(k + ks[1]) * pfaffian(a)


def complete(ks, lines, labels):
    rows = [(side, v) for side, r in labels for v in (r, companion(r))]
    val = (-1)**sum(s for s, _ in labels) * word(ks, lines, rows)
    assert val >= 0
    return val


def marginal(ks, lines):
    """Compare a full sum over site rows to native occupancy sums, including ties."""
    sites = [(s, u) for s in (0, 1) for u in frame(ks[s], lines)]
    count = checks = 0
    for d in range(2, min(len(sites), 6)+1, 2):
        weights = [0] * len(sites)
        for choice in subsets(len(sites), d):
            val = complete(ks, lines, [sites[i] for i in choice])
            count += 1
            for i in choice:
                weights[i] += val
        for mark in range(len(sites)):
            side, u = sites[mark]
            frac = [Q(x*x + y*y, 25) for x, y in zip(u[::2], u[1::2], strict=True)]
            d0 = sum(frac[:ks[side]], Q(0))
            mass = frac[ks[side]:]
            exact = Q(0)
            lower = {}
            if sum(ks) <= d:
                for selected in subsets(len(lines), (d-sum(ks)) // 2):
                    M = prod(lines[i]**2 for i in selected)
                    exact += M * (d0 + sum(mass[i] for i in selected))
                    occ = tuple(sorted(lines[i] for i in selected))
                    lower[occ] = M * (d0 + sum(mass[i] for i in range(len(lines))
                                              if lines[i] in occ))
            # Divide out the factorial of the other complete pairs in both sums.
            assert Q(weights[mark], 25**d) == exact
            assert sum(lower.values()) <= exact
            checks += 1
    return count, checks


def split(m, tag):
    # Balancing both groups as in HeightSplit.selected_split.
    left = [x//2 for x in m]
    need = (sum(m) + 1)//2 - sum(left)
    for selected, keep in ((True, (sum(x*a for x, a in zip(m, tag, strict=True))+1)//2
                                 - sum(x*a for x, a in zip(left, tag, strict=True))),
                           (False, None)):
        take = need if keep is None else keep
        for i, x in enumerate(m):
            if bool(tag[i]) == selected and x % 2 and take:
                left[i] += 1
                take -= 1
                need -= 1
        assert take == 0
    assert need == 0
    return left, [x-a for x, a in zip(m, left, strict=True)]


def all_splits():
    count = 0
    for m in product(range(6), repeat=4):
        for tag in product((0, 1), repeat=4):
            a, b = split(m, tag)
            assert all(x+y == n and max(x, y) <= (n+1)//2
                       for x, y, n in zip(a, b, m, strict=True))
            assert sum(a) == (sum(m)+1)//2 and sum(b) == sum(m)//2
            sel = lambda xs: sum(x*t for x, t in zip(xs, tag, strict=True))
            assert (sel(a), sel(b)) == ((sel(m)+1)//2, sel(m)//2)
            for k in (0, 2, 4):
                n = k + sum(m)
                if 1 <= n <= 4:
                    assert (k+2*sum(a), k+2*sum(b)) == (n+n%2, n-n%2)
                    for kernel in range(1 + (k > 0)):
                        if kernel or sel(m) > 0:
                            assert kernel or sel(a) > 0
                        if kernel or sel(m) > 1:
                            assert kernel or (sel(a) > 0 and sel(b) > 0)
            count += 1
    return count


def project(row, side, height, ks, lines):
    spectrum = [0]*ks[side] + list(lines)
    return tuple(x * (spectrum[i//2] == height) for i, x in enumerate(row))


def check_words(ks, lines):
    nonzero = mismatch = invalid = 0
    possible = tuple(sorted(set(lines))) + ((0,) if sum(ks) else ())
    for n in range(max(1, sum(ks)), 5):
        for _ in range(24):
            pairs = rng.choices(lines, k=n-sum(ks))
            roster = [(s, h) for s in (0, 1) for h in ([0]*2*ks[s] + pairs)]
            rng.shuffle(roster)
            rows = [(s, tuple(rng.randrange(-2, 3) for _ in range(2*(len(lines)+ks[s]))))
                    for s, _ in roster]
            A = {h: sum(x*x for s, r in rows for x in project(r, s, h, ks, lines))
                 for h in possible}
            tagged = [h for _, h in roster]

            def filtered(heights):
                return word(ks, lines, [(s, project(r, s, h, ks, lines))
                                       for (s, r), h in zip(rows, heights, strict=True)])

            val = filtered(tagged)
            if any(z > 2*lines.count(h) for h, z in Counter(pairs).items()):
                assert val == 0
                invalid += 1
            else:
                bound = (A.get(0, 0)**sum(ks)) * prod(h*A[h] for h in pairs)
                assert abs(val) <= bound
                nonzero += val != 0
            for h in possible:
                if h != tagged[0]:
                    assert filtered([h] + tagged[1:]) == 0
                    mismatch += 1
            # The sign of the whole coefficient changes with an adjacent swap.
            arranged = [(s, project(r, s, h, ks, lines))
                        for (s, r), h in zip(rows, tagged, strict=True)]
            arranged[0], arranged[1] = arranged[1], arranged[0]
            assert word(ks, lines, arranged) == -val
    return nonzero, mismatch, invalid


def exponents():
    for j in (1, 2):
        limiting = Q(15, 16)*3*Q(62*j, 81)
        assert limiting == Q(155*j, 72) > Q(17*j, 8)
        assert Q(64*j, 81) > Q(62*j, 81)
    assert (Q(17, 8)-2) / 2 == Q(1, 16)
    assert (Q(17, 4)-4) / 2 == Q(1, 8)
    assert Q(17, 4)-4 == Q(1, 4)
    assert 1-2*Q(1, 8)/8 == Q(15, 16)+Q(1, 32)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    exponents()
    print("Exact splits:", all_splits())
    totals = [0]*5
    for kernel in [(0, 0), (1, 1), (2, 0), (0, 2), (2, 2), (4, 0), (0, 4)]:
        for heights in ((2, 2, 3), (3, 4, 5), (5, 5)):
            stats = marginal(kernel, heights) + check_words(kernel, heights)
            totals = [a+b for a, b in zip(totals, stats, strict=True)]
    assert all(totals)
    print("Complete lists, site identities, nonzero words, height mismatches, rank excesses:", totals)
    print("Exact finite block models only. No Wilson sample law or integrated bound tested.")
