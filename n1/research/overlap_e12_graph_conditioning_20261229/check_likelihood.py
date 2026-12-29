"""Discrete circle counterpart of mixed transposition with jumps and zero tags."""
from itertools import product
from math import prod


def check(ok):
    if not ok:
        raise AssertionError


def choices(k, n):
    points = tuple(product(range(n), repeat=k))
    bits = tuple(range(1 << k))
    allbits = bits[-1]

    def plus(x, s, sign=1):
        return tuple((z+sign*((s >> j) & 1)) % n for j, z in enumerate(x))

    def differences(t, s, sign=1):
        if not s:
            return t
        i = s & -s
        v = differences(t, s-i, sign)
        return {x: sign*(v[plus(x, i, sign)]-v[x]) for x in points}

    def polynomial(x, bias):
        return (prod((j+2)*z-bias for j, z in enumerate(x))
                + sum(x) ** 2 - 11*(sum(x) % 2))

    f = {x: polynomial(x, 3) for x in points}
    y = {x: polynomial(x, 1) % 13 - 5 for x in points}
    df = [differences(f, s) for s in bits]
    dy = differences(y, allbits, -1)

    # For S varying angles and fixed x on S, bound the maximum on S^c
    # by the sum over mixed differences. Clear the integer denominator.
    maxima = 0
    for s in bits:
        comp = allbits-s
        totals = {}
        peaks = {}
        for x in points:
            key = tuple(x[i] for i in range(k) if s & (1 << i))
            cost = sum(n**u.bit_count()*abs(df[u | s][x]) for u in bits if not u & s)
            totals[key] = totals.get(key, 0)+cost
            peaks[key] = max(peaks.get(key, 0), abs(df[s][x]))
        for key in totals:
            check(n**comp.bit_count()*peaks[key] <= totals[key])
            maxima += 1

    def local(j, z, t):
        return int((z + j) % 2 == t)*(1+(3*z+j) % 4)

    # Each branch has exact zeros. The sum is positive for every angle.
    zeros = 0
    seams = 0
    restored = dict.fromkeys(points, 0)
    transposed = 0
    for tag in product(range(2), repeat=k):
        vals = {x: prod(local(i, z, tag[i]) for i, z in enumerate(x)) for x in points}
        check(0 in vals.values() and max(vals.values()) > 0)
        zeros += sum(v == 0 for v in vals.values())
        for x, v in vals.items():
            restored[x] += v
        weighted = {x: f[x]*vals[x] for x in points}
        left = sum(weighted[x]*dy[x] for x in points)
        right = differences(weighted, allbits)
        check(left == (-1)**k*sum(y[x]*right[x] for x in points))
        for x in points:
            a = [local(i, z, tag[i]) for i, z in enumerate(x)]
            b = [local(i, (z+1) % n, tag[i]) for i, z in enumerate(x)]
            seams += sum(a[i] != b[i] and z == n-1 for i, z in enumerate(x))
            expanded = 0
            for s in bits:
                price = prod(b[i] if s & (1 << i) else b[i]-a[i] for i in range(k))
                expanded += df[s][x]*price
            check(expanded == right[x])
            transposed += 1
    for x, value in restored.items():
        check(value == prod(sum(local(i, z, t) for t in range(2))
                            for i, z in enumerate(x)))
        check(value >= 1)
    return maxima, zeros, seams, transposed


if __name__ == "__main__":
    table = [choices(k, n) for k, n in [(1, 7), (2, 6), (3, 5), (4, 4), (5, 3), (6, 2)]]
    maxima, zeros, seams, transposed = map(sum, zip(*table))
    check(min(maxima, zeros, seams, transposed) > 0)
    print(f"PASS {maxima} mixed maxima, {zeros} zero branches, {seams} seams,"
          f" {transposed} transpositions")
