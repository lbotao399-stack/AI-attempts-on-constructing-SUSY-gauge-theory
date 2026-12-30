"""Integer tests of R1-R3 on paired block fixtures, with the factor p_* outside."""
from itertools import combinations, product
from math import prod
from random import Random
from collections import defaultdict

rng = Random(1655)


def det(rows):
    a = [list(r) for r in rows]
    n = len(a)
    divisor = sign = 1
    for i in range(n):
        p = next((j for j in range(i, n) if a[j][i]), None)
        if p is None:
            return 0
        if p != i:
            a[i], a[p] = a[p], a[i]
            sign *= -1
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                z = a[i][i] * a[j][k] - a[j][i] * a[i][k]
                assert z % divisor == 0
                a[j][k] = z // divisor
        divisor = a[i][i]
    return sign * divisor


def slots(lines):
    return [2*j + h for j in lines for h in (0, 1)]


def partner(row):
    return [v for x, y in zip(row[::2], row[1::2]) for v in (-y, x)]


def paired(rows):
    return [r for row in rows for r in [row, partner(row)]]


def coeff(rows, s, weights, y, t):
    """R1 expansion over all powers of y,t versus complex determinant."""
    f = paired(rows)
    d = [y]*(2*s) + [t*b for b in weights for _ in range(2)]
    gram = [[int(i == j) + sum(x*b*z for x, b, z in zip(r, d, u))
             for j, u in enumerate(f)] for i, r in enumerate(f)]
    c = [0]*(len(weights)+1)
    total = 0
    for k in range(len(rows)+1):
        for I in combinations(range(len(rows)), k):
            for J in combinations(range(len(d)//2), k):
                val = det([[f[i][j] for j in slots(J)] for i in slots(I)])
                assert val >= 0
                total += val * prod(d[2*j] for j in J)
                if sum(j < s for j in J) == s:
                    c[k-s] += val * prod(weights[j-s] for j in J if j >= s)
    assert total**2 == det(gram)
    return c


def centered(rows, s, kap):
    """Direct wedge pullback, plus then minus per line, keeping signs."""
    shifts = [0, 2*(s[0]+len(kap))]
    rr = [r + [0]*(2*(s[1]+len(kap))) for r in rows[0]]
    rr += [[0]*shifts[1] + r for r in rows[1]]
    kernel = [shifts[h]+i for h in [0, 1] for i in range(2*s[h])]
    heights = defaultdict(int)
    for patt in product(range(4), repeat=len(kap)):
        cols, val, marks = kernel.copy(), (-1)**s[1], []
        for i, (b, idx) in enumerate(zip(kap, patt)):
            x, y = [shifts[h]+2*(s[h]+i) for h in [0, 1]]
            cols += [[], [x, y+1], [x+1, y], [x, x+1, y, y+1]][idx]
            val *= [1, b, -b, -b*b][idx]
            marks += [b]*[0, 1, 1, 2][idx]
        if len(cols) == len(rr):
            heights[tuple(sorted(marks))] += val * det([[r[i] for i in cols] for r in rr])
    return heights


def word(rows, sigma, s, kap, k, q):
    tau = 1-sigma
    n = 2*(s[tau]+len(kap))
    total = 0
    for I in combinations(rows[sigma], k):
        for J in combinations(range(n//2), q):
            f = [None, None]
            f[sigma] = paired(I)
            f[tau] = [[int(i == j) for j in range(n)] for i in slots(J)]
            total += (-1)**(k*sigma + q*tau) * sum(centered(f, s, kap).values())
    return total


def run():
    checks = 0
    for s, l, kap in product(product(range(2), repeat=2), range(4), [(16, 9), (16, 16)]):
        # c=3/5 and 4/5. Use 12*kappa, scaling the mixed terms homogeneously.
        rows = [[[rng.randint(-2, 2) for _ in range(2*(m+len(kap)))]
                 for _ in range(2*m+l)] for m in s]
        x = []
        for h in (0, 1):
            c1, c, c2 = [coeff(rows[h], s[h], b, 3, 5)
                         for b in ([1]*len(kap), kap, [z*z for z in kap])]
            x.append(sum(c[i]*c[j] for i, j in product(range(len(c)), repeat=2) if i+j == l))
            for j in range(len(c)):
                assert c[j]**2 <= c1[j]*c2[j]
                assert c2[j] == word(rows, h, s, kap, s[h]+j, s[1-h]+j)
                checks += 1
        assert sum(map(abs, centered(rows, s, kap).values()))**2 <= x[0]*x[1]
    print("R1-R3 passed on 32 paired block fixtures,", checks, "positive word tests.")


if __name__ == "__main__":
    run()
