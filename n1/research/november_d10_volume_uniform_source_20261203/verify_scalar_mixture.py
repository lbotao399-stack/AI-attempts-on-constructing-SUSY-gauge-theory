"""Exact squarefree mass tags and conditional cumulants in a signed finite fixture."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import factorial


def determinant(a):
    return sum((-1)**sum(p[i] > p[j] for i in range(3) for j in range(i+1, 3))
               * a[0][p[0]] * a[1][p[1]] * a[2][p[2]] for p in permutations(range(3)))


def inverse(a):
    def cofactor(i, j):
        u, v = [k for k in range(3) if k != i]
        x, y = [k for k in range(3) if k != j]
        return (-1)**(i+j) * (a[u][x]*a[v][y] - a[u][y]*a[v][x])
    return [[Q(cofactor(j, i), determinant(a)) for j in range(3)] for i in range(3)]


def partitions(s):
    if not s:
        yield ()
        return
    first = s & -s
    rest = s ^ first
    subset = rest
    while True:
        block = first | subset
        for other in partitions(s ^ block):
            yield (block, *other)
        if not subset:
            return
        subset = (subset - 1) & rest


def product_values(values, blocks):
    value = Q(1)
    for b in blocks:
        value *= values[b]
    return value


def log_coeff(values, s):
    return sum((-1)**(len(b)-1)*factorial(len(b)-1)*product_values(values, b)
               for b in partitions(s))


def exp_coeff(values, s):
    return sum(product_values(values, b) for b in partitions(s))


def det_marks(a, sites):
    # Multiaffinity in site shifts allows exact inclusion-exclusion on distinct sites.
    if len(set(sites)) < len(sites):
        return 0
    total = 0
    for z in product((0, 1), repeat=len(sites)):
        m = [list(row) for row in a]
        for i, x in zip(sites, z):
            m[i][i] += x
        total += (-1)**(len(sites) - sum(z))*determinant(m)
    return total


def cyclic(g, sites):
    return (-1)**(len(sites)-1)*sum(
        product_cycle(g, (sites[0], *perm)) for perm in permutations(sites[1:]))


def product_cycle(g, order):
    out = Q(1)
    for i, x in enumerate(order):
        out *= g[x][order[(i+1) % len(order)]]
    return out


def main():
    a0 = ((5, 1, 0), (1, 5, -1), (0, -1, 4))
    a1 = ((6, 0, 1), (0, 3, -1), (1, -1, 5))
    a2 = ((4, -1, 0), (-1, 4, 2), (0, 2, 6))
    bad = ((0, 0, 0), (0, 1, 1), (0, 1, 2))
    neg = ((-2, 0, 0), (0, 1, 1), (0, 1, 2))
    assert determinant(bad) == 0 and det_marks(bad,(0,)) == 1 and determinant(neg) < 0
    # Pf([0,A;-A^T,0])/Pf([0,I;-I,0])=det A. Positive gauge weights include
    # two good matrices, one actual zero vacuum, and a negative vacuum.
    weights = (Q(1), Q(2), Q(1, 11), Q(1, 13))
    full = (a1, a2, bad, neg)
    zg = sum(q*determinant(a) for q,a in zip(weights[:2], full[:2]))
    z = sum(q*determinant(a) for q,a in zip(weights, full))
    assert zg > z > 0
    g0, g1, g2 = [inverse(a) for a in (a0,a1,a2)]
    ns = 0
    distinct_signed = 0
    for r in range(1, 5):
        for sites in product(range(3), repeat=r):
            top = (1<<r)-1
            good, whole, averaged_diff = {0:Q(1)}, {0:Q(1)}, {0:Q(1)}
            d1, d2 = {}, {}
            for s in range(1, top+1):
                sub = tuple(sites[k] for k in range(r) if s >> k & 1)
                raw = [det_marks(a,sub) for a in full]
                good[s] = sum(q*t for q,t in zip(weights[:2],raw[:2]))/zg
                whole[s] = sum(q*t for q,t in zip(weights,raw))/z
                for g,a,d in ((g1,a1,d1),(g2,a2,d2)):
                    d[s] = cyclic(g,sub) - cyclic(g0,sub)
                averaged_diff[s] = (weights[0]*determinant(a1)*exp_coeff(d1,s)
                                  + weights[1]*determinant(a2)*exp_coeff(d2,s))/zg
            assert log_coeff(good,top) - cyclic(g0,sites) == log_coeff(averaged_diff,top)
            distinct_signed += int(log_coeff(whole,top) != log_coeff(good,top))
            ns += 1
    print(f"{ns} exact conditional cumulants through order four; {distinct_signed} changed by undivided signed exceptional terms; singular marked vacuum and noncommuting precisions: PASS")


if __name__ == "__main__":
    main()
