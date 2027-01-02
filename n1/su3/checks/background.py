"""Integer and seam checks for the minimal reference, all 729 backgrounds."""
from collections import Counter
from itertools import combinations, permutations, product

axes = range(4)
pairs = list(combinations(axes, 2))
zero = (0,) * 6


def pf(F):
    a, b, c, d, e, f = F
    return a*f - b*e + c*d


def wedge(x, y):
    return tuple(x[i]*y[j]-y[i]*x[j] for i, j in pairs)


def permute(F, p):
    u = dict(zip(pairs, F))
    u.update({(j, i): -u[i, j] for i, j in pairs})
    return tuple(u[p[i], p[j]] for i, j in pairs)


def link(F, n, x, j):
    # Phase in units of 2 pi / n^2, with the flat part omitted.
    a = dict(zip(pairs, F))
    return (sum(a[i, j]*x[i] for i in range(j))
            - (x[j] == n-1)*n*sum(a[j, k]*x[k] for k in range(j+1, 4)))


def increment(x, j, n):
    return tuple((t+(i == j)) % n for i, t in enumerate(x))


def seam(F):
    n = 32
    for i, j in pairs:
        for t, w in product((5, n-1), repeat=2):
            x = [3, 8, 15, 31]
            x[i], x[j] = t, w
            curl = (link(F, n, x, i) + link(F, n, increment(x, i, n), j)
                    - link(F, n, increment(x, j, n), i) - link(F, n, x, j))
            assert curl == F[pairs.index((i, j))]*(1 - n*n*(t == w == n-1))


def main():
    counts = Counter()
    forms = set()
    even = [p for p in permutations(axes) if sum(p[i] > p[j] for i, j in pairs) % 2 == 0]
    for b in product((-1, 0, 1), repeat=6):
        r = (pf(b)+1) % 3 - 1
        M = N = zero
        B = b
        if any(b):
            B = next(y for p in even if (y := permute(b, p))[0])
            a, v, c, d, e, _ = B
            M = wedge((a, 0, -d, -e), (0, 1, a*v, a*c))
            N = (0, 0, 0, 0, 0, a*r)
        assert pf(B) == pf(b)
        assert all((x+y-t) % 3 == 0 for x, y, t in zip(M, N, B))
        assert pf(M) == pf(N) == 0
        assert pf(tuple(x+y for x, y in zip(M, N))) == r
        roots = [tuple(x-y for x, y in zip(F, G))
                 for F, G in permutations((zero, M, N), 2)]
        assert -sum(map(pf, roots)) == 2*r
        assert sum(abs(pf(F)) for F in roots) == 2*abs(r)
        forms.update((M, N))
        counts[r] += 1
    for F in forms:
        seam(F)
    assert counts == {-1: 234, 0: 261, 1: 234}
    print(f"all 729 ternary classes, {len(forms)} lifted line forms, cuts and oriented roots OK")


if __name__ == "__main__":
    main()
