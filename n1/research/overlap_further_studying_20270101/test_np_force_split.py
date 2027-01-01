"""Checks for force-split.md using only exact scalars."""
from fractions import Fraction as Q
from itertools import combinations, product, permutations
from math import prod


def charge():
    for d in (2, 4, 6, 8):
        for u, v in product((-1, 1), repeat=2):
            signs = [-1]*(2*d)+[u, v]
            allowed = []
            for k in range(len(signs)//2+1):
                if len(signs)-2*k < 2*d:
                    continue
                for cut in combinations(range(len(signs)), 2*k):
                    if any(sum(signs[i] == s for i in cut) % 2 for s in (1, -1)):
                        continue
                    if sum(signs)-sum(signs[i] for i in cut) == -2*d:
                        allowed.append(cut)
            if u != v:
                assert allowed == [()]
            elif u == 1:
                assert allowed == [(2*d, 2*d+1)]
            else:
                assert allowed == list(combinations(range(2*d+2), 2))
                cross = [e for e in allowed if 2 <= e[0] < 2*d <= e[1]]
                assert len(cross) == 2*(2*d-2)


def mult(a, b):
    return [[sum(x*y for x, y in zip(r, c)) for c in zip(*b)] for r in a]


def diff(a, b):
    return [[x-y for x, y in zip(r, s)] for r, s in zip(a, b)]


def restriction():
    n = 6
    t = range(n)
    eye = [[int(i == j) for j in t] for i in t]
    p = [[int(i == j < 4) for j in t] for i in t]
    skew = [[(i-j)*(1+i*j) for j in t] for i in t]
    for x in ([3, 1, -4, 0, 7, 8], [5, -6, 1, 8, 5, -2]):
        norm = sum(i*i for i in x)
        h = diff(eye, [[Q(2*i*j, norm) for j in x] for i in x])
        r = mult(h, mult(p, h))
        f = diff([[2*y for y in row] for row in r], eye)
        df = diff(mult(skew, f), mult(f, skew))
        assert mult(f, f) == eye and any(map(any, df))
        assert not any(map(any, mult(r, mult(df, r))))


def det(rows):
    n = len(rows)
    return sum((-1)**sum(i > j for i, j in combinations(s, 2))
               * prod(rows[i][j] for i, j in enumerate(s))
               for s in permutations(range(n)))


def minor():
    for sites in ([(1, 0), (2, 1), (-3, 5), (1, -1)],
                  [(2, 4), (2, 4), (1, 2), (-1, -2)],
                  [(3, 0), (0, 5)]):
        rows = [r for x, y in sites for r in [(x, 0, y, 0), (0, x, 0, y)]]
        moore = det(mult(list(zip(*sites)), sites))
        assert moore == sum(det(pair)**2 for pair in combinations(sites, 2))
        minors = [det(a) for a in combinations(rows, 4)]
        assert moore**2 == sum(m*m for m in minors)
        assert max(map(abs, minors)) <= moore


def levels():
    for j in range(2, 22, 2):
        a_power = j-4+2*(j == 2)
        assert a_power >= 0 and j-Q(1, 3) > 1
        assert 1-j <= -1  # linear propagation after rescaling


if __name__ == "__main__":
    charge()
    restriction()
    minor()
    levels()
    print("Force split checks passed")
