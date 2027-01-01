"""Exact tests of the projection and the three scales in chiral-contraction.md."""
from fractions import Fraction as Q
from random import Random

rng = Random(99131)


def mat(rows, cols, terms):
    a = [[0] * cols for _ in range(rows)]
    for i, j, c in terms:
        a[i][j] += c
    return a


def times(a, *others):
    for b in others:
        assert len(b) == len(a[0])
        columns = list(zip(*b))
        a = [[sum(x*y for x, y in zip(row, col)) for col in columns] for row in a]
    return a


def add(*args):
    return [[sum(v) for v in zip(*r)] for r in zip(*args)]


def minus(a):
    return [[-x for x in row] for row in a]


def trans(a):
    return list(map(list, zip(*a)))


def delta(a, b):
    return add(a, minus(b))


def anti(a, b):
    return add(times(a, b), times(b, a))


def test_transfer():
    # Two isolated states x,y. Two free pairs u,v and z,t.
    # Two contractible pairs in opposite directions.
    sz = 10
    par = [0, 1, 0, 0, 1, 1, 0, 1, 1, 0]
    i = mat(sz, 6, ((k, k, 1) for k in range(6)))
    p = trans(i)
    q = mat(sz, sz, [(7, 6, 1), (9, 8, 1)])
    s = trans(q)
    ident = mat(sz, sz, ((k, k, 1) for k in range(sz)))
    assert add(times(i, p), anti(q, s)) == ident
    S = mat(6, 6, [(3, 2, 1), (5, 4, 1)])
    L0 = times(i, S, p)
    Sback = trans(S)
    D = mat(6, 6, [(0, 1, -1)])
    t = mat(6, 6, [(1, 0, 1), (4, 2, 1), (5, 3, 1)])
    T = [add(t, mat(6, 6, [(2, 1, 1)])), t,
         add(t, mat(6, 6, [(0, 5, 1)]))]
    assert times(S, T[0]) != times(T[0], S)
    assert times(S, T[2]) != times(T[2], S)
    K = mat(6, 2, [(0, 0, 1), (1, 1, 1)])
    assert times(trans(K), anti(D, t), K) == [[-1, 0], [0, -1]]
    for j in range(3):
        assert anti(D, T[j]) == delta(anti(S, Sback), times(p, i))
        if j:
            assert times(S, T[j]) == times(T[j-1], S)
    count = 0
    for _ in range(50):
        B = mat(sz, sz, ((j, k, rng.randint(-3, 3)) for j in range(sz)
                         for k in range(sz) if par[j] != par[k]))
        # An arbitrary B can also change the primitive on E.
        # Its induced action on the quotient must be unchanged.
        shift = anti(S, times(p, B, i))
        assert not any(map(any, times(trans(K), shift, K)))
        R = anti(q, B)
        L = add(L0, R)
        assert times(q, L) == times(L, q)
        corr = times(p, L, s, L, i)
        H = [add(times(i, u, p), anti(L0, B), times(B, R)) for u in T]
        for j in range(3):
            assert anti(q, H[j]) == times(L, L)
            tbar = delta(times(p, H[j], i), corr)
            assert tbar == add(T[j], shift)
            assert times(trans(K), anti(D, tbar), K) == [[-1, 0], [0, -1]]
            if not j:
                continue
            defect = delta(times(L, H[j]), times(H[j-1], L))
            # Odd Hom cycle. Explicit primitive exists on the whole space.
            assert not any(map(any, times(p, defect, i)))
            primitive = delta(times(s, defect), times(i, p, defect, s))
            assert delta(times(q, primitive), times(primitive, q)) == defect
        count += times(S, corr) != times(corr, S)
    assert count >= 40
    return count


def test_scales():
    # Polygon coordinates are in the common e,f frame.
    for r in range(8, 30):
        for m in (1, 2):
            d = (r*r, -(m-1)*r*r)
            b = (d[0]-r, d[1]+m*r)
            c = (r, m*r)
            h = (1, 0)
            vertices = [(h, (d[0]-1, d[1])), (h, c), ((r-1, c[1]), c),
                        (b, (b[0]+1, b[1])), (b, (d[0]-1, d[1]))]
            for x, y in vertices:
                assert min(x[0], y[0]-x[0], d[0]-y[0]) >= 1
            for x, y in vertices[2:4]:
                for p in (x, y):
                    assert p[1]+(m-1)*p[0] >= r-1
            if m == 1:
                assert (d[0]-b[0], d[1]-b[1]) == (r, -r)
    for b0 in (100, 1000, 5000):
        eps = Q(1, 100*b0)
        for ratio in (eps, eps**3, eps**9):
            inner = 1+ratio
            slack = ratio/32
            order = (8*b0)//ratio
            assert -2*b0+ratio*order > 2
            for j in (-b0, -1, 0, 1, order):
                assert inner*(j-slack)+1-j-slack > 0
                if j > 0:
                    assert inner*(j-slack)-j-slack > 0


def test_ranks():
    for _ in range(100):
        ranks = [0] + [rng.randrange(8) for _ in range(rng.randrange(1, 30))] + [0]
        dims = [x+y for x, y in zip(ranks, ranks[1:])]
        recovered = [0]
        for x in dims:
            recovered.append(x-recovered[-1])
        assert ranks == recovered


if __name__ == "__main__":
    bad = test_transfer()
    test_scales()
    test_ranks()
    print(f"50 exact transfers ({bad} noncommuting corrections), 44 polygons, 100 rank chains")
