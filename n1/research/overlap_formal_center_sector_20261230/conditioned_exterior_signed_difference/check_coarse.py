#!/usr/bin/env python3
"""Exact finite diagnostics for K1–K8. These matrices are not gauge fields."""
from fractions import Fraction as F
from itertools import product


def nested():
    """Maximal nested pairings including zero-weight cells, unequal posteriors."""
    words = list(product(range(2), repeat=4))
    xs = [0, 3, 8, 0, 1, 9, 0, 7, 5, 3, 0, 2, 6, 8, 5, 0]
    ys = [2, 0, 4, 9, 0, 1, 0, 3, 7, 1, 6, 0, 0, 9, 4, 1]
    a, b = [{w: F(v, sum(z)) for w, v in zip(words, z)} for z in (xs, ys)]
    aa, bb = a.copy(), b.copy()
    mass = F()
    for j in range(4, -1, -1):
        total_min = F()
        for key in product(range(2), repeat=j):
            block = [w for w in words if w[:j] == key]
            p, q, u, v = (sum(z[w] for w in block) for z in (a, b, aa, bb))
            total_min += min(p, q)
            d = min(u, v)
            if d:
                pairing = {(x, y): d * aa[x] * bb[y] / (u*v)
                           for x in block for y in block}
                for (x, y), t in pairing.items():
                    aa[x] -= t
                    bb[y] -= t
                assert all(min(aa[w], bb[w]) >= 0 for w in block)
                mass += sum(pairing.values())
        assert mass == total_min
    assert mass == 1
    # The exterior determines two common bits. Test tube submass weighting.
    lower = sum(min(a[w], b[w]) for w in words if w[2] == 1)
    weighted = F()
    for key in product(range(2), repeat=2):
        block = [w for w in words if w[:2] == key]
        p, q = (sum(z[w] for w in block) for z in (a, b))
        weighted += 4*sum(min(a[w]*q, b[w]*p) for w in block if w[2] == 1)
    assert weighted >= lower**2 > 0


def check_directed():
    """2 by 2 real normal examples. Frobenius upper bound on C_*."""
    t = F(1, 4)
    n = 0
    for h, k, c, d, f, g in product(
            (F(), -t/2, t, 3*t), (F(), t/3, -t, 4*t),
            (F(), -t/3, t/2, 2*t), (3*t, -4*t),
            (F(3, 5), F(5, 13)), (F(1, 3), F(7, 8))):
        # X = diag(h,k), Y = c Q + d (1-Q), Q onto (f,sqrt(1-f²)).
        # K = diag(1,g). Include zero heights and threshold ties.
        f2 = f*f
        a, b = int(abs(h) <= t), int(abs(k) <= t)
        l = a + g*g*b
        l2 = f2 + (1-f2)*g*g
        hard = ((1-f2)+f2*g*g)/(d*d)
        c2 = ((c*f2 + d*(1-f2)-h)**2 +
              ((c*(1-f2)+d*f2-k)/(g*g))**2 +
              2*(c-d)**2*f2*(1-f2)/(g*g))
        leakage = a*(1-f2)+b*f2
        assert leakage <= 4*c2*hard*l
        # Exact integral over s²/t² in [0,1].
        x, y = [[(z/t)**2 for z in pair] for pair in ((h,k),(c,d))]
        cuts = sorted({F(), F(1)} | {v for v in x+y if v <= 1})
        loss = sum((v-u)*max(0, sum(z <= u for z in x)-sum(z <= u for z in y))
                   for u, v in zip(cuts, cuts[1:]))
        assert max(F(), loss-leakage)**2 <= 9*c2*l*l2/(t*t)
        n += 1
    return n


def absorption():
    # X = [[0,t],[t,0]], Y = X + diag(8t/3,0). Hard Y eigenvector (3,1),
    # eigenvalues 3t, -t/3. P = I, P' onto e2, K = diag(1,eps).
    # Delta P' = 0 does not imply zero leakage from the trial direction.
    for t, eps in product((F(1, 4), F(1, 8)), (F(1, 100), F(1, 1000))):
        c = 8*t/3
        j = (9+eps**2)/(10*(3*t)**2)
        leakage = F(1, 10)
        assert leakage > 4*c*c*j*eps**2  # invalid eigenbasis trimming
        assert leakage <= 2*c*c*j*eps**2 + F(1, 2)
        assert leakage <= 4*c*c*j*eps**2 + 1  # absorbed bound


def scales():
    # PI/G2 collar arithmetic, and count of retained faces in K5.
    assert F(8*2*6, 2*120**2) == F(1, 300)
    assert 300*F(48, 25) == 576
    assert 5684 < 576*F(314159, 100000)**2 < 576*F(314160, 100000)**2 < 5685
    for n in (4, 6):
        edges = [(x, j) for x in product(range(n), repeat=4)
                 for j in (1, 2, 3) if x[0]]
        assert len(edges) == 3*(n**4-n**3)
        remaining = {(x, j) for x, j in edges}
        for x, j in sorted(edges, reverse=True):
            # At deletion all upper-neighbor faces have already been integrated.
            assert ((x[0]+1, *x[1:]), j) not in remaining
            remaining.remove((x, j))
        assert not remaining


def marks():
    # Repetition in each coordinate produces each original block once,
    # with weight M^-4. M need not be even in this repetition identity.
    for m in (2, 3):
        cells = list(product(range(m), repeat=4))
        original = tuple(int(sum(x*x for x in cell) % 3 == 1) for cell in cells)
        index = {cell: i for i, cell in enumerate(cells)}
        layers = [original]
        for j in range(4):
            layers = [tuple(layer[index[cell[:j]+(v,)+cell[j+1:]]] for cell in cells)
                      for layer in layers for v in range(m)]
        assert all(len(set(layer)) == 1 for layer in layers)
        assert sum(layer[0] for layer in layers) == sum(original)
        assert len(layers) == m**4
    # One face has four incident cube fractions. At the hot threshold
    # equality the strict indicators in K7 must not mark the face.
    for energy in (F(1, 2), F(1), F(3, 2)):
        for blocks in product(range(4), repeat=4):
            e = [blocks.count(j)*energy/4 for j in range(4)]
            assert energy*(energy > 1) <= sum(x*(x > F(1, 4)) for x in e)
    d, theta, lam = 64, F(1, 2), F(1, 4)
    assert (theta-lam)*d/4 >= 4
    assert 2*F(3, 4) == F(7, 4)*F(6, 7) == F(3, 2)


if __name__ == "__main__":
    nested()
    marks()
    absorption()
    scales()
    print("K1-K8 nested pairing, tube mass, leakage absorption, collar Haar counts and marks passed")
    print("Directed spectral tests passed", check_directed())
