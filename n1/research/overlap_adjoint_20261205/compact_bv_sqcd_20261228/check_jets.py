"""Independent character, color, meson, baryon and off-shell field tests."""
from collections import Counter
from fractions import Fraction as F
from math import comb
from pathlib import Path
from runpy import run_path

api = run_path(str(Path(__file__).with_name("jets.py")))
Simple, Characters, counts = (api[k] for k in ("Simple", "Characters", "counts"))


def characters():
    cases = {"A1": (10,), "A2": (3, 2), "A4": (0, 2, 0, 1),
             "B3": (1, 0, 1), "C3": (0, 1, 1), "D5": (0, 0, 0, 1, 0),
             "E6": (1, 0, 0, 0, 0, 0), "E7": (0, 0, 0, 0, 0, 1, 0),
             "F4": (0, 0, 0, 1), "G2": (2, 1)}
    for name, w in cases.items():
        g = Simple(name)
        c = Characters(g)
        rep = g.irrep(w)
        wt = c.weights(w)
        assert sum(wt.values()) == rep.dimension
        dual = c.weights(rep.dual)
        for mu, n in wt.items():
            assert dual[tuple(-x for x in mu)] == n
            for i in range(g.rank):
                reflected = tuple(x-mu[i]*a for x, a in zip(mu, c.rows[i], strict=True))
                assert wt[reflected] == n
        for i in range(g.rank):
            for j in range(g.rank):
                lhs = sum(n*mu[i]*mu[j] for mu, n in wt.items())
                assert lhs == rep.trace_index*g.k[i, j]
        for p in (1, 2, 3):
            prod = dict(c.multiply_adams(c.ad, w, p))
            assert sum(n*g.irrep(a).dimension for a, n in prod.items()) == g.dim*rep.dimension
        assert dict(c.multiply_adams(rep.dual, w, 1))[c.zero] == 1
    # SU(3) 3 x 3 = 6 + 3bar. psi^2(3) = 6 - 3bar.
    c = Characters(Simple("A2"))
    assert dict(c.multiply_adams((1, 0), (1, 0), 1)) == {(2, 0): 1, (0, 1): 1}
    assert dict(c.multiply_adams((0, 0), (1, 0), 2)) == {(2, 0): 1, (0, 1): -1}


def pure():
    for key in ("A1", "A2", "A3", "A5", "B2", "B4", "C2", "C3", "D4",
                "E6", "E7", "E8", "F4", "G2"):
        extra = int(key.startswith("A") and key != "A1")
        data = counts(key)
        assert all(b == 0 and data[w, -r, -b] == m for (w, r, b), m in data.items())
        total = Counter()
        for (w, r, _), m in data.items():
            total[w] += m
        assert total == {0: 1, 3: 6, F(7, 2): 24, 4: 85, F(9, 2): 196+4*extra, 5: 460+36*extra}
        assert data[F(9, 2), 3, 0] == 4 and data[F(9, 2), 1, 0] == 94+2*extra
        assert data[5, 0, 0] == 288+24*extra


def sqcd(n, f, through):
    """Classic f<n or f=n: free mesons or hypersurface with a single relation."""
    assert 1 <= f <= n
    target = Counter()
    for a in range(through//2+1):
        m = comb(f*f+a-1, a)
        limit = (through-2*a)//n if f == n else 0
        for i in range(limit+1):
            for j in range(limit+1-i):
                d = 2*a+n*(i+j)
                b = n*(i-j)
                target[d, d*(1-F(n, f)), b] += m
                if f == n and d+2*n <= through:
                    target[d+2*n, 0, b] -= m
    out = counts(f"A{n-1}", through, [1]+[0]*(n-2), f, holomorphic=True)
    assert out == dict(+target)


def matter():
    for n, f, through in [(2, 1, 10), (2, 2, 10), (3, 2, 10), (3, 3, 10), (4, 4, 8)]:
        sqcd(n, f, through)
    e6 = counts("E6", 3, (1, 0, 0, 0, 0, 0), 1, holomorphic=True)
    assert e6 == {(0, 0, 0): 1, (2, -2, 0): 1, (3, -3, -3): 1, (3, -3, 3): 1}
    g2 = counts("G2", 3, (1, 0), 3, paired=False, holomorphic=True, refine=False)
    assert g2 == {(0, 0, 0): 1, (2, 0, 0): 6, (3, 0, 0): 1}
    full = counts("A2", 5, (1, 0), 2)
    flat = counts("A2", 5, (1, 0), 2, refine=False)
    d = Counter()
    for (w, r, b), coeff in full.items():
        assert full[w, -r, -b] == coeff
        d[w, 0, 0] += coeff
    assert d == flat and d[2, 0, 0] == 16 and d[F(5, 2), 0, 0] == 64
    # Four doublets, holomorphic only. Their six determinants satisfy one Pluecker relation.
    assert counts("A1", 4, (1,), 2, holomorphic=True, refine=False)[4, 0, 0] == 20
    for args, kw in [(("A1", 1, (1,)), {"paired": False}), (("B2", F(1, 3)), {}),
                     (("F4", 0), {"holomorphic": True}), (("C3", 3, (0, 0, 0)), {})]:
        try:
            counts(*args, **kw)
        except ValueError:
            continue
        raise AssertionError((args, kw))


if __name__ == "__main__":
    characters()
    pure()
    matter()
    print("Exact jet and matter characters, all nine Lie families, SU(2,3,4) relations: OK")
