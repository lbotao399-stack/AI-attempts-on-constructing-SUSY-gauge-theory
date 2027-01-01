"""Characters including color and statistics for scalar-flux.md."""
from collections import Counter, defaultdict
from itertools import product


def mag(j):
    return range(-j, j+1, 2)


# neutral charge, scalar or vector in spin, singlet in color
def mult(c, spin):
    return sum((-1)**(i+j+k)*c[spin+2*i, spin+2*j, 2*k]
               for i, j, k in product(range(2), repeat=3))


def characters():
    # Single modes. Double engineering dimensions, weights and spins.
    table = {(0, 0, ""): Counter({(0, 0, 0): 1})}
    for name, a, b, q in (("p", 1, 0, 1), ("m", 0, 1, -1),
                          ("A", 2, 0, 0), ("B", 0, 2, 0)):
        for n in range(4):
            w = 2+a+b+2*n
            for x, y, z in product(mag(a+n), mag(b+n), mag(2)):
                for (d, r, letters), c in list(sorted(table.items(), reverse=True)):
                    max_count = min(1 if q else 4, (12-d)//w)
                    for i in range(1, max_count+1):
                        key = d+i*w, (r+i*q) % 4, letters+name*i
                        out = table.setdefault(key, Counter())
                        for (l, h, color), m in c.items():
                            out[l+i*x, h+i*y, color+i*z] += m
    res = defaultdict(dict)
    for (d, r, letters), c in table.items():
        if not r and d:
            for spin in (0, 1):
                count = mult(c, spin)
                if count:
                    res[d, spin][letters] = count
    return res


def counts():
    c = characters()
    assert c[6, 1] == {"pm": 1}
    assert c[8, 0] == {"AA": 1, "BB": 1}
    assert c[10, 1] == dict.fromkeys(("AA", "BB", "pm", "pmA", "pmB"), 1)
    assert c[12, 0] == {"AA": 1, "BB": 1, "pmA": 1, "pmB": 1,
                        "AAA": 1, "BBB": 1, "pppp": 1, "mmmm": 1, "ppmm": 2}
    assert not any(c[d, 0] for d in range(1, 12) if d != 8)
    assert not any(c[d, 1] for d in range(1, 10) if d != 6)


def symbols():
    def br(v, w):
        return v[0]*w[1]-w[0]*v[1]

    def det(a, b, c):
        return (a[0]*(b[1]*c[2]-c[1]*b[2]) -
                a[1]*(b[0]*c[2]-c[0]*b[2]) +
                a[2]*(b[0]*c[1]-c[0]*b[1]))

    for n in range(1, 33):
        u, v, w = (n, 1), (1, -n), (n+1, n)
        x, y = (0, 1), (n, n+1)
        # Nonzero momentum square and the divergence of A p m.
        assert br(u, v)*br(x, y) != 0
        assert br(w, u) and br(w, u)**2*br(x, y)
        # Alternating product of three symmetric spinors.
        syms = [(a*a, a*b, b*b) for a, b in (u, v, w)]
        assert det(*syms) == br(u, v)*br(u, w)*br(v, w)
        assert det(*syms)


def projections():
    from pathlib import Path
    from fractions import Fraction as Q
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from axial_inversion import add, eye, product as mm, solve, matrix, zero

    def tr(mat):
        return matrix(zip(*mat))

    for n in range(2, 22):
        t = Q(1, n)
        div = eye(4)+[[t*(i+2*j) for j in range(4)] for i in range(6)]
        perp = add(eye(10), mm(div, solve(mm(tr(div), div), tr(div))), -1)
        assert mm(perp, perp) == perp and mm(perp, div) == zero(10, 4)
        bare = zero(4, 4)+eye(4)+zero(2, 4)
        # The two spin traces survive even when a discarded derivative is larger.
        norm = eye(4)
        norm[2][2], norm[3][3] = t**3, 2*t**3
        cols = add(mm(bare, norm), mm(div, [[t]*(4) for _ in range(4)]))
        restored = mm(mm(perp, cols), solve(norm, eye(4)))
        assert restored == mm(perp, bare)
        gram = mm(tr(restored), restored)
        assert mm(gram, solve(gram, eye(4))) == eye(4)
        # Lower anomaly relation with both coefficients nonzero.
        lower = matrix([[n, 1, 0], [-1, 0, 1]])
        assert mm(lower, [[1], [-n], [1]]) == zero(2, 1)


if __name__ == "__main__":
    counts()
    symbols()
    projections()
    print("Scalar quotient 12-5, flux ranks 3 and 5, 32 symbols and 20 projections passed")
