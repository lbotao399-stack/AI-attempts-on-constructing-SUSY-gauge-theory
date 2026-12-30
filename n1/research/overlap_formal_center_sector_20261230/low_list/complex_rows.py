"""Additional exact checks for words.md and chiral paired detection, #1655.

Run python3 -I -B complex_rows.py alongside check_rows.py (SymPy 1.14).
Pass a path to check_rows.py as the single argument for a separate audit.
The local wedge fixtures omit the common positive p_* and dilation factors.
They do not test any integrated bound or assert realizability by lattice links.
"""
from itertools import combinations, product
from math import prod
from pathlib import Path
from random import Random
from runpy import run_path
import sys

import sympy as S

source = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("check_rows.py")
rows_api = run_path(str(source))
slots = rows_api["slots"]
paired = rows_api["paired"]
word = rows_api["word"]
centered = rows_api["centered"]


def det(rows):
    return S.expand(S.Matrix(rows).det(method="domain-ge"))


def partner(row):
    return [v for x, y in zip(row[::2], row[1::2])
            for v in (-S.conjugate(y), S.conjugate(x))]


# Only the in-memory copies of the real fixture's wedge routines are used.
word.__globals__.update(det=det, partner=partner)


def coeff(rows, s, b):
    """Compare the paired expansion and complex determinant at y=3, t=5."""
    f = paired(rows)
    d = [3]*(2*s) + [5*t for t in b for _ in range(2)]
    total = 0
    c = [0]*(len(b)+1)
    for k in range(len(rows)+1):
        for I in combinations(range(len(rows)), k):
            for J in combinations(range(len(d)//2), k):
                m = det([[f[i][j] for j in slots(J)] for i in slots(I)])
                assert m.is_integer and m >= 0
                total += m * prod(d[2*j] for j in J)
                if sum(j < s for j in J) == s:
                    c[k-s] += m * prod(b[j-s] for j in J if j >= s)
    if f:
        T = S.Matrix(f)
        assert total**2 == det(S.eye(len(f)) + T*S.diag(*d)*T.H)
    else:
        assert total == 1
    return c


def check_variation(terms, bound):
    """Check (sqrt(A)+sqrt(B)+sqrt(C))^2 <= bound by integer squaring."""
    squares = [S.expand(z*S.conjugate(z)) for z in terms.values()]
    assert len(squares) <= 3 and all(u.is_integer and u >= 0 for u in squares)
    A, B, C = (squares + [0]*3)[:3]
    E = bound - A - B - C
    assert E >= 0 and E**2 >= 4*A*B
    # Square E - 2 sqrt(AB) >= 2 sqrt(C) (sqrt(A)+sqrt(B)).
    d = E**2 + 4*A*B - 4*C*(A+B)
    assert d >= 0 and d**2 >= (4*E + 8*C)**2 * A*B


def pf(M):
    if not M:
        return 1
    result = 0
    for j in range(1, len(M)):
        rest = [i for i in range(1, len(M)) if i != j]
        result += (-1)**(j+1)*M[0][j]*pf([[M[i][k] for k in rest] for i in rest])
    return result


def chiral(rows, s, sigma):
    """Direct source Pfaffian vs paired minors on complete zero saturation."""
    z0, z1, z2 = S.symbols("z0 z1 z2")
    # Two equal positive marks and one unit mark, with s kernel lines.
    marks = [z0]*s + [z1, z1, z2]
    T = S.Matrix(paired(rows))
    J = S.Matrix([[0, 1], [-1, 0]])
    C = S.diag(*[sigma*z*J for z in marks])
    lhs = S.expand(pf((T*C*T.T).tolist())).coeff(z0, s)
    rhs = 0
    for lines in combinations(range(s, len(marks)), len(rows)-s):
        cols = slots(list(range(s)) + list(lines))
        m = det(T[:, cols])
        assert m.is_integer and m >= 0
        rhs += m*prod(marks[j] for j in lines)
    assert S.expand(lhs - sigma**len(rows)*rhs) == 0
    assert rhs != 0


def run():
    rng = Random(1655)

    def randrows(n, m):
        return [[rng.randint(-1, 1) + S.I*rng.randint(-1, 1)
                 for _ in range(m)] for _ in range(n)]

    checks = 0
    for s, l, kap in product(product(range(2), repeat=2), range(3), [(16, 9), (16, 16)]):
        # As in check_rows.py, kap is 12 times kappa, used homogeneously.
        rows = [randrows(2*m+l, 2*(m+len(kap))) for m in s]
        x = []
        for h in (0, 1):
            c1, c, c2 = [coeff(rows[h], s[h], b)
                         for b in ([1]*len(kap), kap, [z*z for z in kap])]
            x.append(sum(c[i]*c[j] for i, j in product(range(len(c)), repeat=2) if i+j == l))
            for j in range(len(c)):
                assert c[j]**2 <= c1[j]*c2[j]
                assert c2[j] == word(rows, h, s, kap, s[h]+j, s[1-h]+j)
                checks += 1
        check_variation(centered(rows, s, kap), x[0]*x[1])
    print("R1-R3 on 24 Gaussian-integer fixtures,", checks, "positive word tests.")
    signed = 0
    for s in range(4):
        for r in range(max(s, 1), 4):
            rows = randrows(r, 2*(s+3))
            for sign in [-1, 1]:
                chiral(rows, s, sign)
                signed += 1
    print("Chiral source-order Pfaffian matches all marked paired minors in", signed, "tests.")


if __name__ == "__main__":
    run()
