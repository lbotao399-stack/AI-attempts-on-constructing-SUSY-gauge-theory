"""Exact rational version of axial-inversion.md, eqs. (5)-(9).

Columns are inputs. F and G are already calibrated, G = K - E.
No path integral values or perturbative inputs are built in.
"""
from fractions import Fraction as Q


def matrix(rows):
    a = [list(map(Q, row)) for row in rows]
    if not a or not a[0] or any(len(r) != len(a[0]) for r in a):
        raise ValueError("need a nonempty rectangular array")
    return a


def zero(m, n):
    return [[Q(0)] * n for _ in range(m)]


def eye(n):
    return matrix([[int(i == j) for j in range(n)] for i in range(n)])


def product(a, b):
    if len(a[0]) != len(b):
        raise ValueError("incorrect inner dimension")
    cols = list(zip(*b, strict=True))
    return matrix([[sum(x*y for x, y in zip(row, col, strict=True))
                    for col in cols] for row in a])


def add(a, b, sign=1):
    return matrix([[x + sign*y for x, y in zip(r, s, strict=True)]
                   for r, s in zip(a, b, strict=True)])


def solve(a, b):
    """Solve a x = b with one or more right hand sides."""
    a, b = matrix(a), matrix(b)
    n = len(a)
    if len(a[0]) != n or len(b) != n:
        raise ValueError("bad linear system")
    rows = [r+s for r, s in zip(a, b)]
    for k in range(n):
        p = next((j for j in range(k, n) if rows[j][k]), None)
        if p is None:
            raise ValueError("singular matrix")
        rows[p], rows[k] = rows[k], rows[p]
        rows[k] = [x/rows[k][k] for x in rows[k]]
        for j in range(n):
            if j != k and rows[j][k]:
                rows[j] = [x-rows[j][k]*y for x, y in zip(rows[j], rows[k])]
    return [r[n:] for r in rows]


def pair_maps(c, ay, za):
    """Coordinate order Y,Z,A. For no pairs, use identity maps directly."""
    iz = solve(c, za)
    az = product(ay, solve(c, eye(len(c))))
    m, n = len(c), len(ay)
    if len(iz[0]) != n:
        raise ValueError("incompatible dimensions")
    section = add(zero(m, n), iz, -1) + zero(m, n) + eye(n)
    projection = [[Q(0)]*m + [-x for x in r] + s for r, s in zip(az, eye(n))]
    return section, projection


def compress(pi, a, i):
    return product(product(pi, a), i)


def ward(x, f):
    return add(add(x, product(x, f)), product(f, x), -1)


def lowering_system(grades, f, g, t0):
    n = len(grades)
    f, g, t0 = map(matrix, (f, g, t0))
    if any(len(a) != n or len(a[0]) != n for a in (f, g, t0)):
        raise ValueError("expected one row and column per jet")
    slots = []
    for i, (m, r) in enumerate(grades):
        for j, (k, s) in enumerate(grades):
            if t0[i][j] and (m != k or r != s+1):
                raise ValueError("incorrect diagonal grade")
            if k > m and (k-m) % 4 == 0 and r == s+1-(k-m):
                slots.append((i, j))
    b = add(g, ward(t0, f), -1)
    # Coefficient of Z_uv in (Z + ZF - FZ)_ij.
    a = [[int((i, j) == (u, v)) + (i == u)*f[v][j] - (v == j)*f[i][u]
          for u, v in slots] for i, j in slots]
    return slots, a, [[b[i][j]] for i, j in slots]


def recover(grades, f, g, t0, *, check_full=True):
    """Use only the projected system to solve. Check unused equations too."""
    slots, a, b = lowering_system(grades, f, g, t0)
    t = matrix(t0)
    if slots:
        for (i, j), (x,) in zip(slots, solve(a, b)):
            t[i][j] = x
    if check_full and (ward(t, f) != g or product(t, t) != zero(len(t), len(t))):
        raise ValueError("inconsistent Ward or nilpotence equations")
    return t
