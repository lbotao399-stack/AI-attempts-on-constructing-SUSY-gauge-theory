"""Regression for index-response.md and three-readings.md, synthetic data only."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from axial_inversion import (Q, add, compress, eye, matrix, pair_maps,
                             product, solve, ward, zero)


def block(a, rows, cols):
    return [[a[i][j] for j in cols] for i in rows]


def check_column(d, axial, r, col, target):
    # Use d and F in an ambient space to form the exterior Ward data.
    # A final unmeasured direction contributes to the varied probe.
    n = len(d)
    j, p = eye(n) + zero(1, n), eye(n+1)[:n]
    ambient = [row+[row[0]] for row in d] + zero(1, n+1)
    assert product(ambient, ambient) == zero(n+1, n+1)
    full = [row+[0] for row in axial] + [[Q(1, 5), 0, 0, 0, Q(2, 5), 0, 3]]
    k = compress(p, ward(ambient, full), j)
    shift = add(full, eye(n+1), -r)
    exterior = compress(p, ambient, product(shift, j))
    observed = add(k, exterior, -1)
    op = add(axial, eye(n), -(1+r))
    m = block(add(zero(n, n), op, -1), target, target)
    response = block(observed, target, [col])
    assert solve(m, response) == block(d, target, [col])
    return observed


def check_lift(m, k):
    # Columns: Y0 Y1 Z0 Z1 u w, with Y1 the possible second target.
    s, alpha = Q(1, m), Q(1, m*m)
    f, g, h = Q(-1, 3*m), Q(3, 5*m), Q(1, 7*m)
    p = Q(1, m**3)
    # Construct the *uncancelled* differential from its columns.
    d = zero(6, 6)
    d[2][0], d[1][0], d[5][0] = s, s*(g+h*f), s*h
    d[3][1], d[3][2], d[3][5] = alpha, -g*alpha, -f*alpha
    d[2][4], d[1][4], d[5][4] = p, p*(g+h*f)+k*f, p*h+k
    assert product(d, d) == zero(6, 6)
    i, pi = pair_maps(*[block(d, rows, cols)
                        for rows, cols in (([2, 3], [0, 1]), ([4, 5], [0, 1]),
                                           ([2, 3], [4, 5]))])
    assert compress(pi, d, i) == [[0, 0], [k, 0]]
    assert i[0][0] == -p/s and i[1][1] == f
    assert product(d, i) == product(i, [[0, 0], [k, 0]])
    axial = zero(6, 6)
    for a, b in enumerate((3, 0, 4, 1, 7, 4)):
        axial[a][a] = Q(b)
    axial[5][1], axial[1][5] = Q(1, 11*m), Q(-1, 13*m)
    response = check_column(d, axial, 7, 4, [1, 2, 5])
    b = product(response, i)[5][0]
    den = add(i, product(axial, i), Q(-1, 8))[5][1]*8
    assert den == 4-f*axial[5][1]
    assert b/den == k
    # Omitting the pair correction can fake a nonzero result.
    assert response[5][4]/den != k
    assert abs(den-4) <= Q(1, m*m)


def check_plateau():
    # Profile charges in units of the index (before division by four).
    count = 0
    for sector in (-8, -4, 0, 4, 8):
        for qout in range(-10, 11):
            qin = sector-qout
            for sigma in (-1, 1):
                for inside in (Q(-11, 7), Q(13, 3)):
                    outside = sector-inside
                    for a in (0, 5, 7):
                        assert sigma*(outside-qout)-a == sigma*(qin-inside)-a
                        count += 1
    return count


if __name__ == "__main__":
    for m in (3, 4, 7, 19, 167, 1031):
        for base in (-5, 0, 11):
            check_lift(m, Q(base, m**6))
    print("Index response: 18 filtered columns and", check_plateau(),
          "plateau identities passed")
