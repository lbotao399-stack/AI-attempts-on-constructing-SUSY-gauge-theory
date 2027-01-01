"""Use the existing detector on the translation obstruction, no Q recalc."""
from fractions import Fraction as Q
import json
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from axial_inversion import add, eye, matrix, product, solve, zero


def detector():
    path = Path(__file__).with_name("detector.json")
    entries = json.loads(path.read_text())["functional"]["2"]
    row = {tuple(map(tuple, key)): Q(s) for s, key in entries}
    assert len(row) == 2
    ghost = [("ch1", i, j) for i, j in ((0, 1), (0, 2), (1, 0), (1, 1), (2, 0))]
    hits = []
    for k, (_, i, j) in enumerate(ghost):
        word = [("bh1", 0, 0), ("bh1", i, j)] + ghost[:k]+ghost[k+1:]
        if tuple(word) in row:
            hits.append((k, (-1)**k*row[tuple(word)]))
    assert hits == [(0, Q(-1, 16))]


def signs():
    # p_i increments the jet. i_zj(c_A) = A_j b_(A-e_j) at zero.
    for i in range(2):
        for j in range(2):
            for a in range(13):
                for b in range(13-a):
                    old = [a, b]
                    new = old.copy()
                    new[i] += 1
                    assert old[j]-new[j] == -int(i == j)


def matrices(n):
    # Three moving pair blocks and an isolated line. In this ordering
    # d has lower-left block diag(1/alpha, s/alpha, 1).
    a, s = Q(1, n**3), Q(1, n)
    basis = eye(7)
    for i in range(7):
        for j in range(i):
            basis[i][j] = Q(i+2*j, n+i)
    inv = solve(basis, eye(7))
    d, h, hinf = zero(7, 7), zero(7, 7), zero(7, 7)
    for k, x in enumerate((1/a, s/a, Q(1))):
        d[k+3][k] = x
        h[k][k+3] = 1/x
    hinf[2][5] = Q(1)
    assert max(abs(x) for r in add(h, hinf, -1) for x in r) == a/s
    d, h = [product(product(basis, y), inv) for y in (d, h)]
    e = matrix([[v[-1]] for v in basis])
    pi = [inv[-1]]
    assert product(d, d) == zero(7, 7)
    assert product(pi, d) == zero(1, 7)
    assert product(pi, e) == eye(1)
    assert add(product(d, h), product(h, d)) == add(eye(7), product(e, pi), -1)
    cycle = product(basis, [[0], [0], [0], [n], [-1], [3], [0]])
    assert product(d, product(h, cycle)) == cycle


if __name__ == "__main__":
    detector()
    signs()
    for n in range(3, 50):
        matrices(n)
    print("Translation obstruction: single surviving detector coordinate and 47 inverse checks passed")
