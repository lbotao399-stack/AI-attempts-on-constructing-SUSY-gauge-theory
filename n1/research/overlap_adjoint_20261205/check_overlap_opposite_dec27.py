"""Finite regressions for overlap_opposite_calibration_dec27.md.

Issue 305. Operator Li Botao. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
These rational identities do not test interacting limits or the lifting estimates.
"""

from fractions import Fraction as Q
from itertools import combinations, product


def characters():
    """Use the field characters and dual passive signs, including both outputs."""
    signs = (1, -1)
    cases = 0
    for pairs, letters, differences in product(range(3), range(5), range(5)):
        twice_weight = 4*pairs + 3*letters + 2*differences
        for spins in product(signs, repeat=letters):
            inversion = (-1)**(differences + spins.count(-1))
            assert inversion * (1j)**(-sum(spins) % 4) == (1j)**(twice_weight % 4)
            cases += 1

    # Only lambda = 0,1/2 can have a leading reading for this birth.
    controls = 0
    for output in signs:
        for n in range(7):
            for weights in product((6, 7, 8), repeat=n):
                deficit = sum(8 - w for w in weights)
                if deficit > 1:
                    continue
                birth = output * 1j**(sum(weights) % 4)
                for passive in signs:
                    reading = passive * (-1j if deficit else 1)
                    assert (birth == reading) == (passive == output)
                    controls += 1

    # Check row-block preservation of m_0 by the two separate characters.
    retained = []
    for row, col, passive, active in product(range(4), repeat=4):
        sigma, chi, tau, psi = (signs[i//2] for i in (row, col, passive, active))
        charge = (chi - psi) % 4 == 0
        inversion = (tau*sigma)*tau*chi == tau*psi
        assert (charge and inversion) == (sigma == tau and chi == psi)
        if charge and inversion:
            retained.append((row, col, passive, active))
    assert len(retained) == 64
    print(f"{cases} field characters, {controls} allowed/forbidden tests, "
          f"{len(retained)}/256 spin map entries retained")


def solve(a, b):
    """Solve A X = B by exact row reduction. Fail on any missing pivot."""
    n = len(a)
    m = [list(map(Q, x+y)) for x, y in zip(a, b, strict=True)]
    assert all(len(x) == n for x in a)
    for i in range(n):
        p = next(j for j in range(i, n) if m[j][i])
        m[i], m[p] = m[p], m[i]
        m[i] = [x / m[i][i] for x in m[i]]
        for j in range(n):
            if i != j and m[j][i]:
                m[j] = [x - m[j][i]*y for x, y in zip(m[j], m[i], strict=True)]
    return [row[n:] for row in m]


def times(a, b):
    cols = list(zip(*b, strict=True))
    return [[sum(x*y for x, y in zip(row, col, strict=True)) for col in cols]
            for row in a]


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def detector():
    # Away from zero, take x=(3,4,0,0). The Maxwell two-form two-point
    # tensor comes from the Hessian of 1/|x|^2. Suppress overall scalars.
    p = [3, 4, 0, 0]
    planes = list(combinations(range(4), 2))
    eye = identity(4)
    h = [[25*eye[i][j] - 4*p[i]*p[j] for j in range(4)] for i in range(4)]
    f = [[h[i][k]*eye[j][l] - h[i][l]*eye[j][k]
          - h[j][k]*eye[i][l] + h[j][l]*eye[i][k]
          for k, l in planes] for i, j in planes]
    assert times(f, f) == [[2500*x for x in row] for row in identity(6)]
    # Euclidean Clifford contraction on that plane, before the invertible C.
    s = [[0, 0, 3, -4], [0, 0, 4, 3], [3, 4, 0, 0], [-4, 3, 0, 0]]
    assert times(s, s) == [[25*x for x in row] for row in eye]
    indices = list(product(range(6), range(4)))
    gram = [[f[i][j]*s[a][b] for j, b in indices] for i, a in indices]
    # Give the test two distinct dense changes of frame.
    left = [[int(i == j)+i+1 for j in range(24)] for i in range(24)]
    right = [[int(i == j)-j-1 for j in range(24)] for i in range(24)]
    matrix = times(times(left, gram), right)
    assert times(matrix, solve(matrix, identity(24))) == identity(24)
    g = [[Q(3*i+2, 5*j+7) + i*j for j in range(4)] for i in range(4)]
    # A nontrivial m_0 with all symmetry-permitted entries represented.
    m = [[g[i][j] + sum(Q(1+i+2*j+3*k+5*l, 500)*g[k][l]
                       for k, l in product(range(4), repeat=2)
                       if i//2 == k//2 and j//2 == l//2)
          for j in range(4)] for i in range(4)]
    assert g != m
    count = 0
    for plane in range(6):
        for a in range(4):
            observed = [[sum(row[4*plane+b]*m[a][b] for b in range(4))]
                        for row in matrix]
            answer = solve(matrix, observed)
            assert answer == [[m[a][b] if j == plane else 0] for j, b in indices]
            count += 1
    print(f"24 by 24 rational matrix invertible, {count} single-row recoveries")


if __name__ == "__main__":
    characters()
    detector()
