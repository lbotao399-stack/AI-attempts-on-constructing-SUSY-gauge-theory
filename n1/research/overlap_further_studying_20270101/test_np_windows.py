"""Exact checks on compressed Gram inverses, outstanding reads, and ordered jets."""

from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from axial_inversion import add, eye, matrix, product, solve, zero
from lift_ranks import transpose, positive


def sub(A, I):
    return [[A[i][j] for j in I] for i in I]


def inv(A):
    return solve(A, eye(len(A)))


def maxnorm(A):
    return max(sum(abs(x) for x in row) for row in A)


def scaled(A, c):
    return [[x*c for x in row] for row in A]


def own_windows(G, radius):
    n = len(G)
    T = zero(n, n)
    for i in range(n):
        I = [j for j in range(n) if abs(i-j) <= radius]
        V = inv(sub(G, I))
        for row, k in enumerate(I):
            T[k][i] = V[row][I.index(i)]
    return T


def checks():
    n = 8
    G = matrix([[5+i if i == j else -int(abs(i-j) == 1)
                 for i in range(n)] for j in range(n)])
    J = [[Q(2*i+1, 11)] for i in range(n)]
    V = inv(G)
    errors = []
    for r in range(n):
        T = own_windows(G, r)
        E = add(product(G, T), eye(n), -1)
        errors.append(maxnorm(E))
        assert all(E[i][j] == 0 for i in range(n) for j in range(n) if abs(i-j) <= r)
        assert add(T, V, -1) == product(V, E)
        C = scaled(add(T, transpose(T)), Q(1, 2))
        assert positive(C) == n
        mean = scaled(product(transpose(T), J), -1)
        w = add(product(G, mean), J)
        assert w == scaled(product(G, product(add(transpose(T), V, -1), J)), -1)
        if r == 1:
            assert T != transpose(T)
            assert w != add(J, product(G, product(T, J)), -1)
            I = [1, 2, 4]
            assert inv(sub(C, I)) != sub(inv(C), I)
    assert errors[-1] == 0 and all(x > y for x, y in zip(errors, errors[1:]))
    # Principal restriction must include crossing rows.
    L = matrix([[1, 0], [1, -1]])
    assert sub(product(transpose(L), L), [1]) == [[1]]
    assert sub(product(transpose(L[:1]), L[:1]), [1]) == [[0]]
    # Ordered resolvent derivatives for an affine Gram and two directions.
    A = matrix([[int(i == j)*(i+1) for j in range(n)] for i in range(n)])
    B = matrix([[int(abs(i-j) == 1) for j in range(n)] for i in range(n)])
    for k in range(1, n+1):
        for I in combinations(range(n), k):
            U = inv(sub(G, I))
            p = product(U, sub(A, I))
            q = product(U, sub(B, I))
            mixed = product(add(product(p, q), product(q, p)), U)
            rhs = add(product(sub(A, I), product(q, U)), product(sub(B, I), product(p, U)))
            assert product(sub(G, I), mixed) == rhs


def adaptive():
    # Conditional Gaussian regression model. Inspect Z0, then use one
    # of two overlapping lists. Even moments on each sign are half the
    # full ones. Each chosen pair has its own exact principal covariance.
    C = matrix([[2, 1, -1], [1, 4, 1], [-1, 1, 5]])
    assert positive(C) == 3
    local = Q()
    for i in (1, 2):
        S = sub(C, [0, i])
        precision = inv(S)
        wrong = sub(inv(C), [0, i])
        avg = lambda p: sum(product(p, S)[j][j] for j in range(2))/2
        assert avg(precision) == 1
        assert avg(wrong) > 1
        # Z0^2 Zi^2 by the conditional real law and the same marginal.
        regression = S[0][1]/S[0][0]
        variance = 1/precision[1][1]
        value = 3*regression**2*S[0][0]**2+variance*S[0][0]
        assert value == S[0][0]*S[1][1]+2*S[0][1]**2
        local += value/2
    assert local == 11


if __name__ == "__main__":
    checks()
    adaptive()
    print("8 window radii, 255 mixed derivatives and changing real read sets passed")
