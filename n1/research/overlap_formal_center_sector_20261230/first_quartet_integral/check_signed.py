"""Exact fixtures for signed.md in paired spectral coordinates.

These evaluate the source Pfaffian and the Gram formula separately.
No gauge average, continuum estimate or floating-point test is used.
"""
from itertools import combinations
import random

from sympy import I, Matrix, Rational, diag, expand, symbols, zeros

rng = random.Random(1655005)
J = Matrix([[0, 1], [-1, 0]])
y = symbols('y')
ZERO = Rational(0)
weights = (Rational(12, 5), Rational(12, 5), Rational(3, 4))
full = (0, 1, 2)
low = (0, 1)


def JJ(n):
    return diag(*(J for _ in range(n))) if n else zeros(0, 0)


def rows(n, width):
    return Matrix(n, 2 * width,
                  lambda i, j: rng.randint(-2, 2) + I * rng.randint(-2, 2))


def stack(A):
    natural = A.conjugate() * JJ(A.cols // 2)
    return Matrix.vstack(*(v for k in range(A.rows)
                           for v in (A[k, :], natural[k, :])))


def det(A):
    return expand(A.applyfunc(expand).det(method="domain-ge"))


def pf(A):
    if not A.rows:
        return Rational(1)
    total = ZERO
    for k in range(1, A.rows):
        if A[0, k] == 0:
            continue
        rest = [i for i in range(1, A.rows) if i != k]
        total += (-1) ** (k+1) * A[0, k] * pf(A.extract(rest, rest))
    return expand(total)


def norm2(v):
    return expand((v.H * v)[0])


def sum_paired(A):
    """Quaternionic minor sum, independently checked against Gram."""
    total = ZERO
    for pair_ids in combinations(range(A.rows // 2), A.cols // 2):
        indices = [i for k in pair_ids for i in (2*k, 2*k+1)]
        minor = det(A.extract(indices, range(A.cols)))
        assert minor >= 0
        total += minor
    assert total**2 == det((A.H * A).applyfunc(expand))
    return total


def cross(which):
    return diag(*(J * (w if k in which else 0)
                  for k, w in enumerate(weights)))


def centered(A, B, h, chi, which):
    """Coefficient of the compulsory kernel top after dividing a^r p_*."""
    U = A[:, :2*h]
    L = A[:, 2*h:] * cross(which) * B.T
    M = (chi * y * U * JJ(h) * U.T).row_join(L)
    M = M.col_join((-L.T).row_join(zeros(B.rows))).applyfunc(expand)
    return pf(M).coeff(y, h)


def gram_cost(U, v):
    d = sum_paired(U)
    vn = -JJ(U.rows // 2) * v.conjugate()
    result = sum_paired(U.row_join(v).row_join(vn))
    if d == 0:
        assert result == 0
    else:
        orth = v if not U.cols else (v - U * (U.H * v) / d).applyfunc(expand)
        assert result == expand(d * norm2(orth))
        if U.cols:
            assert (U.H * orth).applyfunc(expand) == zeros(U.cols, 1)
    return result


def test_mixed():
    tests = pairs = deficient = filtered = 0
    for h in (0, 1):
        for chi in (-1, 1):
            for trial in range(3):
                A = rows(2*h+2, h + len(weights))
                B = rows(2, len(weights))
                if h and trial == 0:
                    A[:, :2] = zeros(A.rows, 2)
                    deficient += 1
                U = stack(A)[:, :2*h]
                F = stack(A)[:, 2*h:]
                costs = {}
                for which in (low, full):
                    raw = centered(A, B, h, chi, which)
                    V = (F * cross(which) * B.T).applyfunc(expand)
                    original = U.row_join(V)[::2, :]
                    assert raw == -chi**h * det(original)
                    for j in range(2):
                        expected = gram_cost(U, V[:, j])
                        total = ZERO
                        for ids in combinations(range(A.rows), h+1):
                            AA = stack(A.extract(ids, range(A.cols)))
                            BB = stack(B[j, :])
                            signed = -chi**h * centered(AA, BB, h, chi, which)
                            assert signed >= 0
                            total += signed
                            pairs += 1
                        assert total == expected
                        costs[j, which] = total
                    lhs = expand(raw * raw.conjugate())
                    assert lhs <= costs[0, which] * costs[1, which]
                    tests += 1
                for j in range(2):
                    v = (F * (cross(full)-cross(low)) * B[j, :].T).applyfunc(expand)
                    d = gram_cost(U, v)
                    c, e = costs[j, full], costs[j, low]
                    # |sqrt(c)-sqrt(e)| <= sqrt(d), exactly by squaring.
                    assert c + e <= d or (c + e - d)**2 <= 4*c*e
                    filtered += 1
    return tests, pairs, deficient, filtered


def test_kernel():
    tests = 0
    for r in (2, 3):
        for plus in range(r+1):
            for trial in range(4):
                signs = []
                raw = Rational(1)
                bound = Rational(1)
                for size, chi in ((plus, 1), (r-plus, -1)):
                    if not size:
                        continue
                    A = rows(2*size, size)
                    if trial == 0:
                        A[0, :] = A[1, :]
                    part = pf((chi * A * JJ(size) * A.T).applyfunc(expand))
                    assert part == chi**size * det(A)
                    raw *= part
                    signs.append(chi**size)
                    bound *= sum_paired(stack(A))
                assert expand(raw * raw.conjugate()) <= bound**2
                assert all(x in (-1, 1) for x in signs)
                tests += 1
    return tests


if __name__ == "__main__":
    n, m, k, f = test_mixed()
    print(f"Mixed coefficients {n}, signed paired words {m}")
    print(f"Deficient kernel stacks {k}, filter comparisons {f}")
    print(f"Kernel-only coefficients {test_kernel()}")
