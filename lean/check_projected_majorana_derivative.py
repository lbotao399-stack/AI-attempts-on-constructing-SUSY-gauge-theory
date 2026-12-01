"""Exact source-matched tests of the double-null link derivative."""

from sympy import Matrix, Rational, diag, eye, kronecker_product, zeros
from functools import lru_cache


def pf(matrix):
    assert matrix.T == -matrix

    @lru_cache(None)
    def expand(indices):
        if not indices:
            return 1
        i, *others = indices
        return sum(
            (-1)**j * matrix[i, k] * expand(tuple(others[:j] + others[j + 1:]))
            for j, k in enumerate(others) if matrix[i, k] != 0
        )

    return expand(tuple(range(matrix.rows)))


def pf_derivative(matrix, tangent):
    total = 0
    for i in range(matrix.rows):
        for j in range(i + 1, matrix.rows):
            if not tangent[i, j]:
                continue
            keep = [k for k in range(matrix.rows) if k not in (i, j)]
            total += (-1)**(i + j + 1) * tangent[i, j] * pf(matrix.extract(keep, keep))
    return total


def border(a, x, h):
    return a.row_join(x).col_join((-x.T).row_join(h))


def run():
    # Same real sine/cosine modes and block convention as fermion_refinement.py.
    charge = zeros(2).row_join(eye(2)).col_join((-eye(2)).row_join(zeros(2)))
    cf, cs = [kronecker_product(eye(n), charge) for n in (3, 2)]
    gamma = diag(1, 1, -1, -1)
    dirac = kronecker_product(Matrix([[0, 0, 0], [0, 0, 1], [0, -1, 0]]), gamma)
    b = kronecker_product(Matrix([[Rational(1, 2), Rational(1, 3), 0],
                                 [Rational(1, 2), 0, Rational(1, 3)]]), eye(4))
    g = (dirac + 2 * b.T * b).inv()
    d = 2 * eye(8) - 4 * b * g * b.T
    a = cs * d
    assert a.rank() == 4 and a.T == -a

    z = Matrix.hstack(*a.nullspace())
    psi = 2 * g * b.T * z
    assert dirac * psi == zeros(12, 4) and b * psi == z
    assert z.T * cs * b * g == psi.T * cf / 2

    # Fixed ordered kinetic basis: a complement, then the null vectors.
    span = z
    complement = []
    for e in eye(8).columnspace():
        enlarged = span.row_join(e)
        if enlarged.rank() > span.rank():
            complement.append(e)
            span = enlarged
    basis = Matrix.hstack(*complement, z)
    assert basis.det() != 0

    u, v = eye(12)[:, 0].T, eye(12)[:, 1]
    x = (2 * u * g * b.T).T.row_join(2 * cs * b * g * v)
    h = Matrix([[0, (u * g * v)[0]], [-(u * g * v)[0], 0]])
    assert z.T * x == (u * psi).T.row_join(psi.T * cf * v)
    m = border(basis.T * a * basis, basis.T * x, h)
    assert pf(m) == 0

    # Lift the two null coordinates not selected by the source columns.
    null_rows = [j for j in range(4) if (z.T * x)[j, 0] or (z.T * x)[j, 1]]
    other = [j for j in range(4) if j not in null_rows]
    assert len(null_rows) == len(other) == 2
    tangent_form = zeros(12)
    i, j = other
    tangent_form[i, j], tangent_form[j, i] = 5, -5
    dirac_dot = cf.inv() * tangent_form

    results = []
    for amp in (0, 1, -2):
        b_dot = amp * kronecker_product(Matrix([[1, 2, -1], [2, -1, 1]]), eye(4))
        g_dot = -g * (dirac_dot + 2 * b_dot.T * b + 2 * b.T * b_dot) * g
        d_dot = -4 * (b_dot * g * b.T + b * g_dot * b.T + b * g * b_dot.T)
        a_dot = cs * d_dot
        assert z.T * a_dot * z == psi.T * cf * dirac_dot * psi
        # Extraneous derivatives deliberately nonzero.
        x_dot = Matrix(8, 2, lambda r, c: amp * (2 + r - 3*c))
        h_dot = Matrix([[0, 7*amp], [-7*amp, 0]])
        m_dot = border(basis.T * a_dot * basis, basis.T * x_dot, h_dot)
        small = border(psi.T * cf * dirac_dot * psi, z.T * x, zeros(2))
        expected = pf((basis.T * a * basis)[:4, :4]) * pf(small)
        actual = pf_derivative(m, m_dot)
        assert actual == expected != 0
        results.append(actual)
    assert len(set(results)) == 1
    print("Corank-four projected derivative in the adapted basis:", results[0])
    print("All three sampler tangents and independent source/contact tangents agree.")


if __name__ == "__main__":
    run()
