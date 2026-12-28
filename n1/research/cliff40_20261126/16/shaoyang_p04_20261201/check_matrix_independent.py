"""Independent exact review of the moving-source-basis matching formula.

This checks symbolic algebra, not bounds for a Wilson gauge integral.
Reviewer: ChatGPT GPT-6 Astra Pro, independent_review.
"""
import sympy as s


def main():
    values = s.symbols("a b c d e f da db dc dd de df", real=True)
    a, b, c, d, e, f, da, db, dc, dd, de, df = values
    basis = s.Matrix([[a, b], [c, d]])
    dbasis = s.Matrix([[da, db], [dc, dd]])
    residual, dresidual = s.Matrix([e, f]), s.Matrix([de, df])
    row = basis.inv()[0, :]
    error = -(row * residual)[0]
    direct = sum(s.diff(error, x) * dx
                 for x, dx in zip((a, b, c, d, e, f),
                                  (da, db, dc, dd, de, df)))
    claimed = -(row * (dresidual - dbasis * basis.inv() * residual))[0]
    assert s.factor(direct - claimed) == 0

    u = s.symbols("u", real=True)
    transform = s.Matrix([[1, u], [0, 1]])
    basis = s.Matrix([[2 + u, 1 - u], [u, 3 + u]])
    residual = s.Matrix([u * u + 3 * u, u**3 - 2])
    covariant = residual.diff(u) - basis.diff(u) * basis.inv() * residual
    transformed_basis, transformed_residual = transform * basis, transform * residual
    transformed_covariant = (transformed_residual.diff(u)
                             - transformed_basis.diff(u)
                             * transformed_basis.inv() * transformed_residual)
    assert (transformed_covariant - transform * covariant).applyfunc(s.factor) == s.zeros(2, 1)

    cvec, tvec, svec = s.Matrix([1, 0]), s.Matrix([u, 1]), s.Matrix([-u, -2])
    row = s.Matrix.hstack(cvec, tvec).inv()[0, :]
    ward = -(row * svec)[0]
    actual = s.diff(ward, u).subs(u, 0)
    incomplete = -(row * svec.diff(u))[0].subs(u, 0)
    assert (s.factor(ward), actual, incomplete) == (-u, -1, 1)
    print("PASS: generic symbolic derivative, moving-frame covariance, slope -1 versus false +1")


if __name__ == "__main__":
    main()
