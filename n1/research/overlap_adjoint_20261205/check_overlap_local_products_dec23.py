"""Exact finite tests for the overlap local products and marked variation.

The common finite slot algebra is at Wilson commit aa568f2e3f3abb8293661efb45f031b9dd17ff32.
This script supplies the positive-exponent signs, original charge convention and
half-overlap tests. It does not verify any probabilistic or analytic estimate.
"""

from itertools import product
from pathlib import Path
from runpy import run_path

from sympy import Matrix, Rational, diag, eye, kronecker_product, zeros

work = Path(__file__).resolve().parents[1] / "november_majorana_transfer_20261201"
common = run_path(str(work / "check_wilson_local_products_dec23.py"))
check = common["check"]


def original_basis():
    e = Matrix([[0, 1], [-1, 0]])
    chir = diag(1, 1, -1, -1)
    c = -kronecker_product(eye(2), e) * chir
    check("literal charge", c == diag(-e, e) and c.inv() == -c)
    for u, j in product(range(-6, 7), range(1, 9)):
        # A real spinJ-compatible normal block on the half-overlap circle.
        x, y, m = Rational(u**2, 1 + u**2), Rational(u, 1 + u**2), Rational(j, 8)
        d = x * eye(4) + y * kronecker_product(e, eye(2))
        q = m * eye(4) + (1 - m) * d
        check("GW", d.T * d == (d + d.T) / 2)
        check("chir", chir * q * chir == q.H)
        check("complete skew", q.T * c == c * q)
        inv = q.inv()
        check(
            "positive real part",
            (inv + inv.H) == 2 * inv[0, 0] * eye(4) and inv[0, 0] >= 1,
        )
        check("site crossing", 3 * (inv.H * inv).trace() / 2 >= 6)
        if j == 8:
            check("endpoint equality", 3 * (inv.H * inv).trace() / 2 == 6)
        # Differentiate the truncated inverse under an independent
        # noncommuting kernel direction. Test the full ordered sum.
        h = Matrix([[1, 0, 0, 2], [1, 1, -1, 0], [2, 0, 1, 0], [0, 1, 0, 0]]) * (1 - m)
        rho = eye(4) - q * q.H
        drho = -h * q.H - q * h.H
        # The true circle gives scalar rho here. Use a nonnormal perturbed
        # fixture as well to detect missing derivative positions.
        for a, b in [(q, h), (q + h / 7, h)]:
            r = eye(4) - a * a.H
            dr = -b * a.H - a * b.H
            if a == q:
                check("true marked kernel", r == rho and dr == drho)

            # Dual numbers as upper triangular blocks. Adjoint acts on the
            # coefficient matrices separately.
            def dual(s, ds):
                return s.row_join(ds).col_join(zeros(4).row_join(s))

            dprod = dual(a, b) * dual(a.H, b.H)
            rdual = eye(8) - dprod
            sign = (
                -dual(a.H, b.H)
                * sum((rdual**i for i in range(4)), zeros(8))
                * dual(-c, zeros(4))
            )
            marked = -(
                b.H * sum((r**i for i in range(4)), zeros(4))
                + a.H
                * sum(
                    (
                        r**k * dr * r ** (i - 1 - k)
                        for i in range(1, 4)
                        for k in range(i)
                    ),
                    zeros(4),
                )
            ) * (-c)
            check("marked Neumann polynomial", sign[:4, 4:] == marked)
            check(
                "marked skew part",
                ((marked - marked.T) / 2).T == -(marked - marked.T) / 2,
            )
            if j == 8:
                check("mass one derivative", marked == zeros(4))
            elif a != q:
                check("noncommuting derivative", r * dr != dr * r)


if __name__ == "__main__":
    original_basis()
    common["run"](-1, 2)
