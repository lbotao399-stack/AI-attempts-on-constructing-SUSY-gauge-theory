"""Exact finite algebra checks for chiral Wick powers in the donor spin frame."""
from pathlib import Path
import runpy

import sympy as sp


def main():
    packet = Path(__file__).resolve().parent
    spin_matrices = runpy.run_path(str(packet / "verify_overlap.py"))["spin_matrices"]
    pfaffian = runpy.run_path(str(packet / "axial_continuation_check.py"))["pfaffian"]
    gamma, chir, spin_j = spin_matrices()
    identity = sp.eye(8)
    charge = sp.kronecker_product(spin_j.inv() * chir, sp.eye(2))
    right = sp.kronecker_product((sp.eye(4) + chir) / 2, sp.eye(2))
    left = identity - right
    mixing = sp.kronecker_product(gamma[3], sp.Matrix([[0, 1], [-1, 0]]))
    regular = (identity + 2 * mixing).inv()
    accidental = sp.diag(0, 1, 0, 1, 0, 1, 0, 1)
    s, t, u, v = sp.symbols("s t u v")

    def mixed_polynomial(operator):
        # First form the raw source polynomial, including at zero vacuum.
        raw = pfaffian(charge * (operator + s * right + t * left))
        centered = raw.subs({s: u / (1 - u), t: v / (1 - v)})
        return sp.Poly(sp.cancel((1 - u)**2 * (1 - v)**2 * centered), u, v)

    for operator, expected in (
        (regular, (1 + 4*u*v)**2 / 25),
        (accidental, u*v),
        (left, u**2),
        (right, v**2),
    ):
        assert operator + operator.H == 2 * operator.H * operator
        assert mixed_polynomial(operator) == sp.Poly(expected, u, v)
        massive = (identity + 2 * operator) / 3
        positive_mass = mixed_polynomial(massive)
        assert all(coefficient >= 0 for coefficient in positive_mass.coeffs())
        for first, second in ((1, 0), (1, 1), (2, 3)):
            weight = first * right + second * left
            value = positive_mass.eval({u: first, v: second})
            expected_square = (identity + (massive.inv() - identity) * weight).det()
            assert value**2 == pfaffian(charge * massive)**2 * expected_square
    print("Four raw massless Wick polynomials and twelve massive determinant identities passed.")


if __name__ == "__main__":
    main()
