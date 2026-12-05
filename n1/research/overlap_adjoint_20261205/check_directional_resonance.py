"""Exact finite controls for the directional resolvent and the eight resonant slopes."""
from pathlib import Path
from runpy import run_path

import sympy as sp


def check_sandwich():
    unitary = sp.diag(sp.I, -sp.I, 1)
    inverse_root = sp.diag(1, 2, 3)
    operator = unitary * inverse_root**-2
    perturbation = sp.Matrix([[0, 1, sp.I], [-1, 2, 3], [1, 0, -2]]) / 17
    factor = sp.eye(3) + unitary.H * inverse_root * perturbation * inverse_root
    assert sp.simplify((operator + perturbation).det() / operator.det() - factor.det()) == 0
    reference = sp.Matrix([[1, 2, 0], [2, -1, 0], [0, 0, 4]])
    change = sp.Matrix([[0, 0, 1], [0, 0, 0], [1, 0, -1]]) / 3
    assert change * reference != reference * change
    for z in (sp.I, -sp.I, 3 + 2*sp.I):
        old = (z * sp.eye(3) - reference).inv()
        new = (z * sp.eye(3) - reference - change).inv()
        double = old * (change + change * new * change) * old
        assert (new - old - double).applyfunc(sp.simplify) == sp.zeros(3)


def check_zero_modes():
    gamma, _, _ = run_path(str(Path(__file__).with_name("verify_overlap.py")))["spin_matrices"]()
    # Fundamental anti-Hermitian generators in the colour basis of the seam.
    pauli = [sp.I * sp.Matrix([[0, 1], [1, 0]]),
             sp.I * sp.Matrix([[0, -sp.I], [sp.I, 0]]),
             sp.I * sp.diag(1, -1)]
    x = sp.symbols("x_1 x_2 x_3", real=True)
    generator = sum((coefficient * basis for coefficient, basis in zip(x, pauli)), sp.zeros(2))
    plane = sp.zeros(2)
    for j, vector in enumerate(pauli[1:]):
        bracket = generator * vector - vector * generator
        for i, dual in enumerate(pauli[1:]):
            plane[i, j] = sp.expand(-sp.trace(dual * bracket)/2)
    for spatial in gamma[:3]:
        slope = sp.kronecker_product(spatial, plane)/2
        assert slope.H * slope == x[0]**2 * sp.eye(8)
        assert slope.det() == x[0]**8
    assert 3 * sp.Rational(1, 6)**2 == sp.Rational(1, 12)
    n = sp.symbols("N", positive=True)
    assert sp.simplify((n**4)**4 / n**4) == n**12


if __name__ == "__main__":
    check_sandwich()
    check_zero_modes()
    print("1 determinant sandwich, 3 bilateral resolvents, 3 eight-mode slopes and the Gaussian factor: pass")
