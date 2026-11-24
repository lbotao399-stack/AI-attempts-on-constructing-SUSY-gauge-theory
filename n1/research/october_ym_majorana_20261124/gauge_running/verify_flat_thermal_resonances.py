"""Exact Clifford, Pfaffian, and harmonic-history checks for the thermal resonance."""

from fractions import Fraction as F
from itertools import combinations

import sympy as sp


def pfaffian(matrix):
    if not matrix.rows:
        return sp.Integer(1)
    value = 0
    for i in range(1, matrix.rows):
        if matrix[0, i] != 0:
            remaining = [k for k in range(1, matrix.rows) if k != i]
            value += (-1)**(i+1) * matrix[0, i] * pfaffian(matrix.extract(remaining, remaining))
    return value


def clifford_replay():
    spin_x = sp.Matrix([[0, 1], [1, 0]])
    spin_y = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    spin_z = sp.diag(1, -1)
    gammas = [sp.kronecker_product(spin_x, sigma) for sigma in (spin_x, spin_y, spin_z)]
    gammas.append(sp.kronecker_product(spin_y, sp.eye(2)))
    assert all(g * g == sp.eye(4) for g in gammas)
    assert all(g * h == -h * g for g, h in combinations(gammas, 2))
    charge = gammas[0] * gammas[2]
    assert charge.T == -charge and all((charge * g).T == charge * g for g in gammas)
    charge8 = sp.kronecker_product(charge, sp.eye(2))
    rotation = sp.Matrix([[0, -1], [1, 0]])
    s = sp.Symbol("s")
    means = sp.symbols("a0:4")
    gamma_mean = sum((g * a for g, a in zip(gammas, means)), sp.zeros(4))
    skew = charge8 * (s * sp.eye(8) + sp.kronecker_product(gamma_mean, rotation))
    assert skew.T == -skew
    exact = pfaffian(skew) / pfaffian(charge8)
    assert sp.expand(exact - (s**2 + sum(a**2 for a in means))**2) == 0


def harmonic_replay(depth):
    n = 3**depth
    # Residual i is h_i - 3 h_(i-1), while the prescribed h_depth vanishes.
    differences = sp.diag(*([-3] * depth))
    for i in range(depth - 1):
        differences[i, i+1] = 1
    volumes = sp.diag(*(81**(depth-1-i) for i in range(depth)))
    hessian = differences.T * volumes * differences
    variance = hessian.inv()[0, 0]
    assert variance == F(9 * (n**2 - 1), 8 * n**4)
    pin, contact = F(2, n-1), F(n-1, 2*n)
    ratio = (pin/contact)**4 / (24 * variance**2)
    assert ratio == F(2048 * n**12, 243 * (n-1)**10 * (n+1)**2)
    assert (pin <= F(1, 2592)) == (depth >= 8)


if __name__ == "__main__":
    clifford_replay()
    for j in range(1, 10):
        harmonic_replay(j)
    print("PASS: exact symbolic eight-coordinate Pfaffian, four Clifford directions, harmonic Hessian inverse and normalized resonant coefficient through depth nine.")
