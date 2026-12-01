"""Exact ultraviolet and finite Gaussian checks for the N=1 joint block.

The Clifford/color computation is symbolic at general curvature; it is not
a numerical momentum fit. The finite Gaussian controls verify normalization
and all Majorana determinant factors, not continuum existence.
"""

from itertools import product
from sympy import Matrix, Rational, I, eye, zeros, symbols, expand, kronecker_product
from sympy.physics.matrices import msigma


def epsilon(a, b, c):
    if len({a, b, c}) < 3:
        return 0
    return 1 if (a, b, c) in ((0, 1, 2), (1, 2, 0), (2, 0, 1)) else -1


def pfaffian(matrix):
    assert matrix == -matrix.T
    if not matrix.rows:
        return 1
    if matrix.rows == 2:
        return matrix[0, 1]
    result = 0
    for j in range(1, matrix.rows):
        indices = [k for k in range(1, matrix.rows) if k != j]
        result += (-1) ** (j + 1) * matrix[0, j] * pfaffian(matrix.extract(indices, indices))
    return expand(result)


def heat_coefficients():
    gamma = [kronecker_product(msigma(2), msigma(j)) for j in (1, 2, 3)]
    gamma.append(kronecker_product(msigma(1), eye(2)))
    adjoint = [Matrix(3, 3, lambda b, c: epsilon(b, a, c)) for a in range(3)]
    for a, b in product(range(3), repeat=2):
        assert (adjoint[a] * adjoint[b]).trace() == (-2 if a == b else 0)
    for a, b, c in product(range(3), repeat=3):
        assert (adjoint[a] * (adjoint[b] * adjoint[c] + adjoint[c] * adjoint[b])).trace() == 0

    curvature = [[zeros(3) for _ in range(4)] for _ in range(4)]
    independent = []
    for mu in range(4):
        for nu in range(mu + 1, 4):
            coefficients = symbols(f"F{mu}{nu}_0:3")
            independent.extend(coefficients)
            curvature[mu][nu] = sum((coefficient * generator for coefficient, generator in zip(coefficients, adjoint)), zeros(3))
            curvature[nu][mu] = -curvature[mu][nu]

    curvature_trace = expand(sum((curvature[mu][nu] * curvature[mu][nu]).trace() for mu, nu in product(range(4), repeat=2)))
    assert expand(curvature_trace + 4 * sum(value**2 for value in independent)) == 0
    vector_endomorphism = Matrix(12, 12, lambda i, j: 2 * curvature[i // 3][j // 3][i % 3, j % 3])
    spin_endomorphism = zeros(12)
    for mu, nu in product(range(4), repeat=2):
        gamma_commutator = (gamma[mu] * gamma[nu] - gamma[nu] * gamma[mu]) / 2
        spin_endomorphism += Rational(1, 2) * kronecker_product(gamma_commutator, curvature[mu][nu])
    vector_square = expand((vector_endomorphism**2).trace())
    spin_square = expand((spin_endomorphism**2).trace())
    assert expand(vector_square + 4 * curvature_trace) == 0
    assert expand(spin_square + 2 * curvature_trace) == 0

    vector_a4 = expand(Rational(4, 12) * curvature_trace + vector_square / 2)
    ghost_a4 = curvature_trace / 12
    majorana_squared_a4 = expand(Rational(4, 12) * curvature_trace + spin_square / 2)
    assert expand(vector_a4 + Rational(5, 3) * curvature_trace) == 0
    assert expand(majorana_squared_a4 + Rational(2, 3) * curvature_trace) == 0
    weighted = expand(vector_a4 / 2 - ghost_a4 - majorana_squared_a4 / 4)
    assert expand(weighted + Rational(3, 4) * curvature_trace) == 0
    # Divide the heat coefficient by 16*pi^2, reverse its sign for log det,
    # and use tr_ad(Omega^2)=-2 <F,F>. These constants omit pi^(-2).
    gamma_log = -(-Rational(3, 4)) * (-2) / 16
    counterterm_inverse_coupling_log_squared = -4 * gamma_log
    beta_cubic = -counterterm_inverse_coupling_log_squared
    assert gamma_log == -Rational(3, 32)
    assert counterterm_inverse_coupling_log_squared == Rational(3, 8)
    assert beta_cubic == -Rational(3, 8)
    print("General SU(2) curvature: all 18 independent curvature entries retained.")
    print("tr_ad(T_a T_b) = -2 delta_ab; all 27 cubic anomaly traces vanish.")
    print("a4 / tr_ad(F_mu_nu F_mu_nu): vector=-5/3, ghost=1/12, squared Majorana=-2/3")
    print("Determinant weights: vector=1/2, ghost=-1, squared Majorana=-1/4")
    print("Weighted coefficient: -5/6 - 1/12 + 1/6 = -3/4")
    print("SU(2): b0 = 3 * 2 = 6; coefficient of g^3 in beta = -3/(8*pi^2)")
    print("Coefficient of hbar*log(Lambda^2/mu^2) in bare inverse coupling = 3/(8*pi^2)")


def gaussian_blocking():
    kinetic = Matrix.diag(2, 3, 5, 7, 11)
    block = Matrix([[1, 0, 2, -1, 1], [0, 1, 1, 2, -1]]) / 3
    inverse_width = Matrix.diag(2, 3)
    fine = kinetic + block.T * inverse_width * block
    coarse = inverse_width - inverse_width * block * fine.inv() * block.T * inverse_width
    finite_ratio = (eye(2) + inverse_width * block * kinetic.inv() * block.T).det()
    assert fine.det() / kinetic.det() == finite_ratio
    assert fine.det() * coarse.det() == kinetic.det() * inverse_width.det()
    print("Bosonic finite-rank determinant ratio:", finite_ratio)
    print("Bosonic fine/coarse normalization identity passed exactly.")

    skew = Matrix([[0, 1], [-1, 0]])
    fermion_kinetic = kronecker_product(Matrix.diag(2, 3, 5), skew)
    odd_width = kronecker_product(Matrix.diag(7, 11), skew)
    odd_block = Matrix([[1, 0, 1, 2, 0, 1], [0, 1, 0, 1, -1, 0], [1, 1, 0, 0, 1, 0], [0, 1, 1, 0, 0, 1]]) / 3
    fermion_fine = fermion_kinetic + odd_block.T * odd_width * odd_block
    fermion_coarse = odd_width - odd_width * odd_block * fermion_fine.inv() * odd_block.T * odd_width
    assert fermion_coarse == -fermion_coarse.T
    assert pfaffian(fermion_fine) * pfaffian(fermion_coarse) == pfaffian(fermion_kinetic) * pfaffian(odd_width)
    print("Majorana fine Pfaffian:", pfaffian(fermion_fine))
    print("Majorana coarse Pfaffian:", pfaffian(fermion_coarse))
    print("Majorana fine/coarse product:", pfaffian(fermion_fine) * pfaffian(fermion_coarse))
    print("Majorana normalization and antisymmetry passed exactly.")


if __name__ == "__main__":
    heat_coefficients()
    gaussian_blocking()
