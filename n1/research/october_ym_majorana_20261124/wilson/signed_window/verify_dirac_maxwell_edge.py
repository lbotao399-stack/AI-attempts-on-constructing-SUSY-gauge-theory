"""Exact spin, color, and momentum identities in the Wilson Maxwell box estimates."""
from itertools import combinations
from sympy import I, Matrix, MatrixBase, Rational, diag, eye, kronecker_product, simplify, symbols, zeros


def equal(left, right):
    if isinstance(left, MatrixBase):
        assert (left - right).applyfunc(simplify).is_zero_matrix
    else:
        assert simplify(left - right) == 0


def check_scalar_polynomials(dimension):
    squares = symbols(f"x:{dimension}", positive=True)
    wilson = 2 * sum(squares)
    dirac_squared = wilson**2 + 4 * sum(x * (1 - x) for x in squares)
    transverse_trace = sum(1 - x for x in squares) - sum(x * (1 - x) for x in squares) / sum(squares)
    equal(transverse_trace, dimension - dirac_squared / (2 * wilson))
    if dimension == 4:
        covariance = 1 / (2 * wilson)
        pole = covariance * (12 + 8 * transverse_trace * wilson / dirac_squared)
        equal(pole, 8 * (1 / (2 * wilson) + 2 / dirac_squared))
    else:
        # The common equal-time covariance J factors out of both sides.
        spatial = 8 + 8 * transverse_trace * wilson / (2 * wilson + dirac_squared)
        equal(spatial, 8 * (5 * wilson + dirac_squared / 2) / (2 * wilson + dirac_squared))


def check_matrix_symbol(gammas, half_angle_parameters, penalty):
    sines = Matrix([2 * a / (1 + a**2) for a in half_angle_parameters])
    cosines = [(1 - a**2) / (1 + a**2) for a in half_angle_parameters]
    dimension = len(gammas)
    wilson = 2 * sines.dot(sines)
    projection = eye(dimension) - sines * sines.T / sines.dot(sines)
    parts = [g * c - I * s * eye(4) for g, c, s in zip(gammas, cosines, sines)]
    dirac = sum((p * (2 * I * s) for p, s in zip(parts, sines)), zeros(4))
    squared = wilson**2 + 4 * sum((s * c)**2 for s, c in zip(sines, cosines))
    equal(dirac.H * dirac, squared * eye(4))
    covariance = sum((projection[i, j] * parts[i].H * parts[j]
                      for i in range(dimension) for j in range(dimension)), zeros(4))
    equal(covariance, (dimension - squared / (2 * wilson)) * eye(4))
    # Schur elimination of the vertex correction at this Fourier mode.
    residual = penalty * eye(4) - penalty**2 * dirac * (wilson * eye(4) + penalty * dirac.H * dirac).inv() * dirac.H
    equal(residual, penalty * wilson / (wilson + penalty * squared) * eye(4))


def main():
    pauli = [Matrix([[0, 1], [1, 0]]), Matrix([[0, -I], [I, 0]]), diag(1, -1)]
    gammas = [kronecker_product(pauli[0], p) for p in pauli] + [kronecker_product(pauli[1], eye(2))]
    for gamma in gammas:
        equal(gamma.H, gamma)
        equal(gamma**2, eye(4))
    for left, right in combinations(gammas, 2):
        equal(left * right + right * left, zeros(4))
    axes = [eye(3)[:, i] for i in range(3)]
    rotations = [Matrix.hstack(*(2 * axis.cross(v) for v in axes)) for axis in axes]
    equal(sum((r.T * r for r in rotations), zeros(3)), 8 * eye(3))
    for dimension in (3, 4):
        check_scalar_polynomials(dimension)
        angles = [Rational(1, 2), -Rational(1, 3), Rational(2, 5), Rational(3, 7)]
        for penalty in (Rational(1, 2), Rational(11, 3)):
            check_matrix_symbol(gammas[:dimension], angles[:dimension], penalty)
    print("Passed exact adjoint rotation, Wilson Clifford, transverse covariance, box minimization and both threshold identities.")


if __name__ == "__main__":
    main()
