"""Exact algebra certificates for the blocked gauge partner.

The theorem, infinite reciprocal sums, and uniform-strip locality proof are in
blocked_gauge.md.  This replay does NOT replace those analytic arguments with a
finite image sum.  It checks the continuum polynomial identities, the full
matrix construction on three exact noncommuting gauge-chain fibers, and the
regular formula directly on a complex null cone.  The finite fibers are
algebraic test data, not a truncation of Craig's reconstruction.

The original F-based link variation is retained.  In particular, deleting the
Y H_g correction must fail the free Ward check.  No interacting lattice Ward
identity, nonlinear gauge completion, or quantum master equation is asserted.
"""

from sympy import I, Matrix, Rational, cancel, diag, eye, kronecker_product, symbols, zeros
from sympy.physics.matrices import msigma


def reduced(matrix):
    return matrix.applyfunc(lambda entry: cancel(entry.expand()))


def assert_zero(matrix):
    assert reduced(matrix) == zeros(*matrix.shape)


def gamma_matrices():
    return (
        *(kronecker_product(msigma(2), msigma(j)) for j in (1, 2, 3)),
        kronecker_product(msigma(1), eye(2)),
    )


def slash(gamma, momentum):
    return sum((g * p for g, p in zip(gamma, momentum)), zeros(4))


def continuum_variation(gamma, momentum):
    contracted = slash(gamma, momentum)
    return tuple(-I * (contracted * g - g * contracted) / 2 for g in gamma)


def row_times(row, matrix):
    return tuple(
        sum((row[mu] * matrix[mu, nu] for mu in range(4)), zeros(4))
        for nu in range(matrix.cols)
    )


def count_nonzero(matrices):
    return sum(entry != 0 for matrix in matrices for entry in reduced(matrix))


def check_continuum_polynomials(gamma):
    momentum = Matrix(symbols("p1:5"))
    contracted = slash(gamma, momentum)
    norm = momentum.dot(momentum)
    variation = continuum_variation(gamma, momentum)
    for mu in range(4):
        assert_zero(I * contracted * variation[mu] - norm * gamma[mu] + momentum[mu] * contracted)
    assert_zero(row_times(variation, momentum)[0])
    charge = gamma[1] * gamma[3]
    assert charge.T == -charge
    for g in gamma:
        assert_zero(g.T * charge + charge * g)
    print("Continuum polynomial certificate: all 64 Ward entries and all 16 longitudinal entries vanish.")


def gauge_chain_fiber(momentum, q, parameter, base):
    """Dense exact J with J q = i p t; no momentum quadrature is involved."""
    norm = momentum.dot(momentum)
    reconstruction = base + (I * momentum * parameter - base * q) * q.H / (q.H * q)[0]
    assert_zero(reconstruction * q - I * momentum * parameter)
    inverse = reduced((reconstruction.H * reconstruction + norm * eye(4)).inv())
    original = reduced(inverse * reconstruction.H)
    scalar_block = parameter / (parameter ** 2 + norm)
    correction = reduced((q * scalar_block - original * (I * momentum)) / norm)
    # Independent denominator-free form, valid near the complex origin.
    assert_zero(correction - (inverse * q - q / (parameter ** 2 + norm)) / parameter)
    block = reduced(original + correction * (-I * momentum).T)
    assert_zero(block * (I * momentum) - q * scalar_block)
    return original, correction, block, scalar_block


def check_dense_fibers(gamma):
    q = Matrix([1 + I, 1 - I, 0, 0])
    base = Matrix([[2, 1, 0, 1], [0, 3, 1, 0], [1, 0, 2, 1], [1, 1, 0, 3]])
    data = (
        (Matrix([1, 2, 0, 0]), Rational(1), Rational(1)),
        (Matrix([3, -1, 1, 0]), Rational(2), Rational(1, 3)),
        (Matrix([-1, 1, 0, 2]), Rational(1, 2), Rational(-1, 4)),
    )
    fibers = []
    covariance = eye(4) / 2
    fermion_covariance = eye(4) / 2
    for number, (momentum, parameter, average) in enumerate(data):
        original, correction, block, scalar_block = gauge_chain_fiber(
            momentum, q, parameter, base + number * eye(4)
        )
        norm = momentum.dot(momentum)
        inverse_dirac = -I * slash(gamma, momentum) / norm
        assert_zero(I * slash(gamma, momentum) * inverse_dirac - eye(4))
        covariance += block * block.H / norm
        fermion_covariance += average ** 2 * inverse_dirac
        fibers.append((momentum, average, original, correction, block, inverse_dirac, scalar_block))

    covariance = reduced(covariance)
    inverse_covariance = reduced(covariance.inv())
    denominator = reduced(q.H * inverse_covariance * q)[0]
    hessian = reduced(inverse_covariance - inverse_covariance * q * q.H * inverse_covariance / denominator)
    assert_zero(hessian * q)
    assert_zero(hessian - hessian.H)

    # Sylvester's criterion is exact over rational numbers; positivity is not
    # inferred from a floating-point eigensolver or a tolerance.
    transverse = Matrix.hstack(Matrix([1 + I, -1 + I, 0, 0]), eye(4)[:, 2], eye(4)[:, 3])
    assert_zero(q.H * transverse)
    transverse_hessian = reduced(transverse.H * hessian * transverse)
    for size in (1, 2, 3):
        minor = cancel(transverse_hessian[:size, :size].det().expand())
        assert minor.is_Rational and minor > 0

    dirac = reduced(fermion_covariance.inv())
    chirality = diag(1, 1, -1, -1)
    assert_zero(dirac * chirality + chirality * dirac - dirac * chirality * dirac)
    assert_zero(dirac.H - chirality * dirac * chirality)
    original_row = [zeros(4) for _ in range(4)]
    auxiliary_row = [zeros(4) for _ in range(4)]
    companion = [zeros(4) for _ in range(4)]
    correction_row = [zeros(4) for _ in range(4)]

    for momentum, average, original, correction, block, inverse_dirac, _ in fibers:
        norm = momentum.dot(momentum)
        continuum = continuum_variation(gamma, momentum)
        strength_lift = reduced(block.H * hessian / norm)
        # Transversality follows from Q i p = q b0, including every fiber.
        assert_zero(momentum.T * strength_lift)
        for mu in range(4):
            original_gamma = sum((gamma[rho] * original.conjugate()[mu, rho] for rho in range(4)), zeros(4))
            auxiliary_gamma = sum((gamma[rho] * block.conjugate()[mu, rho] for rho in range(4)), zeros(4))
            original_row[mu] += dirac * average * inverse_dirac * original_gamma
            auxiliary_row[mu] += dirac * average * inverse_dirac * auxiliary_gamma
            correction_row[mu] += average * correction.conjugate()[mu] * eye(4)
            companion[mu] += sum((average * continuum[rho] * strength_lift[rho, mu] for rho in range(4)), zeros(4))

    original_row = tuple(map(reduced, original_row))
    auxiliary_row = tuple(map(reduced, auxiliary_row))
    correction_row = tuple(map(reduced, correction_row))
    companion = tuple(map(reduced, companion))
    correction_hessian = row_times(correction_row, hessian)
    original_companion = tuple(reduced(companion[mu] - correction_hessian[mu]) for mu in range(4))
    original_times_hessian = row_times(original_row, hessian)
    for mu in range(4):
        assert_zero(auxiliary_row[mu] - original_row[mu] - dirac * correction_row[mu])
        assert_zero(dirac * original_companion[mu] - original_times_hessian[mu])
    assert_zero(row_times(original_companion, q)[0])

    # Deliberately omit the correction needed to keep the ORIGINAL delta A.
    bad = tuple(dirac * companion[mu] - original_times_hessian[mu] for mu in range(4))
    nonzero = count_nonzero(bad)
    assert nonzero > 0
    print("Dense-fiber certificate: positive transverse Hessian, gauge kernel, GW relation, and 64 original-F Ward entries passed.")
    print(f"Negative control: omitting Y H_g leaves {nonzero} nonzero Ward entries.")

    # Check the origin's resolvent formula independently of the full image sum.
    momentum, average, _, _, block, _, scalar_block = fibers[0]
    norm = momentum.dot(momentum)
    regular = (base.T * base + eye(4)) / 7
    weight = reduced(block * block.H)
    weight_inverse = reduced(weight.inv())
    total_inverse = reduced((weight + norm * regular).inv())
    assert_zero(q.H * weight_inverse * q - Matrix([[norm / scalar_block ** 2]]))
    regular_denominator = cancel((1 / scalar_block ** 2 - (q.H * weight_inverse * regular * total_inverse * q)[0]).expand())
    assert_zero(q.H * total_inverse * q - Matrix([[norm * regular_denominator]]))
    regular_hessian = reduced(norm * total_inverse - total_inverse * q * q.H * total_inverse / regular_denominator)
    direct_inverse = reduced((weight / norm + regular).inv())
    direct_hessian = reduced(direct_inverse - direct_inverse * q * q.H * direct_inverse / (q.H * direct_inverse * q)[0])
    assert_zero(regular_hessian - direct_hessian)
    continuum = continuum_variation(gamma, momentum)
    direct_row = row_times(continuum, block.H * regular_hessian / norm)
    regular_matrix = block.H * total_inverse + block.inv() * regular * total_inverse * q * q.H * total_inverse / regular_denominator
    regular_row = row_times(continuum, regular_matrix)
    for mu in range(4):
        assert_zero(direct_row[mu] - regular_row[mu])
    print("Resolvent certificate: both apparent null-cone denominators cancel with the stated matrix order.")


def check_complex_null_cone(gamma):
    """Evaluate the regular expression where division by p^2 is impossible."""
    parameter = symbols("t")
    momentum = Matrix([parameter, 0, 0, I * parameter])
    assert momentum.dot(momentum) == 0
    regular = Matrix([[2, 1, 0, 1], [1, 3, 1, 0], [0, 1, 4, 1], [1, 0, 1, 5]])
    denominator = 1 - (momentum.T * regular * momentum)[0]
    assert denominator.subs(parameter, 0) == 1
    hessian = -momentum * momentum.T / denominator
    continuum = continuum_variation(gamma, momentum)
    companion = row_times(continuum, eye(4) + regular * momentum * momentum.T / denominator)
    for mu in range(4):
        rhs = sum((gamma[rho] * hessian[rho, mu] for rho in range(4)), zeros(4))
        assert_zero(I * slash(gamma, momentum) * companion[mu] - rhs)
    assert_zero(hessian * momentum)
    assert_zero(row_times(companion, momentum)[0])
    assert any(entry != 0 for entry in hessian)
    print("Complex-null certificate: all 64 Ward entries vanish directly at p^2=0, for symbolic nonzero t.")


if __name__ == "__main__":
    gamma = gamma_matrices()
    check_continuum_polynomials(gamma)
    check_dense_fibers(gamma)
    check_complex_null_cone(gamma)
    print("Blocked gauge-partner algebra certificates passed; analytic locality is proved in blocked_gauge.md.")
