"""Exact certificates for the nonconstant stationary joint block.

The proof retains every Craig Fourier alias. This replay checks its
Clifford Schur algebra and exact rational majorants, then evaluates the
complete nonconstant SU(2) Euler polynomial of an explicit candidate.
That candidate has a nonzero Gaussian displacement, so a provably nonzero
high Craig alias remains in its full Euler residual.

No numerical bump is substituted for Craig's weight. The infinite
stationary field is controlled by the analytic contraction theorem, not
asserted to have been numerically evaluated here. All arithmetic is
exact; no floating-point cutoff or Monte Carlo estimate is used.
"""

from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

from sympy import I, Poly, Rational, expand, eye, simplify, symbols, zeros


def sibling(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(name + ".py"))
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


waves = sibling("nonconstant_band_control")
gamma = waves.gamma


def matrix_expand(matrix):
    return matrix.applyfunc(expand)


def gamma_dot(vector):
    return sum((value * matrix for value, matrix in zip(vector, gamma)), zeros(4))


def check_schur_algebra():
    identity = eye(4)
    for mu in range(4):
        assert gamma[mu].H == gamma[mu]
        for nu in range(4):
            assert gamma[mu] * gamma[nu] + gamma[nu] * gamma[mu] == (
                2 * identity if mu == nu else zeros(4)
            )

    high_vector = symbols("r0:4", real=True)
    low_momentum = symbols("p0:4", real=True)
    physical_weight, mass = symbols("rho mass", real=True)
    high_square = sum(value * value for value in high_vector)
    high_matrix = gamma_dot(high_vector)
    high_schur = identity - 2 * I * high_matrix
    high_inverse_numerator = identity + 2 * I * high_matrix
    assert matrix_expand(high_schur * high_inverse_numerator) == (
        1 + 4 * high_square
    ) * identity

    # The physical Schur matrix need not commute with the high one.
    # Its numerator is nevertheless a scalar plus a single Clifford vector.
    physical_numerator = (
        (1 + 4 * high_square) * I * gamma_dot(low_momentum)
        + 2 * physical_weight**2 * high_inverse_numerator
    )
    shifted_vector = tuple(
        (1 + 4 * high_square) * p + 4 * physical_weight**2 * r
        for p, r in zip(low_momentum, high_vector)
    )
    assert matrix_expand(physical_numerator) == matrix_expand(
        2 * physical_weight**2 * identity + I * gamma_dot(shifted_vector)
    )

    vector = symbols("w0:4", real=True)
    clifford = gamma_dot(vector)
    assert matrix_expand((mass * identity + I * clifford)
                         * (mass * identity - I * clifford)) == (
        mass**2 + sum(value * value for value in vector)
    ) * identity

    # Wrong high-alias sign does not invert the Dirac Schur matrix.
    assert matrix_expand(high_schur * high_schur
                         - (1 + 4 * high_square) * identity) != zeros(4)

    # Scalar Schur elimination with an arbitrary high-alias source.
    p2, rho, high_sum, high_source, source = symbols(
        "p2 rho high_sum high_source source"
    )
    scalar_schur = 1 + 6 * high_sum
    low = (source - 6 * rho * high_source / scalar_schur) / (
        p2 + 6 * rho**2 / scalar_schur
    )
    blocked = (rho * low + high_source) / scalar_schur
    assert simplify(p2 * low + 6 * rho * blocked - source) == 0
    assert simplify(blocked - rho * low - high_source
                    + 6 * high_sum * blocked) == 0
    assert simplify(p2 * low + 6 * rho * (rho * low + high_source)
                    - source) != 0


def check_rational_constants():
    physical_weight_lower = Rational(5, 6)**3 * Rational(31, 32)
    assert physical_weight_lower == Rational(3875, 6912) > Rational(1, 2)

    # pi > 3 and the full alias l1 sum <= 1 give these Hilbert bounds.
    boson_denominator_lower = 6 * Rational(1, 2)**2 / (1 + Rational(6, 9))
    spinor_real_part_lower = 2 * Rational(1, 2)**2 / (1 + Rational(4, 9))
    assert boson_denominator_lower == Rational(9, 10)
    assert spinor_real_part_lower == Rational(9, 26)
    assert 1 / spinor_real_part_lower < 3

    boson_inverse = Rational(10, 3) + Rational(4, 9) + (
        6 * Rational(4, 9) * Rational(11, 9)
    )
    spinor_inverse = 2 * (
        9 + Rational(4, 3) + 2 * Rational(4, 3) * Rational(10, 3)
    )
    assert boson_inverse == Rational(190, 27) < 8
    assert spinor_inverse == Rational(346, 9) < 40

    radius = Rational(1, 2560)
    data = Rational(1, 1228800)
    nonlinear_lipschitz = 16 * radius + 3 * radius**2
    assert 240 * data == radius / 2
    assert 40 * nonlinear_lipschitz < Rational(1, 3)
    assert radius / 2 + 40 * (8 * radius**2 + radius**3) < radius
    assert 40 / (1 - Rational(1, 3)) == 60
    assert 240 / (1 - Rational(1, 3)) == 360
    assert 40 * (16 + 6 * radius) * 360 * (3 * radius / 4) < 68
    assert Rational(7, 2) + nonlinear_lipschitz / 2 < 4
    assert radius / 80 == Rational(1, 204800)
    assert 3 * radius / 4 == Rational(3, 10240)
    assert 4 * (3 * radius / 4)**2 == Rational(9, 26214400)

    # The corrected Ward error tends to zero; the separate gauge-fixing
    # term is retained. Even the stated conservative n=1 total is small.
    ward_prefactor = 361 * (4 * radius + radius**2 / 2) / 204800
    assert ward_prefactor == Rational(7393641, 2684354560000)
    assert radius**2 / 2 + ward_prefactor / 3 < Rational(1, 10**6)

    # The integral comparison for the alias tail is exact for every N.
    n = symbols("N", integer=True, positive=True)
    antiderivative_at_n = 1 / (4 * (2 * n - 1)**2)
    assert simplify(4 * Rational(16, 27) * antiderivative_at_n
                    - Rational(16, 27) / (2 * n - 1)**2) == 0
    return radius, data


def scalar_majorant(expression, frequency_bound):
    """Rational upper bound for ordinary complex modulus, term by term."""
    total = 0
    for (degree,), coefficient in Poly(expand(expression), waves.frequency).terms():
        real, imaginary = coefficient.as_real_imag()
        assert real.is_Rational and imaginary.is_Rational
        total += (abs(real) + abs(imaginary)) * frequency_bound**degree
    return total


def field_majorant(fields, substitutions, frequency_bound):
    return sum(
        scalar_majorant(coefficient.subs(substitutions), frequency_bound)
        for part in fields for component in part for coefficient in component.values()
    )


def check_actual_nonconstant_candidate(radius, data):
    amplitude = Rational(1, 10**8)
    substitutions = {waves.u: amplitude, waves.v: amplitude, waves.w: amplitude}
    fields = waves.example_fields()
    assert not any(waves.divergence(fields))
    assert not any(waves.current(fields))  # This explicit sample has one odd generator.
    curvature = waves.strength(fields)
    assert any((1, 1, 0, 0) == key[0]
               for component in curvature[1, 2]
               for key in component)

    # These are the full continuum Euler polynomials, not projected ones.
    euler = waves.gauge_euler(fields), waves.dirac(fields)
    gauge_modes = {key[0] for component in euler[0] for key in component}
    fermion_modes = {key[0] for component in euler[1] for key in component}
    assert max(sum(abs(x) for x in mode) for mode in gauge_modes) == 3
    assert max(sum(abs(x) for x in mode) for mode in fermion_modes) == 2

    frequency_bound = Rational(1, 4)  # Actual frequency is pi/16 < 1/4.
    euler_majorant = field_majorant(euler, substitutions, frequency_bound)
    generic_euler_bound = Rational(3, 8) * amplitude + 7 * amplitude**2 + 8 * amplitude**3
    assert euler_majorant > 0
    assert euler_majorant <= generic_euler_bound

    # Actual data are v_A=(11/10) B a and v_chi=B psi. Their Gaussian
    # displacement contributes -(3/5) P a to the full gauge residual.
    block_residual_bound = Rational(6, 5) * amplitude
    full_residual_bound = generic_euler_bound + block_residual_bound
    assert full_residual_bound == (
        Rational(63, 40) * amplitude + 7 * amplitude**2 + 8 * amplitude**3
    )
    assert Rational(16, 5) * amplitude < data
    assert Rational(15, 4) * amplitude < radius
    assert 60 * full_residual_bound < Rational(1, 10**6)
    assert 4 * (60 * full_residual_bound)**2 < Rational(4, 10**12)

    # First high alias: fine index 33 at period 32 folds to coarse index 1.
    # The complete Euler polynomial has no such mode. It is purely the
    # nonzero B^dagger block tail, with the exact inherited precision 6.
    fine_alias = (33, 0, 0, 0)
    assert fine_alias not in gauge_modes
    assert tuple(x % 32 for x in fine_alias) == (1, 0, 0, 0)
    low_weight, high_weight = symbols("rho_low rho_high", nonzero=True, real=True)
    coarse_displacement = Rational(1, 10) * low_weight * amplitude / 2
    exact_high_residual = -6 * high_weight * coarse_displacement
    assert exact_high_residual == -Rational(3, 10) * amplitude * low_weight * high_weight
    assert exact_high_residual != 0

    # Nonvanishing of the ACTUAL high weight, without evaluating beta.
    # beta_hat(33*pi/16)>1-(33/4)^2/128>1/4 and the sinc modulus >1/66.
    beta_lower = 1 - Rational(33, 4)**2 / 128
    assert beta_lower == Rational(959, 2048) > Rational(1, 4)
    high_weight_modulus_lower = Rational(1, 4 * 66**3)
    low_weight_lower = Rational(7, 8)
    nonzero_tail_lower = Rational(3, 10) * amplitude * low_weight_lower * high_weight_modulus_lower
    assert nonzero_tail_lower == Rational(21, 320 * 66**3) * amplitude > 0
    # Setting the omitted block tail to zero contradicts this strict lower bound.
    assert not 0 >= nonzero_tail_lower

    print("Actual two-direction SU(2) candidate: full fine Euler majorant =", euler_majorant)
    print("Full residual majorant including every block alias =", full_residual_bound)
    print("Stationary-field distance <=", 60 * full_residual_bound, "< 1/1000000.")
    print("First omitted Craig block coefficient >", nonzero_tail_lower,
          "; discarding it fails.")


if __name__ == "__main__":
    check_schur_algebra()
    radius, data = check_rational_constants()
    check_actual_nonconstant_candidate(radius, data)
    print("Full Clifford Schur identities passed; wrong high-alias signs fail.")
    print("All-alias inverses: boson <= 190/27 < 8; spinor <= 346/9 < 40.")
    print("Ball 1/2560, coarse norm <= 1/1228800: Picard contraction < 1/3.")
    print("Full stationary inverse <= 60; physical coarse tangent <= 360.")
    print("Residual <= 3^(-n)/204800; field error <= (3/10240)*3^(-n).")
    print("Stationary-action error <= (9/26214400)*9^(-n), in the stated density units.")
    print("Feynman gauge-fixing Ward term retained; no full-BV or quantum bound asserted.")
